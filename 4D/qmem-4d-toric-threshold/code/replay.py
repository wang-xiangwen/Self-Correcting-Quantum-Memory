"""Reproduce the numerical checks accompanying the four-dimensional toric-code paper."""

import argparse
from hashlib import file_digest, sha256
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

CODE = Path(__file__).resolve().parent
ROOT = CODE.parent
BENCHMARKS = CODE / "benchmarks"
ARCHIVE = BENCHMARKS / "native-replay.zip"
MODEL_FILES = ("geometry.py", "dynamics.py", "frame.py", "online_prefix_frame.py",
               "exact_sampling.py", "native_cftp.c")
REFERENCE_FILES = ("static_tube.py", "hot_reference.py", "verify_reference.py",
                   "static_tube_results.json", "hot_reference_results.json")


def release_hashes():
    hashes = {}
    for line in (ROOT / "RELEASE.sha256").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or path in hashes:
            raise ValueError(f"Invalid release entry: {name}")
        hashes[path] = digest
    required = (ROOT / "paper/main.pdf", ROOT / "paper/main.tex", CODE / "replay.py",
                ARCHIVE, ROOT / "lean/claims.tsv", ROOT / "lean/source-map.tsv",
                ROOT / "lean/verification/replay.log", ROOT / "lean/lake-manifest.json")
    if any(path not in hashes for path in required):
        raise ValueError("The release manifest is incomplete.")
    return hashes


def verify(path, expected):
    if (path.suffix in {".pdf", ".zip"} or path.parent == CODE / "model"
            or (path.parent == BENCHMARKS and path.name in REFERENCE_FILES)):
        with path.open("rb") as stream:
            actual = file_digest(stream, "sha256").hexdigest()
    else:
        actual = sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if actual != expected:
        raise ValueError(f"Release fingerprint differs: {path.relative_to(ROOT).as_posix()}")


def materialize(destination):
    # Check the archive and the exposed historical files before writing the export.
    hashes = release_hashes()
    sources = [(CODE / "model" / name, Path("c7") / name) for name in MODEL_FILES]
    sources += [(BENCHMARKS / name, Path("A") / name) for name in REFERENCE_FILES]
    for path in [ARCHIVE, *(src for src, _ in sources)]:
        verify(path, hashes[path])
    destination.mkdir(parents=True, exist_ok=False)
    try:
        with ZipFile(ARCHIVE) as packed:
            for member in packed.infolist():
                target = (destination / member.filename).resolve()
                if not target.is_relative_to(destination) or member.is_dir():
                    raise ValueError(f"Invalid archive entry: {member.filename}")
                target.parent.mkdir(parents=True, exist_ok=True)
                with packed.open(member) as source, target.open("xb") as output:
                    shutil.copyfileobj(source, output)
        for src, relative in sources:
            with src.open("rb") as source, (destination / relative).open("xb") as output:
                shutil.copyfileobj(source, output)
    except BaseException:
        # mkdir(exist_ok=False) above reserves a previously nonexistent directory.
        shutil.rmtree(destination)
        raise


def run(script, *args):
    subprocess.run([sys.executable, "-I", "-B", str(script), *map(str, args)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--native", action="store_true", help="Verify the six registered native runs")
    action.add_argument("--unpack", type=Path, metavar="NEW_DIRECTORY", help="Export the historical A/ and c7/ trees")
    action.add_argument("--check-release", action="store_true", help="Verify the paper, code, records and Lean files")
    args = parser.parse_args()
    if args.check_release:
        hashes = release_hashes()
        for path, digest in hashes.items():
            verify(path, digest)
        print(f"Verified {len(hashes)} release files against RELEASE.sha256.")
    elif args.unpack is not None:
        materialize(args.unpack.resolve())
        print(f"Exported A/ and c7/ to {args.unpack}")
    elif args.native:
        with TemporaryDirectory(prefix="toric-memory-") as tmp:
            work = Path(tmp).resolve() / "benchmark"
            materialize(work)
            run(BENCHMARKS / "paper_checks.py", "--protocols", work / "A/protocols")
            run(work / "A/native_benchmark.py", "check", "--output", work / "A/results")
    else:
        run(BENCHMARKS / "verify_reference.py")
        run(BENCHMARKS / "paper_checks.py")


if __name__ == "__main__":
    main()
