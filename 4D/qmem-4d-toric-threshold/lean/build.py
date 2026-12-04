"""Reconstruct the original Lean module scopes and build the 66 numbered results."""

import argparse
import csv
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import NamedTemporaryFile


ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".lake" / "project"
CLAIM_FILE = re.compile(r"PaperA/Claims/[A-ZIVX]+_[0-9]+\.lean")
MODULE = re.compile(r"PaperA(?:\.[A-Za-z0-9_]+)*")
BEGIN = re.compile(r"-- P1 SOURCE (PaperA(?:\.[A-Za-z0-9_]+)*) (block|lines)\n")


def read(path):
    return path.read_text(encoding="utf-8-sig")


def read_rows(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def unpack(source, filename):
    lines = source.splitlines(keepends=True)
    first = next((i for i, line in enumerate(lines) if BEGIN.fullmatch(line)), None)
    if first is None:
        raise ValueError(f"{filename}: missing source blocks")
    index = first
    sources = []
    while index < len(lines):
        if not lines[index].strip():
            index += 1
            continue
        begin = BEGIN.fullmatch(lines[index])
        if begin is None:
            raise ValueError(f"{filename}:{index + 1}: expected a source block")
        module, style = begin.groups()
        end = f"-- P1 END {module}\n"
        start = index + 1
        try:
            stop = lines.index(end, start)
        except ValueError as exc:
            raise ValueError(f"{filename}:{index + 1}: missing end marker for {module}") from exc
        if style == "block":
            if lines[start] != "/-\n" or lines[stop - 1] != "-/\n":
                raise ValueError(f"{filename}:{index + 1}: invalid Lean comment boundaries")
            start += 1
            body = "".join(lines[start:stop - 1])
        else:
            escaped = lines[start:stop]
            if any(not line.startswith("-- ") for line in escaped):
                raise ValueError(f"{filename}:{index + 1}: missing line comment prefix")
            body = "".join(line[3:] for line in escaped)
        if not body.endswith("\n"):
            raise ValueError(f"{filename}:{index + 1}: empty source block for {module}")
        sources.append((module, start + 1, body))
        index = stop + 1
    return sources


def install(path, data):
    if path.exists() and path.read_bytes() == data:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, prefix=f".{path.name}.", delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(data)
        except BaseException:
            stream.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def materialize(check_index):
    claims = read_rows(ROOT / "claims.tsv")
    if len(claims) != 66 or len({row["Label"] for row in claims}) != 66:
        raise ValueError("The package must contain 66 distinct numbered results")
    filenames = [row["File"] for row in claims]
    if len(set(filenames)) != 66 or any(not CLAIM_FILE.fullmatch(name) for name in filenames):
        raise ValueError("Invalid or duplicate numbered source filename")
    published = {p.relative_to(ROOT).as_posix() for p in (ROOT / "PaperA").rglob("*.lean")}
    if published != set(filenames):
        raise ValueError("Numbered source files do not match claims.tsv")
    anchors = (ROOT / "verification/anchors.tsv").read_bytes()
    anchor_labels = {line.split("\t", 1)[0] for line in anchors.decode("utf-8-sig").splitlines() if line}
    if anchor_labels != {row["Label"] for row in claims}:
        raise ValueError("The kernel anchor list must cover every numbered result")

    generated = {}
    source_map = []
    entries = []
    for row in claims:
        filename = row["File"]
        source = read(ROOT / filename)
        sources = unpack(source, filename)
        generated[filename] = source.encode()
        entries.append(filename.removesuffix(".lean").replace("/", "."))
        for module, line, body in sources:
            if not MODULE.fullmatch(module):
                raise ValueError(f"Invalid supporting module name: {module}")
            target = module.replace(".", "/") + ".lean"
            if target in generated or target in {"PaperA/ClaimResults.lean", "PaperA/Results.lean"} or target in filenames:
                raise ValueError(f"Multiple sources for {module}")
            data = body.encode()
            generated[target] = data
            source_map.append(dict(OriginalModule=module, OriginalNumber=row["OriginalNumber"],
                                   File=filename, FirstSourceLine=str(line), Lines=str(body.count("\n")),
                                   SHA256=hashlib.sha256(data).hexdigest()))
    if check_index and source_map != read_rows(ROOT / "source-map.tsv"):
        raise ValueError("Supporting source blocks differ from the published source map")

    generated["PaperA/ClaimResults.lean"] = (
        "module\n\n" + "".join(f"public import {entry}\n" for entry in entries)
    ).encode()
    generated["PaperA/Results.lean"] = b"module\n\npublic import PaperA.ClaimResults\n"
    generated["verification/modules.txt"] = b"PaperA.ClaimResults\n"
    generated["verification/replay.lean"] = (ROOT / "verification/replay.lean.in").read_bytes()
    generated["verification/fingerprint.lean"] = (ROOT / "verification/fingerprint.lean.in").read_bytes()
    generated["verification/anchors.tsv"] = anchors
    generated["verification/types.tsv"] = (ROOT / "verification/types.tsv").read_bytes()
    for filename in ("lake-manifest.json", "lakefile.toml", "lean-toolchain"):
        generated[filename] = (ROOT / filename).read_bytes()

    receipt = WORK / "generated.json"
    previous = set(json.loads(read(receipt))) if receipt.is_file() else set()
    for name in sorted(previous - generated.keys()):
        rel = Path(name)
        if rel.is_absolute() or ".." in rel.parts or rel.suffix != ".lean" or rel.parts[0] != "PaperA":
            raise ValueError(f"Unexpected stale generated path: {name}")
        (WORK / rel).unlink(missing_ok=True)
    for filename, data in generated.items():
        install(WORK / filename, data)
    install(receipt, (json.dumps(sorted(generated), indent=2) + "\n").encode())
    print(f"Prepared {len(filenames)} numbered results and {len(source_map)} supporting modules in {WORK}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare-only", action="store_true", help="Write the generated Lean workspace")
    parser.add_argument("--cache", action="store_true", help="Fetch the pinned Mathlib build cache")
    parser.add_argument("--verify", action="store_true", help="Replay the Lean kernel on all 66 numbered results")
    parser.add_argument("--check-index", action="store_true", help="Check all supporting source blocks against source-map.tsv")
    parser.add_argument("--fingerprint", action="store_true",
                        help="Regenerate verification/types.tsv and verification/axioms.tsv after the build")
    parser.add_argument("--packages", type=Path, help="Optional Lake dependency overrides for a local cache")
    args = parser.parse_args()
    if args.prepare_only and (args.cache or args.verify or args.fingerprint):
        parser.error("--prepare-only cannot be combined with --cache, --verify or --fingerprint")
    materialize(args.check_index)
    if args.prepare_only:
        return
    executable = shutil.which("lake")
    if executable is None:
        parser.error("Lake was not found. Install Elan and add it to PATH.")
    lake = [executable]
    if args.packages:
        lake.extend(["--packages", str(args.packages.resolve(strict=True))])
    if args.cache:
        subprocess.run([*lake, "exe", "cache", "get"], cwd=WORK, check=True)
    subprocess.run([*lake, "build", "PaperA.ClaimResults", "PaperA.Results"], cwd=WORK, check=True)
    if args.fingerprint:
        subprocess.run([*lake, "env", "lean", "--run", "verification/fingerprint.lean",
                        "verification/modules.txt", "verification/anchors.tsv",
                        "verification/types.tsv", "verification/axioms.tsv"],
                       cwd=WORK, check=True)
        for name in ("verification/types.tsv", "verification/axioms.tsv"):
            install(ROOT / name, (WORK / name).read_bytes())
    if args.verify:
        subprocess.run([*lake, "env", "lean", "--run", "verification/replay.lean",
                        "verification/modules.txt", "verification/anchors.tsv", "verification/types.tsv"],
                       cwd=WORK, check=True)


if __name__ == "__main__":
    main()
