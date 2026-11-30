module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

/-! Targets for the P1 manuscript. These definitions are propositions to prove.
The physical and Ising objects below are parameters. Instantiating them with the
paper's constructions is a separate obligation. The two full Gibbs replacement
targets are grouped under CompanionP4. No field asserts a paper result. -/

@[expose] public section

namespace PaperA.Targets

open Filter
open scoped ENNReal Topology

noncomputable section

inductive Sector | X | Z
inductive Readout | prescribed | optimal

abbrev Profile := (L : ℕ) → Sector → Fin (4 * L ^ 4) → ℝ
abbrev Label (L : ℕ) := Fin (12 * L ^ 4)
abbrev Rates := (L : ℕ) → Label L → ℝ → ℝ

def sectorProfile (x z : ℕ → ℝ) : Profile
  | L, .X, _ => x L
  | L, .Z, _ => z L

def homogeneous (w : ℝ) : Profile := fun _ _ _ => w
def heatBath (γ : ℝ) : Rates := fun _ _ ω => γ / (1 + Real.exp (-ω))
def replacementThreshold : ℝ := 2 * (1 - 1 / 4096)
def admissible (ε : ℝ) : Prop := 0 < ε ∧ ε < replacementThreshold

/-- For one family of storage experiments. Maps range over all terminal CPTP
choices with physical dimension 2^(6 L^4) and logical dimension m.
All error fields denote unhalved diamond distances including reference systems. -/
structure Experiment where
  Encoding : ℕ → ℕ → Type
  Recovery : ℕ → ℕ → Type
  EBChannel : ℕ → Type
  frame : (L : ℕ) → Encoding L 64
  decoder : (L : ℕ) → Recovery L 64
  error : (L m : ℕ) → Encoding L m → Recovery L m → ℝ → ℝ
  frameDrift : ℕ → ℝ → ℝ
  frameGibbsDistance : ℕ → ℝ → ℝ
  gibbsDistance : ℕ → ℝ → ℝ
  ebDistance : (L : ℕ) → ℝ → EBChannel L → ℝ

/-- Extended nonnegative time retains an infinite supremum. -/
def lifetime (error : ℝ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 ≤ T) (_ : ∀ t ∈ Set.Icc 0 T, error t ≤ ε), ENNReal.ofReal T

def optimalError (e : Experiment) (L m : ℕ) (E : e.Encoding L m) (t : ℝ) : ℝ :=
  ⨅ D : e.Recovery L m, e.error L m E D t

def frameLife (e : Experiment) (L : ℕ) (ε : ℝ) : Readout → ℝ≥0∞
  | .prescribed => lifetime (e.error L 64 (e.frame L) (e.decoder L)) ε
  | .optimal => lifetime (optimalError e L 64 (e.frame L)) ε

/-- Each candidate encoding is held fixed throughout [0,T]. -/
def bestLife (e : Experiment) (L k : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ E : e.Encoding L (2 ^ k), lifetime (optimalError e L (2 ^ k) E) ε

/-- To instantiate: periodic face code, fixed R1-B frame, frequency-aggregated
Davies generator, all allowed Hermitian stabilizer-algebra Lamb shifts, and
the infinite-volume zero-field nearest-neighbor ferromagnetic Ising model on ℤ⁴. -/
structure Model where
  isingCriticalCoupling : ℝ
  axialCorrelationLength : ℝ → ℝ
  realized : Profile → (L : ℕ) → Label L → ℝ → Prop
  Shift : ℕ → Type
  native : Profile → Rates → ((L : ℕ) → Shift L) → Experiment

def critical (M : Model) := -Real.log (Real.tanh M.isingCriticalCoupling)
def exactRate (M : Model) (w : ℝ) :=
  2 / M.axialCorrelationLength (Real.artanh (Real.exp (-w)))

def cappedKMS (M : Model) (p : Profile) (r : Rates) (cap : ℝ) : Prop :=
  0 < cap ∧ ∀ L ≥ 5, ∀ a ω, M.realized p L a ω →
    0 ≤ r L a ω ∧ r L a ω ≤ cap ∧ r L a (-ω) = Real.exp (-ω) * r L a ω

def floorBound (M : Model) (p : Profile) (r : Rates) (g : ℝ) : Prop :=
  0 < g ∧ ∀ L ≥ 5, ∀ a ω, M.realized p L a ω → g ≤ r L a ω

abbrev nn := ENNReal.ofReal

/-- sec00_main_results, core:thm:threshold, all three branches. -/
def threshold (M : Model) : Prop :=
  ∀ (w ε cap g : ℝ) (r : Rates) (h : (L : ℕ) → M.Shift L),
  0 < w → admissible ε → cappedKMS M (homogeneous w) r cap →
  floorBound M (homogeneous w) r g →
  let T := fun L => frameLife (M.native (homogeneous w) r h) L ε
  (critical M < w → ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
    nn (Real.exp (a * L)) ≤ nn cap * T L .prescribed ∧
    nn cap * T L .prescribed ≤ nn cap * T L .optimal ∧
    nn cap * T L .optimal ≤ nn (Real.exp (b * L))) ∧
  (w < critical M → ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
    nn (ε / (24 * (L : ℝ) ^ 4)) ≤ nn cap * T L .optimal ∧
    nn cap * T L .optimal ≤ nn (C * (L : ℝ) ^ p)) ∧
  (w = critical M → ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
    nn (ε / (C * cap * (L : ℝ) ^ 2 * Real.log L ^ 5)) ≤ T L .prescribed ∧
    T L .prescribed ≤ T L .optimal ∧
    T L .optimal ≤ nn (Real.exp (C * Real.sqrt (L * Real.log L)) / g)) ∧
  (w = critical M → ∀ X : Readout,
    Tendsto (fun L : ℕ => Real.log ((T L X).toReal) / L) atTop (𝓝 0))

/-- sec03_memory, thm:ising-memory. Constants are chosen before the entire
profile and bath, with individually finite coefficients and only a rate cap. -/
def coldCertificate (M : Model) : Prop :=
  ∀ w₀ > critical M, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L₀ : ℕ,
  ∀ (p : Profile) (r : Rates) (cap : ℝ) (h : (L : ℕ) → M.Shift L),
  (∀ L ≥ 5, ∀ s i, w₀ ≤ p L s i) → cappedKMS M p r cap →
  ∀ L ≥ L₀, ∀ t ≥ (0 : ℝ), let e := M.native p r h
  e.error L 64 (e.frame L) (e.decoder L) t ≤ min 2 (C * cap * t * L ^ 8 * Real.exp (-c * L))

/-- P1 Theorem III.2 (le:thm:exact-exponent), combined with Theorem J.1.
Finiteness is explicit before the conversion from extended time to real time. -/
def exactExponent (M : Model) : Prop :=
  ∀ w > critical M, ∀ (cap g ε : ℝ) (r : Rates), admissible ε →
  cappedKMS M (homogeneous w) r cap → floorBound M (homogeneous w) r g →
  ∀ (h : (L : ℕ) → M.Shift L) (X : Readout),
  let T := fun L => frameLife (M.native (homogeneous w) r h) L ε X
  (∀ᶠ L : ℕ in atTop, 0 < T L ∧ T L < ⊤) ∧
  Tendsto (fun L : ℕ => Real.log (cap * (T L).toReal) / L) atTop (𝓝 (exactRate M w))

/-- Two consequences after the size limit, in the order stated in the paper. -/
def coldRateShape (M : Model) : Prop :=
  (∀ w > critical M, 0 < exactRate M w ∧ exactRate M w < 2 * w) ∧
  Tendsto (fun w => Real.log (exactRate M w) / Real.log (w - critical M))
    (𝓝[>] (critical M)) (𝓝 (1 / 2 : ℝ))

/-- sec00_main_results, ae:cor:best. -/
def bestEncodingThreshold (M : Model) (hotPower : ℝ → ℝ) : Prop :=
  ∀ w > (0 : ℝ), ∀ γ > (0 : ℝ), ∀ (h : (L : ℕ) → M.Shift L) (k : ℕ),
  1 ≤ k → k ≤ 6 → ∀ ε > (0 : ℝ), ε < 2 * (1 - 1 / (2 : ℝ) ^ k) →
  let T := fun L => nn γ * bestLife (M.native (homogeneous w) (heatBath γ) h) L k ε
  (critical M < w → ∃ c > (0 : ℝ), ∀ᶠ L : ℕ in atTop, nn (Real.exp (c * L)) ≤ T L) ∧
  (w < critical M → ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, T L ≤ nn (C * (L : ℝ) ^ hotPower w)) ∧
  (w = critical M → ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, T L ≤ nn (Real.exp (C * Real.sqrt (L * Real.log L))))

inductive Destination | gibbs | eb

/-- The common deadline is independent of the input dimension and maps. -/
def afterDeadline (e : Experiment) (dest : Destination) (L : ℕ) (scale : ℝ) : Prop :=
  ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ scale * (1 + Real.log (1 / δ)),
  (match dest with
   | .gibbs => e.gibbsDistance L t ≤ δ
   | .eb => ∃ channel : e.EBChannel L, e.ebDistance L t channel ≤ δ) ∧
  ∀ m ≥ 2, ∀ (E : e.Encoding L m) (D : e.Recovery L m),
    (match dest with
     | .gibbs => 2 * (1 - 1 / (m : ℝ) ^ 2)
     | .eb => 2 * (1 - 1 / (m : ℝ))) - δ ≤ e.error L m E D t

/-- ae:thm:arbitrary-encoding and ae:cor:best use the same exponent p(w).
For the former, log(2/δ) can be replaced by log(1/δ) after rescaling C. -/
def heatBathEncodingClaims (M : Model) : Prop :=
  ∃ hotPower : ℝ → ℝ, bestEncodingThreshold M hotPower ∧
  ∀ w ∈ Set.Ioo (0 : ℝ) (critical M), ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
  ∀ γ > (0 : ℝ), ∀ h : (L : ℕ) → M.Shift L,
  afterDeadline (M.native (homogeneous w) (heatBath γ) h) .eb L
    (C / γ * (L : ℝ) ^ hotPower w)

def sectorDeadline (M : Model) (x z ratio : ℝ) (dest : Destination)
    (scale : ℕ → ℝ) : Prop :=
  let p := sectorProfile (fun _ => x) (fun _ => z)
  ∀ᶠ L : ℕ in atTop,
  ∀ (r : Rates) (h : (L : ℕ) → M.Shift L) (g : ℝ),
  cappedKMS M p r (ratio * g) → floorBound M p r g →
  afterDeadline (M.native p r h) dest L (scale L / g)

/-- P1 Theorem VI.5 (kms:thm:sector), for one hot or critical sector. -/
def sectorwiseLoss (M : Model) : Prop :=
  ∀ x > (0 : ℝ), ∀ z > (0 : ℝ), ∀ ratio ≥ (1 : ℝ),
  ((x < critical M ∨ z < critical M) → ∃ C > (0 : ℝ), ∃ a > (0 : ℝ),
    sectorDeadline M x z ratio .eb (fun L => C * (L : ℝ) ^ a)) ∧
  ((x = critical M ∨ z = critical M) → ∃ C > (0 : ℝ),
    sectorDeadline M x z ratio .eb (fun L => C * Real.exp (C * Real.sqrt (L * Real.log L))))

namespace CompanionP4

/-- Four-dimensional branch of P4 Theorem II.1 (fh:thm:replacement). -/
def strictHotEquilibration (M : Model) : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) (critical M), ∀ z ∈ Set.Ioo (0 : ℝ) (critical M),
  ∀ ratio ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ a > (0 : ℝ),
  sectorDeadline M x z ratio .gibbs (fun L => C * (L : ℝ) ^ a)

/-- P4 Theorem II.2 (qcg:thm:physical). The scale depends on the sequences
and the cap/floor ratio, uniformly over admissible rates and shifts. -/
def criticalEquilibration (M : Model) : Prop :=
  ∀ (x z : ℕ → ℝ), (∀ L ≥ 5, 0 < x L ∧ 0 < z L) →
  Tendsto x atTop (𝓝 (critical M)) → Tendsto z atTop (𝓝 (critical M)) →
  ∀ ratio ≥ (1 : ℝ), ∃ b : ℕ → ℝ, (∀ L, 1 ≤ b L) ∧
  Tendsto (fun L : ℕ => Real.log (b L) / L) atTop (𝓝 0) ∧
  ∀ᶠ L : ℕ in atTop,
  ∀ (r : Rates) (h : (L : ℕ) → M.Shift L) (g : ℝ),
  cappedKMS M (sectorProfile x z) r (ratio * g) → floorBound M (sectorProfile x z) r g →
  afterDeadline (M.native (sectorProfile x z) r h) .gibbs L (b L / g)

end CompanionP4

/-- app_critical_tubes: the arm event is in the embedded box of radius
floor(L/16) under the unconstrained even-graph law. Translation gives any root. -/
structure EvenGraph where
  armToSide : ℕ → ℝ → Fin 8 → ℝ
  torusAxialTwoPoint : ℕ → ℝ → ℕ → ℝ

def foldedCurrent (G : EvenGraph) : Prop :=
  ∀ L ≥ 5, ∀ K ≥ (0 : ℝ), ∀ side,
  G.armToSide L K side ≤ G.torusAxialTwoPoint L K (2 * (L / 16))

/-- crit:prop:protection. Applies also above the critical penalty. -/
def faceProtection (M : Model) : Prop :=
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ w ≥ critical M, ∀ (cap : ℝ) (r : Rates)
    (h : (L : ℕ) → M.Shift L), cappedKMS M (homogeneous w) r cap →
    ∀ L ≥ L₀, ∀ t ≥ (0 : ℝ), let e := M.native (homogeneous w) r h
    let u := min 2 (C * cap * t * L ^ 2 * Real.log L ^ 5)
    e.frameDrift L t ≤ u ∧ e.error L 64 (e.frame L) (e.decoder L) t ≤ u

/-- The two predicates refer to the generator and strength assumptions of
univ:generator/strength and univ:quasi-strength/tail, respectively. The model
must implement these predicates independently of the storage estimates. -/
structure GibbsDynamics where
  Family : Type
  experiment : Profile → Family → Experiment
  finiteCore : Profile → Family → ℕ → ℝ → Prop
  exponentialTail : Profile → Family → ℕ → ℝ → ℝ → ℝ → Prop

def driftEnvelope (e : Experiment) (C c J : ℝ) (L : ℕ) : Prop :=
  ∀ t ≥ (0 : ℝ), let u := min 2 (C * J * t * L ^ 8 * Real.exp (-c * L))
  e.frameDrift L t ≤ u ∧ e.error L 64 (e.frame L) (e.decoder L) t ≤ u

/-- sec_gibbs_stationary. The finite-core decay rate only depends on w₀. -/
def gibbsProtection (M : Model) (G : GibbsDynamics) : Prop :=
  (∀ w₀ > critical M, ∃ c > (0 : ℝ), ∀ r : ℕ, 1 ≤ r →
   ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (p : Profile) (f : G.Family) (J : ℝ),
   (∀ L ≥ 5, ∀ s i, w₀ ≤ p L s i) → G.finiteCore p f r J →
   ∀ L ≥ L₀, driftEnvelope (G.experiment p f) C c J L) ∧
  (∀ w₀ > critical M, ∀ r : ℕ, 1 ≤ r → ∀ A > (0 : ℝ), ∀ α > (0 : ℝ),
   ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ (p : Profile) (f : G.Family) (J : ℝ),
   (∀ L ≥ 5, ∀ s i, w₀ ≤ p L s i) → G.exponentialTail p f r A α J →
   ∀ L ≥ L₀, driftEnvelope (G.experiment p f) C c J L)

/-- Finite-volume quantities computed from the physical code and the exact
syndrome/logical-label quotient (the fiber gap is its optimal Poincaré gap). -/
structure FiniteData (M : Model) where
  Syndrome : ℕ → Type
  badMass : (p : Profile) → (L : ℕ) → Set (Syndrome L) → ℝ
  trivialFrom : (L : ℕ) → Syndrome L → Label L → Prop
  fiberGap : Profile → Rates → ℕ → ℝ

/-- prop:thermal-interface. badMass takes the good set and returns the
stationary mass of its complement. No condition is placed on the destination. -/
def thermalInterface (M : Model) (F : FiniteData M) : Prop :=
  ∀ (p : Profile) (r : Rates) (cap : ℝ) (h : (L : ℕ) → M.Shift L),
  (∀ L ≥ 5, ∀ s i, 0 ≤ p L s i) → cappedKMS M p r cap →
  ∀ L ≥ 5, ∀ (good : Set (F.Syndrome L)) (b : ℝ),
  (∀ s ∈ good, ∀ a, F.trivialFrom L s a) → F.badMass p L good ≤ b → b ≤ 1 →
  ∀ t ≥ (0 : ℝ), let e := M.native p r h
  let u := min 2 (24 * cap * t * L ^ 4 * b)
  e.frameDrift L t ≤ u ∧ e.error L 64 (e.frame L) (e.decoder L) t ≤ u

/-- thm:upper-scale and the explicit upper time used in cor:two-sided. -/
def membraneConverse (M : Model) (F : FiniteData M) : Prop :=
  ∀ w > (0 : ℝ), ∀ (cap g : ℝ) (r : Rates) (h : (L : ℕ) → M.Shift L),
  let p := homogeneous w
  cappedKMS M p r cap → floorBound M p r g →
  ∀ (L : ℕ), 5 ≤ L →
  let gapLower := (2 * g / (L : ℝ) ^ 2) * Real.exp (-2 * w * (L + 1))
  let e := M.native p r h
  gapLower ≤ F.fiberGap p r L ∧
  (∀ t ≥ (0 : ℝ), e.frameGibbsDistance L t ≤ min 2 (Real.sqrt 4095 * Real.exp (-gapLower * t))) ∧
  ∀ ε, admissible ε → frameLife e L ε .optimal ≤
    nn (Real.log (Real.sqrt 4095 / (replacementThreshold - ε)) / gapLower)

/-- sharp:cor:inhomogeneous. The comparison scale can be any uniform
positive lower bound on r(ω)(1+exp(-ω)), including the infimum in the paper. -/
def hotProfiles (M : Model) : Prop :=
  ∀ w ∈ Set.Ioo (0 : ℝ) (critical M), ∃ power > (0 : ℝ), ∀ ε, admissible ε →
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (p : Profile) (r : Rates) (h : (L : ℕ) → M.Shift L)
    (cap a₀ : ℝ), (∀ L ≥ 5, ∀ s i, p L s i ∈ Set.Icc 0 w) → cappedKMS M p r cap →
  0 < a₀ → (∀ L ≥ 5, ∀ a ω, M.realized p L a ω → a₀ ≤ r L a ω * (1 + Real.exp (-ω))) →
  ∀ L ≥ L₀, let T := frameLife (M.native p r h) L ε .optimal
  nn (ε / (24 * cap * (L : ℝ) ^ 4)) ≤ T ∧ T ≤ nn (C / a₀ * (L : ℝ) ^ power)

/-- ae:cor:fiber-gap. This gap acts only on the nontrivial logical fibers. -/
def hotFiber (M : Model) (F : FiniteData M) : Prop :=
  ∀ w ∈ Set.Ioo (0 : ℝ) (critical M), ∃ A > (0 : ℝ), ∃ power ≥ (0 : ℝ), ∃ L₀ : ℕ,
  ∀ γ > (0 : ℝ), ∀ (h : (L : ℕ) → M.Shift L), ∀ L ≥ L₀,
  let gapLower := γ / (2 * A) * (L : ℝ) ^ (-power)
  gapLower ≤ F.fiberGap (homogeneous w) (heatBath γ) L ∧ ∀ ε, admissible ε →
  frameLife (M.native (homogeneous w) (heatBath γ) h) L ε .optimal ≤
    nn (Real.log (Real.sqrt 4095 / (replacementThreshold - ε)) / gapLower)

end
end PaperA.Targets
