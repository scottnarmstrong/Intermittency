module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Compact
/-! # Vocabulary specific to the quenched intermittency Challenge -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Distributions

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace QI

/-- A random matrix-valued measure, with the point-space σ-algebra fixed by the vocabulary. -/
abbrev EnergyMeasure (d : ℕ) := Env d → VectorMeasure (Vec d) (Mat d)

theorem shellTopology_one_le_two : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num

theorem shellTopology_one_ne_zero : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero

/-- The locally uniform `C²` topology of the shells, used for the support of a shell law. -/
noncomputable instance shellTopology (d : ℕ) : TopologicalSpace (Shell d) :=
  TopologicalSpace.induced (fun j : Shell d ↦
    letI : NormedAddCommGroup (Vec d →L[ℝ] Mat d) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (Vec d →L[ℝ] Mat d) := ContinuousLinearMap.toNormedSpace
    let h₁ : ContDiff ℝ 1 (fderiv ℝ j.1) := j.contDiff.fderiv_right shellTopology_one_le_two
    ((⟨j.1, j.contDiff.continuous⟩ : C(Vec d, Mat d)),
      (⟨fderiv ℝ j.1, h₁.continuous⟩ : C(Vec d, Vec d →L[ℝ] Mat d)),
      (⟨fderiv ℝ (fderiv ℝ j.1), h₁.continuous_fderiv shellTopology_one_ne_zero⟩ :
        C(Vec d, Vec d →L[ℝ] Vec d →L[ℝ] Mat d)))) inferInstance

/-- Local Bessel-potential membership, tested by all smooth cutoffs supported in `U`. -/
def MemLocalSobolev (s : ℝ) (U : TopologicalSpace.Opens (Vec d)) (u : Vec d → ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  ∀ ζ : 𝓓(U, ℝ), ∃ (v w : Lp ℂ 2 (volume : Measure E)),
    (∀ᵐ x ∂(volume : Measure E), v x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
    TemperedDistribution.besselPotential E ℂ s (Lp.toTemperedDistribution v) =
      Lp.toTemperedDistribution w

/-- `ξ_p` is used only when its defining limit exists and is unique. -/
def inviscidExponent (P : Measure (Env d)) (p : ℝ) (h : ∃! x, IsInviscidExponent P p x) : ℝ :=
  Classical.choose h

/-- `μ_q` is used only when its defining limit exists and is unique. -/
def dissipationExponent (P : Measure (Env d)) (q : ℝ)
    (h : ∃! x, IsDissipationExponent P q x) : ℝ :=
  Classical.choose h

/-- Spatial average of the inviscid dissipation to order `q` in the central ninth. -/
def inviscidDissipationAvg (μ : Env d → VectorMeasure (Vec d) (Mat d)) (q : ℝ)
    (N : ℤ) (ξ : Vec d) (ω : Env d) : ℝ :=
  avg (cells d (-N) (-2)) fun y ↦
    let Q := cube (latticePt (-N) y) (-N)
    (ξ ⬝ᵥ ((volume Q).toReal⁻¹ • μ ω Q) *ᵥ ξ) ^ q

/-- The normalized base-three logarithm, with `log 0 = -∞`. -/
def logRate (N : ℝ) (x : ℝ≥0∞) : EReal :=
  ENNReal.log x * ((N * Real.log 3)⁻¹ : ℝ)

/-- Smooth compactly supported matrix tests on Euclidean space. -/
abbrev NinthTest (d : ℕ) :=
  Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- The squared Sobolev norm of a matrix test, with Mathlib's Fourier normalization. -/
def ninthSobolevNormSq (s : ℝ) (Φ : NinthTest d) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s) *
    ∑ i, ∑ j, ‖FourierTransform.fourier
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2

/-- The dual `H^{-s}` norm, with value `⊤` when the functional is unbounded on the unit ball. -/
def ninthSobolevNegNorm (s : ℝ) (T : NinthTest d → ℝ) : ℝ≥0∞ :=
  iSup fun Φ : NinthTest d ↦ iSup fun _h : ninthSobolevNormSq s Φ ≤ 1 ↦ ‖T Φ‖ₑ

/-- Pair the test with the viscous gradient matrix restricted to the central ninth. -/
def ninthPairing (ν : ℝ) (ω : Env d) (Φ : NinthTest d) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    ((Matrix.of (fun i j ↦ Φ i j x))ᵀ *
      (cube (0 : Vec d) (-2)).indicator (gradMatrix ν 0 ω) (WithLp.ofLp x)).trace

/-- The central-ninth limit in every `L^p(P; H^{-s})` with `p ≥ 1` and `s > γ/2`. -/
def IsNinthLimit (P : Measure (Env d)) (γ : ℝ) (T : Env d → NinthTest d → ℝ) : Prop :=
  (∀ ω, IsLinearMap ℝ (T ω)) ∧ ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p →
    (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦
      ninthSobolevNegNorm s (fun Φ ↦ ninthPairing ν.1 ω Φ - T ω Φ)) P) ∧
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
      ninthSobolevNegNorm s (fun Φ ↦ ninthPairing ν.1 ω Φ - T ω Φ) ^ p ∂P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)

end QI


end
end IntermittencyChallenge
end
