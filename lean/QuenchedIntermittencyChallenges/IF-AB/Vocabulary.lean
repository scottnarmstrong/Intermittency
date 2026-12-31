module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
/-! # Sobolev and scaling vocabulary for IF-AB -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

/-! ### The Sobolev and scaling vocabulary of Theorem 3.1 -/

theorem shellDilate_skew (γ : ℝ) (k n : ℤ) (ω : Env d) (x : Vec d) :
    ((3 : ℝ) ^ (-γ * (k : ℝ)) • ω (n + k) ((3 : ℝ) ^ k • x))ᵀ =
      -((3 : ℝ) ^ (-γ * (k : ℝ)) • ω (n + k) ((3 : ℝ) ^ k • x)) := by
  rw [Matrix.transpose_smul, (ω (n + k)).skew, smul_neg]

/-- The dilation of the environment by one triadic scale factor `3^k`. -/
def shellDilate (γ : ℝ) (k : ℤ) (ω : Env d) : Env d := fun n ↦
  ⟨fun x ↦ (3 : ℝ) ^ (-γ * (k : ℝ)) • ω (n + k) ((3 : ℝ) ^ k • x),
   (ω (n + k)).contDiff.comp (contDiff_id.const_smul ((3 : ℝ) ^ k)) |>.const_smul ((3 : ℝ) ^ (-γ * (k : ℝ))),
   shellDilate_skew γ k n ω⟩

/-- Bessel-potential norm bound for an `L²` function, in Euclidean coordinates. -/
def HasSobolevNormLE {d : ℕ} (s : ℝ)
    (f : Vec d → ℝ) (C : ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  ∃ (u v : Lp ℂ 2 (volume : Measure E)),
    (∀ᵐ x ∂(volume : Measure E), u x = Complex.ofReal (f (WithLp.ofLp x))) ∧
    TemperedDistribution.besselPotential E ℂ s (MeasureTheory.Lp.toTemperedDistribution u) =
      MeasureTheory.Lp.toTemperedDistribution v ∧
    ‖v‖ ≤ C

/-- Local Bessel-potential membership, tested after multiplication by smooth cutoffs. -/
def MemLocalSobolev {d : ℕ}
    (s : ℝ) (U : TopologicalSpace.Opens (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∀ zeta : TestFunction U ℝ ⊤, ∃ C : ℝ, HasSobolevNormLE s (fun x => zeta x * u x) C

/-- Matrix test fields, componentwise smooth with compact support. -/
abbrev MatrixTest (d : ℕ) :=
  Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- Evaluate a matrix test field. -/
def testMatrix (Φ : MatrixTest d) (x : EuclideanSpace ℝ (Fin d)) : Mat d :=
  Matrix.of fun i j ↦ Φ i j x

/-- Squared Fourier Sobolev norm of a matrix test field. -/
def sobolevNormSq (s : ℝ)
    (Φ : MatrixTest d) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s) *
    ∑ i, ∑ j, ‖FourierTransform.fourier
      (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2

/-- The dual Sobolev norm, infinite for an unbounded pairing. -/
def sobolevNegNorm (s : ℝ)
    (L : (MatrixTest d) → ℝ) : ℝ≥0∞ :=
  ⨆ (Φ : MatrixTest d)
    (_ : sobolevNormSq s Φ ≤ 1), ‖L Φ‖ₑ

/-- Frobenius pairing integrated over Euclidean space. -/
def funPairing (Φ g : EuclideanSpace ℝ (Fin d) → Mat d) : ℝ :=
  ∫ x, ((Φ x)ᵀ * g x).trace

/-- The distribution `𝟙_D J⁰₀`, with affine boundary values accounted for in the diagonal term. -/
def signedGradientPairing (ω : Env d)
    (Φ : EuclideanSpace ℝ (Fin d) → Mat d) : ℝ :=
  (∑ i, ∑ k, -∫ x, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
      (Pi.single k 1) ⬝ᵥ (WithLp.ofLp x)) *
        fderiv ℝ (fun y ↦ Φ y i k) x (EuclideanSpace.single i 1)) +
    ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Φ x k k

/-- Dual pairing by convergence on test sequences approximating the second argument. -/
def IsSobolevPairing (s : ℝ)
    (L : (MatrixTest d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Mat d) (c : ℝ) : Prop :=
  (∃ φ : ℕ → MatrixTest d,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i k, HasSobolevNormLE s
      (fun y : Vec d ↦ φ n i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) ε) ∧
  ∀ φ : ℕ → MatrixTest d,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i k, HasSobolevNormLE s
      (fun y : Vec d ↦ φ n i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) ε) →
    Tendsto (fun n ↦ L (φ n)) atTop (𝓝 c)

/-- The value of the dual pairing, extended by zero when the pairing is undefined. -/
def sobolevPairing (s : ℝ)
    (L : (MatrixTest d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Mat d) : ℝ :=
  @dite _ (∃ c, IsSobolevPairing s L g c) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ 0)

end
end IntermittencyChallenge
end
