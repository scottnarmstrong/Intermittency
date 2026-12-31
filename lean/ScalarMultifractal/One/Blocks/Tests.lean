module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Prelim.Defs.Weighted
public import IntermittentField.Frozen.Defs.cubeError
public import ScalarMultifractal.One.Blocks.FreshEnv
public import ScalarMultifractal.One.Blocks.Pattern
public import ScalarMultifractal.One.Blocks.Restrict

/-! # The block tests (Section 14.1, Step 2c)

Source: `sections/14b-one.tex:66-72`. The tests (i)--(iii) for a pair of a cell `Q = q + □_r` and a
child `R = ρ + □_{r-1}`, and the scales of the blocks of a point. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ} [NeZero d]

/-- `M^S_W`, for the window `W` of index `i` of `(q + □_r, ρ + □_{r-1})`. -/
@[expose] noncomputable def windowPart (γ : ℝ) (S : Set (EReal × EReal))
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (s₀ : ℕ) (r : ℤ) (q ρ : Vec d) (i : ℕ)
    (ω : ℤ → ShellField d) : VectorMeasure (Vec d) (Mat d) :=
  dimRestrict S (μ (freshEnv γ (windowCentre s₀ r q ρ i) (r - s₀) ω)) (hμ _)

/-- Test (i): `M^S_{W_i} ∈ Z` and `e(W_i; w) ≤ η` for every `i < J`, and
`J⁻¹ ∑_i M^S_{W_i}(D) ⪰ β Id`. -/
@[expose] def FreshTest (M : ABKModel d) (S : Set (EReal × EReal))
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (Z : Set (VectorMeasure (Vec d) (Mat d)))
    (β η : ℝ) (J s₀ : ℕ) (r : ℤ) (q ρ : Vec d) (ω : ℤ → ShellField d) : Prop :=
  (∀ i < J, windowPart M.gamma S μ hμ s₀ r q ρ i ω ∈ Z ∧
    cubeError M (r - s₀) (windowCentre s₀ r q ρ i) (r - s₀) (1 / 32) ω ≤ η) ∧
  ∀ ξ : Vec d, β * vecNormSq ξ ≤ vecDot ξ (matVecMul
    ((J : ℝ)⁻¹ • ∑ i : Fin J, windowPart M.gamma S μ hμ s₀ r q ρ i ω Set.univ) ξ)

/-- Test (ii): the shells above the windows are small. -/
@[expose] def ShellTest (M : ABKModel d) (η : ℝ) (J s₀ : ℕ) (r : ℤ) (q ρ : Vec d)
    (ω : ℤ → ShellField d) : Prop :=
  ∀ i < J, skewSize (sigmaBar M (r - s₀)) (r - s₀) (cube (windowCentre s₀ r q ρ i) (r - s₀))
    (shellBand ω (r - s₀) 0) ≤ ENNReal.ofReal η

/-- Test (iii), which is (T1) of the comparison lemma for `Q`. -/
@[expose] def ErrorTest (M : ABKModel d) (ε₂ : ℝ) (b : ℕ) (r : ℤ) (q : Vec d)
    (ω : ℤ → ShellField d) : Prop :=
  (∀ k ∈ Finset.Icc (r + 2) (r + 2 + b), cubeError M 0 q k (1 / 32) ω ≤ ε₂) ∧
    cubeError M (r + 2) q (r + 2) (1 / 32) ω ≤ ε₂

/-- A block is successful if it passes the tests (i)--(iii). -/
@[expose] def IsSuccessful (M : ABKModel d) (S : Set (EReal × EReal))
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (Z : Set (VectorMeasure (Vec d) (Mat d)))
    (β η ε₂ : ℝ) (J s₀ b : ℕ) (r : ℤ) (q ρ : Vec d) (ω : ℤ → ShellField d) : Prop :=
  FreshTest M S μ hμ Z β η J s₀ r q ρ ω ∧ ShellTest M η J s₀ r q ρ ω ∧ ErrorTest M ε₂ b r q ω

end ScalarMultifractal.One.Blocks
