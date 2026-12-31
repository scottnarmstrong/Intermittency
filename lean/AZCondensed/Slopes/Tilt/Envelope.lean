module

public import AZCondensed.Frozen.Defs.defectObservation
public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.topObservationA
public import AZCondensed.Model.Induction.pairObservationRemainder
public import AZCondensed.Model.Induction.topRemainderY
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Ambient.BlockMatrix

/-! # Pointwise envelopes for the descending pairs and the top triple.

The proof of the transpose norm identity is adapted from
`AnomalousScaling/Proof/Recurrence/Matrix.lean`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

/-- The envelope A of the proof of Proposition 8.3. -/
@[expose] def tiltEnvelopeA (M : ABKModel d) (p γ : ℝ) (m L c : ℤ)
    (z z' : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  (1 + matrixOperatorNorm (freshPairMatrix M 0 z m L ω - 1)) *
    (1 + 2 * matrixOperatorNorm (freshPairMatrix M z z' L c ω - 1)) +
    2 * matrixOperatorNorm (twoLevelSigma M m L c z z' ω) / (p * Real.sqrt γ)

/-- The envelope B of the proof of Proposition 8.3. -/
@[expose] def tiltEnvelopeB (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) (p γ : ℝ) (m L c : ℤ)
    (z z' y : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  tiltEnvelopeA M p γ m L c z z' ω *
    vecNorm (observationVector M n e' obs z' c y ω) +
    2 * vecNorm (defectObservation M n e' obs m L c z z' y ω) / (p * Real.sqrt γ)

private theorem tilt_transpose_mulVec_le (A : Mat d) (x : Vec d) :
    vecNorm (matVecMul (matTranspose A) x) ≤ matrixOperatorNorm A * vecNorm x := by
  have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose A) x
  rwa [show matrixOperatorNorm (matTranspose A) = matrixOperatorNorm A by
    rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm,
      show matTranspose A = Matrix.conjTranspose A by ext i j; rfl,
      Matrix.l2_opNorm_conjTranspose]] at h

private theorem tilt_freshNorm_le [NeZero d] (A : Mat d) :
    matrixOperatorNorm A ≤ 1 + matrixOperatorNorm (A - 1) := by
  simpa only [matrixOperatorNorm_one] using
    matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub A (1 : Mat d)

private theorem tilt_vecNorm_add_le (v w : Vec d) :
    vecNorm (v + w) ≤ vecNorm v + vecNorm w :=
  norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w)

private theorem tilt_pair_norm_le [NeZero d] (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) (L c : ℤ) (z z' y : Vec d)
    (ω : ℤ → ShellField d) :
    vecNorm (observationVector M n e' obs z L y ω) ≤
      (1 + matrixOperatorNorm (freshPairMatrix M z z' L c ω - 1)) *
        vecNorm (observationVector M n e' obs z' c y ω) +
        vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) := by
  let v := observationVector M n e' obs z' c y ω
  let P := freshPairMatrix M z z' L c ω
  let r := pairObservationRemainder M n e' obs z z' L c y ω
  have he : observationVector M n e' obs z L y ω =
      matVecMul (matTranspose P) v + r := by
    dsimp [r, pairObservationRemainder, P, v]
    abel
  rw [he]
  exact (tilt_vecNorm_add_le _ _).trans (add_le_add
    ((tilt_transpose_mulVec_le P v).trans
      (mul_le_mul_of_nonneg_right (tilt_freshNorm_le P) (vecNorm_nonneg _))) le_rfl)

/-- Proposition 8.3 (pair recursion). The pointwise pair envelope contracts with factor two. -/
theorem pair_envelope_recursion_of_inputs (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) {p γ : ℝ}
    (hp : 2 ≤ p) (hγ : 0 < γ) (hsmall : p * Real.sqrt γ ≤ 1 / 2)
    (m L c : ℤ) (z z' y : Vec d) (ω : ℤ → ShellField d)
    (hidentities : pairObservationRemainder M n e' obs 0 z m L y ω =
      matVecMul (matTranspose (twoLevelSigma M m L c z z' ω))
        (observationVector M n e' obs z' c y ω) +
      defectObservation M n e' obs m L c z z' y ω) :
    2 * (vecNorm (observationVector M n e' obs z L y ω) +
      vecNorm (pairObservationRemainder M n e' obs 0 z m L y ω) / (p * Real.sqrt γ)) ≤
      tiltEnvelopeB M n e' obs p γ m L c z z' y ω +
      vecNorm (observationVector M n e' obs z' c y ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ) := by
  have := neZero_of_model M
  let s := p * Real.sqrt γ
  have hs : 0 < s := by dsimp [s]; positivity
  let t := matrixOperatorNorm (freshPairMatrix M z z' L c ω - 1)
  let f := matrixOperatorNorm (freshPairMatrix M 0 z m L ω - 1)
  let σ := matrixOperatorNorm (twoLevelSigma M m L c z z' ω)
  let v := vecNorm (observationVector M n e' obs z' c y ω)
  let r := vecNorm (pairObservationRemainder M n e' obs z z' L c y ω)
  let b := vecNorm (defectObservation M n e' obs m L c z z' y ω)
  have heta := tilt_pair_norm_le M n e' obs L c z z' y ω
  change _ ≤ (1 + t) * v + r at heta
  have hρ : vecNorm (pairObservationRemainder M n e' obs 0 z m L y ω) ≤ σ * v + b := by
    rw [hidentities]
    exact (tilt_vecNorm_add_le _ _).trans
      (add_le_add (tilt_transpose_mulVec_le _ _) le_rfl)
  have hr : 2 * r ≤ r / s := by
    apply (le_div_iff₀ hs).2
    calc
      2 * r * s = (2 * s) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (by change 2 * (p * Real.sqrt γ) ≤ 1; linarith)
        (vecNorm_nonneg _)
      _ = r := one_mul _
  have hf : 0 ≤ f * (1 + 2 * t) * v :=
    mul_nonneg (mul_nonneg (matrixOperatorNorm_nonneg _) (by
      have := matrixOperatorNorm_nonneg (freshPairMatrix M z z' L c ω - 1)
      change 0 ≤ t at this
      linarith)) (vecNorm_nonneg _)
  have hρ' := div_le_div_of_nonneg_right hρ hs.le
  change _ / s ≤ (σ * v + b) / s at hρ'
  change 2 * (_ + _ / s) ≤ ((1 + f) * (1 + 2 * t) + 2 * σ / s) * v +
    2 * b / s + v + r / s
  ring_nf at hρ' ⊢ hf heta hr
  linarith only [heta, hρ', hf, hr]

/-- Proposition 8.3 (top envelope). The top triple envelope controls the inflated observation
magnitude. -/
theorem top_envelope_of_inputs (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) {p γ : ℝ}
    (hp : 2 ≤ p) (hγ : 0 < γ)
    (m L c : ℤ) (z z' y : Vec d) (ω : ℤ → ShellField d)
    (hidentities : pairObservationRemainder M n e' obs 0 z m L y ω =
      matVecMul (matTranspose (twoLevelSigma M m L c z z' ω))
        (observationVector M n e' obs z' c y ω) +
      defectObservation M n e' obs m L c z z' y ω) :
    2 * vecNorm (topObservationA M n e' obs m L c z z' y ω) +
      topRemainderY M n e' obs m L c z z' y ω / (p * Real.sqrt γ) ≤
      tiltEnvelopeB M n e' obs p γ m L c z z' y ω +
      (1 + matrixOperatorNorm (freshPairMatrix M 0 z m L ω - 1)) *
        (vecNorm (observationVector M n e' obs z' c y ω) +
          vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ)) := by
  have := neZero_of_model M
  let s := p * Real.sqrt γ
  have hs : 0 < s := by dsimp [s]; positivity
  let P := freshPairMatrix M 0 z m L ω
  let Q := freshPairMatrix M z z' L c ω
  let f := matrixOperatorNorm (P - 1)
  let t := matrixOperatorNorm (Q - 1)
  let σ := matrixOperatorNorm (twoLevelSigma M m L c z z' ω)
  let v := vecNorm (observationVector M n e' obs z' c y ω)
  let r := vecNorm (pairObservationRemainder M n e' obs z z' L c y ω)
  let b := vecNorm (defectObservation M n e' obs m L c z z' y ω)
  have hf : 0 ≤ f := matrixOperatorNorm_nonneg _
  have ht : 0 ≤ t := matrixOperatorNorm_nonneg _
  have hv : 0 ≤ v := vecNorm_nonneg _
  have ha : vecNorm (topObservationA M n e' obs m L c z z' y ω) ≤
      (1 + f) * (1 + t) * v := by
    change vecNorm (matVecMul (matTranspose (Q * P)) _) ≤ _
    exact (tilt_transpose_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right ((matrixOperatorNorm_mul_le Q P).trans
        ((mul_le_mul (tilt_freshNorm_le Q) (tilt_freshNorm_le P)
          (matrixOperatorNorm_nonneg _) (by linarith)).trans_eq (mul_comm _ _))) hv)
  have htilde : vecNorm (matVecMul (matTranspose P)
      (pairObservationRemainder M n e' obs z z' L c y ω)) ≤ (1 + f) * r :=
    (tilt_transpose_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right (tilt_freshNorm_le P) (vecNorm_nonneg _))
  have hβ : vecNorm (pairObservationRemainder M n e' obs 0 z m L y ω) ≤ σ * v + b := by
    rw [hidentities]
    exact (tilt_vecNorm_add_le _ _).trans
      (add_le_add (tilt_transpose_mulVec_le _ _) le_rfl)
  have hY : topRemainderY M n e' obs m L c z z' y ω / s ≤
      ((1 + f) * r + (σ * v + b)) / s :=
    div_le_div_of_nonneg_right (add_le_add htilde hβ) hs.le
  have hσ : 0 ≤ σ * v / s := div_nonneg (mul_nonneg (matrixOperatorNorm_nonneg _) hv) hs.le
  have hb : 0 ≤ b / s := div_nonneg (vecNorm_nonneg _) hs.le
  change 2 * _ + _ / s ≤ ((1 + f) * (1 + 2 * t) + 2 * σ / s) * v +
    2 * b / s + (1 + f) * (v + r / s)
  ring_nf at ha hY hσ hb ⊢
  linarith only [ha, hY, hσ, hb]

end

end AZCondensed.Slopes
