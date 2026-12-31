module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Conventions.Frob.Pull
import QuenchedIntermittency.Window.Lower.Main.Average

/-! # From a net to all slopes and directions

`sections/11-increments.tex:47` (Step 1 of the proof of Proposition 11.2). Off an event of small probability
the average of `|𝔹|_F^p` is at most a multiple of `𝓢_p`, and there a lower bound for the average of
`|e · 𝔹 ζ₀|^p` passes to the averages of `|v · 𝔹 ζ|^p` for `ζ` near `ζ₀` and `v` near `e`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal

variable {d : ℕ}

private theorem abs_vecDot_matVecMul_le (A : Mat d) (v w : Vec d) :
    |vecDot v (matVecMul A w)| ≤ vecNorm v * vecNorm w * matrixFrobeniusNorm A := by
  have h : vecNorm (matVecMul A w) ≤ matrixFrobeniusNorm A * vecNorm w :=
    abs_le_of_sq_le_sq' (by
      rw [mul_pow, Real.sq_sqrt (matrixFrobeniusNormSq_nonneg A), vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
      exact vecNormSq_matVecMul_le_matrixFrobeniusNormSq_mul_vecNormSq A w)
      (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)) |>.2
  exact (abs_vecDot_le_vecNorm_mul_vecNorm v _).trans
    ((mul_le_mul_of_nonneg_left h (vecNorm_nonneg v)).trans_eq (by ring))

/-- The change of `v · A ζ` under small changes of both vectors. -/
private theorem abs_vecDot_le_add (A : Mat d) {e v ζ ζ₀ : Vec d} (he : vecNorm e = 1) (hζ : vecNorm ζ = 1)
    {δ : ℝ} (hv : vecNorm (v - e) ≤ δ) (hz : vecNorm (ζ - ζ₀) ≤ δ) :
    |vecDot e (matVecMul A ζ₀)| ≤ |vecDot v (matVecMul A ζ)| + 2 * δ * matrixFrobeniusNorm A := by
  have hF : 0 ≤ matrixFrobeniusNorm A := Real.sqrt_nonneg _
  have h₁ := (abs_vecDot_matVecMul_le A (v - e) ζ).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hv (vecNorm_nonneg ζ)).trans_eq (by rw [hζ, mul_one])) hF)
  have h₂ := (abs_vecDot_matVecMul_le A e (ζ - ζ₀)).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hz (vecNorm_nonneg e)).trans_eq (by rw [he, one_mul])) hF)
  have hsplit : vecDot e (matVecMul A ζ₀) =
      vecDot v (matVecMul A ζ) - vecDot (v - e) (matVecMul A ζ) - vecDot e (matVecMul A (ζ - ζ₀)) := by
    change e ⬝ᵥ A.mulVec ζ₀ = v ⬝ᵥ A.mulVec ζ - (v - e) ⬝ᵥ A.mulVec ζ - e ⬝ᵥ A.mulVec (ζ - ζ₀)
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [hsplit]
  refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  linarith only [h₁, h₂]

/-- **From a net point to its neighbours.** -/
theorem lower_bound_of_net_point {S : Set (Fin d → ℤ)} (hS : S.Finite) (B : S → Mat d) {p c s K δ : ℝ}
    (hp : 1 ≤ p) (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hsmall : 2 * δ * K ^ (1 / p) ≤ c)
    (hF : (cellAvg S fun y ↦ matrixFrobeniusNorm (B y) ^ p) ≤ K * s) {e v ζ ζ₀ : Vec d}
    (he : vecNorm e = 1) (hζ : vecNorm ζ = 1) (hv : vecNorm (v - e) ≤ δ) (hz : vecNorm (ζ - ζ₀) ≤ δ)
    (h0 : (2 * c) ^ p * s ≤ cellAvg S fun y ↦ |vecDot e (matVecMul (B y) ζ₀)| ^ p) :
    c ^ p * s ≤ cellAvg S fun y ↦ |vecDot v (matVecMul (B y) ζ)| ^ p := by
  let : Fintype S := hS.fintype
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hN (y : S) : 0 ≤ matrixFrobeniusNorm (B y) := Real.sqrt_nonneg _
  have hroot {x : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hscale {x : ℝ} (hx : 0 ≤ x) : (x ^ p * s) ^ (1 / p) = x * s ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) hs, hroot hx]
  have hmink := QuenchedIntermittency.Window.qiwinlowB_average_rpow_le hp
    (fun y ↦ |vecDot e (matVecMul (B y) ζ₀)| ^ p) (fun y ↦ |vecDot v (matVecMul (B y) ζ)| ^ p)
    (fun y ↦ (2 * δ) ^ p * matrixFrobeniusNorm (B y) ^ p) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun y ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hN y) _)) fun y ↦ by
      rw [← Real.mul_rpow (by positivity) (hN y), hroot (abs_nonneg _), hroot (abs_nonneg _),
        hroot (mul_nonneg (by positivity) (hN y))]
      exact abs_vecDot_le_add (B y) he hζ hv hz
  rw [← Finset.mul_sum, mul_div_assoc] at hmink
  simp only [← Nat.card_eq_fintype_card, ← finsum_eq_sum_of_fintype] at hmink
  have hA0 : 0 ≤ cellAvg S fun y ↦ |vecDot v (matVecMul (B y) ζ)| ^ p :=
    div_nonneg (finsum_nonneg fun _ ↦ by positivity) (Nat.cast_nonneg _)
  have hF0 : 0 ≤ cellAvg S fun y ↦ matrixFrobeniusNorm (B y) ^ p :=
    div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (hN y) _) (Nat.cast_nonneg _)
  have herr : ((2 * δ) ^ p * cellAvg S fun y ↦ matrixFrobeniusNorm (B y) ^ p) ^ (1 / p) ≤ c * s ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) hF0, hroot (by positivity)]
    calc _ ≤ 2 * δ * (K * s) ^ (1 / p) := by gcongr
      _ = 2 * δ * K ^ (1 / p) * s ^ (1 / p) := by rw [Real.mul_rpow hK hs, ← mul_assoc]
      _ ≤ _ := by gcongr
  have hlow := Real.rpow_le_rpow (by positivity) h0 (show 0 ≤ 1 / p by positivity)
  rw [hscale (by positivity)] at hlow
  have hmink := hlow.trans (hmink.trans (add_le_add le_rfl herr))
  rw [← Real.rpow_le_rpow_iff (by positivity) hA0 (show 0 < 1 / p by positivity), hscale hc.le]
  change _ ≤ (cellAvg S fun y ↦ |vecDot v (matVecMul (B y) ζ)| ^ p) ^ (1 / p) + _ at hmink
  linarith only [hmink]

/-- **The average of the Frobenius norms.** It exceeds `ε⁻¹ d^{p/2} 𝓢_p(l; n)` with probability at most `ε`. -/
theorem measure_frobenius_average_gt_le (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l)
    {p : ℝ} (hp : 2 ≤ p) {e' : Vec d} (he' : vecNorm e' = 1) {ε : ℝ} (hε : 0 < ε) :
    haveI := neZero_of_model M
    structureFn M e' p l n hl ≠ 0 → structureFn M e' p l n hl ≠ ⊤ →
    M.P.toMeasure {ω | ε⁻¹ * (d : ℝ) ^ (p / 2) * (structureFn M e' p l n hl).toReal <
      cellAvg (cellIndex d n (l - 2)) fun y ↦
        matrixFrobeniusNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ^ p} ≤ ENNReal.ofReal ε := by
  have := neZero_of_model M
  intro hS hS'
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlow := (columns_signedPerm_moment_bounds hd hcstar M hM hR hl hp e' he').2.2.1
  dsimp only at hlow
  set S := structureFn M e' p l n hl
  have hmeas := exconv_measurable_cellAvg M hl (f := fun A ↦ matrixFrobeniusNorm A ^ p) (by
    refine (Real.continuous_rpow_const (by linarith only [hp])).measurable.comp ?_
    unfold matrixFrobeniusNorm matrixFrobeniusNormSq
    fun_prop)
  have hmark := mul_meas_ge_le_lintegral (μ := M.P.toMeasure) hmeas
    (ENNReal.ofReal (ε⁻¹ * (d : ℝ) ^ (p / 2) * S.toReal))
  have h := (mul_le_mul_right hmark (ENNReal.ofReal ((d : ℝ) ^ (-p / 2)))).trans hlow
  have hcoef : ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * ENNReal.ofReal (ε⁻¹ * (d : ℝ) ^ (p / 2) * S.toReal) =
      S * ENNReal.ofReal ε⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), show (d : ℝ) ^ (-p / 2) * (ε⁻¹ * (d : ℝ) ^ (p / 2) * S.toReal) =
      S.toReal * ε⁻¹ by
        rw [show (d : ℝ) ^ (-p / 2) * (ε⁻¹ * (d : ℝ) ^ (p / 2) * S.toReal) =
          (d : ℝ) ^ (-p / 2) * (d : ℝ) ^ (p / 2) * (S.toReal * ε⁻¹) by ring, ← Real.rpow_add hd0,
          show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero, one_mul],
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS']
  rw [← mul_assoc, hcoef, mul_assoc] at h
  have h := (ENNReal.mul_le_mul_iff_right hS hS').1 (h.trans_eq (mul_one S).symm)
  rw [ENNReal.ofReal_inv_of_pos hε, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top, one_mul] at h
  exact (measure_mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (le_of_lt hω)).trans h

end ScalarMultifractal
