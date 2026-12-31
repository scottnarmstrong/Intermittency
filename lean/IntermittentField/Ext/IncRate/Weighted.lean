module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted `L²` norms and Hölder's inequality (08:392-399, proof of Proposition 11.8)

For `p ≥ 2`, a weight `η ≥ 0` and `M = ∫ η^p`, the proof of Proposition 11.8 uses the norm
`‖Y‖_η = (M⁻¹ ∫ η^{p-2} Y²)^{1/2}`, for which `‖Y‖_η ≤ M^{-1/p} (∫ |Y|^p)^{1/p}` (Hölder's inequality), and
Minkowski's inequality. `incrate_weighted_lower` combines them: if `|G| ≤ |X| + |E|`,
`‖G‖_η ≥ a` and `‖E‖_η ≤ b`, then `(∫ |X|^p)^{1/p} ≥ (a - b) M^{1/p}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IntermittentField

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder's inequality with the weight `η^{p-2}`: `∫ η^{p-2} X² ≤ (∫ η^p)^{1-2/p} (∫ |X|^p)^{2/p}`. -/
theorem incrate_holder_weighted {p : ℝ} (hp : 2 ≤ p) {η X : Ω → ℝ} (hη : AEMeasurable η μ)
    (hX : AEMeasurable X μ) (hη0 : ∀ ω, 0 ≤ η ω) :
    ∫⁻ ω, ENNReal.ofReal (η ω ^ (p - 2) * X ω ^ 2) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (η ω ^ p) ∂μ) ^ (1 - 2 / p) *
        (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (2 / p) := by
  rcases hp.eq_or_lt with h2 | h2
  · subst h2
    simp only [sub_self, Real.rpow_zero, one_mul, div_self (two_ne_zero' ℝ),
      ENNReal.rpow_zero, ENNReal.rpow_one, one_mul]
    refine (lintegral_congr fun ω ↦ ?_).le
    rw [Real.rpow_two, sq_abs]
  have hp0 : 0 < p := by linarith
  have hq : (p / (p - 2)).HolderConjugate (p / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (by linarith)).2 (by linarith), ?_⟩
    field_simp
    ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq (f := fun ω ↦ ENNReal.ofReal (η ω ^ (p - 2)))
    (g := fun ω ↦ ENNReal.ofReal (X ω ^ 2))
    ((hη.pow_const _).ennreal_ofReal) ((hX.pow_const _).ennreal_ofReal)
  have e1 : ∀ ω, ENNReal.ofReal (η ω ^ (p - 2)) ^ (p / (p - 2)) = ENNReal.ofReal (η ω ^ p) := fun ω ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hη0 ω) _) (by positivity),
      ← Real.rpow_mul (hη0 ω)]
    congr 2
    field_simp
  have e2 : ∀ ω, ENNReal.ofReal (X ω ^ 2) ^ (p / 2) = ENNReal.ofReal (|X ω| ^ p) := fun ω ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), ← sq_abs (X ω),
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 2
    push_cast
    ring
  have e3 : 1 / (p / (p - 2)) = 1 - 2 / p := by field_simp
  have e4 : 1 / (p / 2) = 2 / p := by field_simp
  simp only [Pi.mul_apply, e1, e2, e3, e4] at h
  refine le_trans (lintegral_mono fun ω ↦ le_of_eq ?_) h
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hη0 ω) _)]

private theorem incrate_ofReal_sq_rpow {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hx]

/-- Minkowski's inequality in the weighted `L²`: `|G| ≤ |X| + |E|` gives
`(∫ w G²)^{1/2} ≤ (∫ w X²)^{1/2} + (∫ w E²)^{1/2}`, for a weight `w ≥ 0`. -/
theorem incrate_minkowski_weighted {w G X E : Ω → ℝ} (hw : AEMeasurable w μ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hX : AEMeasurable X μ) (hE : AEMeasurable E μ) (hGXE : ∀ ω, |G ω| ≤ |X ω| + |E ω|) :
    (∫⁻ ω, ENNReal.ofReal (w ω * G ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ ω, ENNReal.ofReal (w ω * X ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ ω, ENNReal.ofReal (w ω * E ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  have hsq : ∀ (Y : Ω → ℝ) ω, ENNReal.ofReal (Real.sqrt (w ω) * |Y ω|) ^ (2 : ℝ) =
      ENNReal.ofReal (w ω * Y ω ^ 2) := fun Y ω ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (by norm_num),
      Real.rpow_two, mul_pow, Real.sq_sqrt (hw0 ω), sq_abs]
  have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.sqrt (w ω) * |X ω|)) μ :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hw).mul
      (continuous_abs.measurable.comp_aemeasurable hX)).ennreal_ofReal
  have hg : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.sqrt (w ω) * |E ω|)) μ :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hw).mul
      (continuous_abs.measurable.comp_aemeasurable hE)).ennreal_ofReal
  have h := ENNReal.lintegral_Lp_add_le hf hg (one_le_two : (1 : ℝ) ≤ 2)
  simp only [Pi.add_apply, hsq] at h
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by norm_num)) h
  rw [← hsq G ω]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ENNReal.ofReal (Real.sqrt (w ω) * |G ω|)
      ≤ ENNReal.ofReal (Real.sqrt (w ω) * (|X ω| + |E ω|)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hGXE ω) (Real.sqrt_nonneg _))
    _ ≤ _ := by
        rw [mul_add]
        exact ENNReal.ofReal_add_le

/-- If `|G| ≤ |X| + |E|`, `∫ η^{p-2} G² ≥ a² M` and `∫ η^{p-2} E² ≤ b² M` with `M = ∫ η^p`, then
`(a - b) M^{1/p} ≤ (∫ |X|^p)^{1/p}`. -/
theorem incrate_weighted_lower {p : ℝ} (hp : 2 ≤ p) {η G E X : Ω → ℝ} (hη : AEMeasurable η μ)
    (hX : AEMeasurable X μ) (hE : AEMeasurable E μ) (hη0 : ∀ ω, 0 ≤ η ω) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hM0 : ∫⁻ ω, ENNReal.ofReal (η ω ^ p) ∂μ ≠ 0)
    (hMtop : ∫⁻ ω, ENNReal.ofReal (η ω ^ p) ∂μ ≠ ⊤)
    (hGa : ENNReal.ofReal (a ^ 2) * ∫⁻ ω, ENNReal.ofReal (η ω ^ p) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (η ω ^ (p - 2) * G ω ^ 2) ∂μ)
    (hEb : ∫⁻ ω, ENNReal.ofReal (η ω ^ (p - 2) * E ω ^ 2) ∂μ ≤
      ENNReal.ofReal (b ^ 2) * ∫⁻ ω, ENNReal.ofReal (η ω ^ p) ∂μ)
    (hGXE : ∀ ω, |G ω| ≤ |X ω| + |E ω|) :
    ENNReal.ofReal (a - b) * (∫⁻ ω, ENNReal.ofReal (η ω ^ p) ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set M := ∫⁻ ω, ENNReal.ofReal (η ω ^ p) ∂μ with hM
  set Nx := ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ with hNx
  have hηp : AEMeasurable (fun ω ↦ η ω ^ (p - 2)) μ := hη.pow_const _
  have hmink := incrate_minkowski_weighted hηp (fun ω ↦ Real.rpow_nonneg (hη0 ω) _) hX hE hGXE
  have hhol := incrate_holder_weighted hp hη hX hη0
  -- the three bounds, as `1/2` powers
  have h1 : ENNReal.ofReal a * M ^ (1 / 2 : ℝ) ≤
      (∫⁻ ω, ENNReal.ofReal (η ω ^ (p - 2) * G ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [← incrate_ofReal_sq_rpow ha, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow hGa (by norm_num)
  have h2 : (∫⁻ ω, ENNReal.ofReal (η ω ^ (p - 2) * E ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal b * M ^ (1 / 2 : ℝ) := by
    rw [← incrate_ofReal_sq_rpow hb, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow hEb (by norm_num)
  set W := M ^ ((1 : ℝ) / 2 - 1 / p) with hW
  have hexp : (0 : ℝ) ≤ 1 / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith
  have hW0 : W ≠ 0 := by
    rw [hW]; exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hM0) hMtop).ne'
  have hWtop : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp hMtop
  have h3 : (∫⁻ ω, ENNReal.ofReal (η ω ^ (p - 2) * X ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ W * Nx ^ (1 / p) := by
    refine (ENNReal.rpow_le_rpow hhol (by norm_num)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hW,
      show (1 - 2 / p) * (1 / 2) = 1 / 2 - 1 / p by ring, show 2 / p * (1 / 2) = 1 / p by ring]
  have hM2 : M ^ (1 / 2 : ℝ) = M ^ (1 / p) * W := by
    rw [hW, ← ENNReal.rpow_add _ _ hM0 hMtop]
    congr 1
    ring
  have hkey : ENNReal.ofReal a * M ^ (1 / 2 : ℝ) ≤ W * Nx ^ (1 / p) + ENNReal.ofReal b * M ^ (1 / 2 : ℝ) :=
    h1.trans (hmink.trans (add_le_add h3 h2))
  rcases eq_or_ne (Nx ^ (1 / p)) ⊤ with hNt | hNt
  · rw [hNt]
    exact le_top.trans_eq (by simp)
  have hMp : M ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hMtop
  have hU : M ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hMtop
  rw [ENNReal.ofReal_sub _ hb]
  have h4 : (ENNReal.ofReal a - ENNReal.ofReal b) * M ^ (1 / 2 : ℝ) ≤ W * Nx ^ (1 / p) := by
    rw [ENNReal.sub_mul (fun _ _ ↦ hU)]
    exact tsub_le_iff_right.2 hkey
  rw [hM2] at h4
  refine (ENNReal.mul_le_mul_iff_left hW0 hWtop).1 ?_
  calc _ = (ENNReal.ofReal a - ENNReal.ofReal b) * (M ^ (1 / p) * W) := by ring
    _ ≤ W * Nx ^ (1 / p) := h4
    _ = _ := mul_comm _ _

end IntermittentField
