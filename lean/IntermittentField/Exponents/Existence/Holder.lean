module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality in the order `p` for cell-averaged moments (08:271-272)

For nonnegative functions `g i` on a probability space and a finite index set, let
`exexistMom μ g p = ∫ ⨍_i (g i)^p dμ` (as a lintegral). Then `p ↦ log exexistMom μ g p` is convex
(`exexistMom_convex`) and `p ↦ p⁻¹ log exexistMom μ g p` is nondecreasing (`exexistMom_mono`).
-/

public section

open MeasureTheory

namespace IntermittentField

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- `∫ ⨍_i (g i)^p dμ`. -/
@[expose] noncomputable def exexistMom (μ : Measure Ω) (g : ι → Ω → ℝ) (p : ℝ) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal ((∑ i, g i ω ^ p) / Fintype.card ι) ∂μ

private theorem exexist_sum_holder {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {w : ℝ} (hw : 0 ≤ w)
    {p q t : ℝ} (hr : t * p + (1 - t) * q ≠ 0) (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ i, w * g i ^ (t * p + (1 - t) * q) ≤
      (∑ i, w * g i ^ p) ^ t * (∑ i, w * g i ^ q) ^ (1 - t) := by
  have hpq : (1 / t).HolderConjugate (1 / (1 - t)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div ht0]; exact ht1
    · rw [one_div, one_div, inv_inv, inv_inv]; ring
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun i ↦ (w * g i ^ p) ^ t) (g := fun i ↦ (w * g i ^ q) ^ (1 - t))
    (fun i _ ↦ Real.rpow_nonneg (mul_nonneg hw (Real.rpow_nonneg (hg i) p)) t)
    (fun i _ ↦ Real.rpow_nonneg (mul_nonneg hw (Real.rpow_nonneg (hg i) q)) _)
  have e1 : ∀ a : ℝ, 0 ≤ a → (a ^ t) ^ (1 / t) = a := fun a ha ↦ by
    rw [← Real.rpow_mul ha, mul_one_div_cancel ht0.ne', Real.rpow_one]
  have e2 : ∀ a : ℝ, 0 ≤ a → (a ^ (1 - t)) ^ (1 / (1 - t)) = a := fun a ha ↦ by
    rw [← Real.rpow_mul ha, mul_one_div_cancel (sub_pos.2 ht1).ne', Real.rpow_one]
  simp only [fun i ↦ e1 _ (mul_nonneg hw (Real.rpow_nonneg (hg i) p)),
    fun i ↦ e2 _ (mul_nonneg hw (Real.rpow_nonneg (hg i) q)), one_div_one_div] at h1
  refine le_trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_) h1
  rw [Real.mul_rpow hw (Real.rpow_nonneg (hg i) p), Real.mul_rpow hw (Real.rpow_nonneg (hg i) q),
    ← Real.rpow_mul (hg i), ← Real.rpow_mul (hg i)]
  have : w = w ^ t * w ^ (1 - t) := by
    rw [← Real.rpow_add' hw (by linarith)]; simp
  calc w * g i ^ (t * p + (1 - t) * q)
      = (w ^ t * w ^ (1 - t)) * (g i ^ (p * t) * g i ^ (q * (1 - t))) := by
        rw [← this, ← Real.rpow_add' (hg i) (by rwa [mul_comm p t, mul_comm q (1 - t)])]
        congr 2; ring
    _ = _ := by ring

private theorem exexist_aemeasurable {μ : Measure Ω} {g : ι → Ω → ℝ} (hg : ∀ i, AEMeasurable (g i) μ)
    (p : ℝ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((∑ i, g i ω ^ p) / Fintype.card ι)) μ :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hg i).pow_const p).div_const _)

private theorem exexist_sum_div {g : ι → ℝ} (p : ℝ) :
    (∑ i, g i ^ p) / Fintype.card ι = ∑ i, (Fintype.card ι : ℝ)⁻¹ * g i ^ p := by
  rw [Finset.sum_div, Finset.sum_congr rfl fun i _ ↦ div_eq_inv_mul _ _]

/-- Hölder in the order (any exponents with `t p + (1-t) q ≠ 0`). -/
private theorem exexist_convex_aux {μ : Measure Ω} (g : ι → Ω → ℝ) (hg0 : ∀ i ω, 0 ≤ g i ω)
    (hg : ∀ i, AEMeasurable (g i) μ) {p q t : ℝ} (hr : t * p + (1 - t) * q ≠ 0) (ht0 : 0 < t)
    (ht1 : t < 1) :
    exexistMom μ g (t * p + (1 - t) * q) ≤ exexistMom μ g p ^ t * exexistMom μ g q ^ (1 - t) := by
  unfold exexistMom
  refine le_trans (lintegral_mono fun ω ↦ ?_) (ENNReal.lintegral_mul_norm_pow_le
    (exexist_aemeasurable hg p) (exexist_aemeasurable hg q) ht0.le (sub_pos.2 ht1).le (by ring))
  have hw : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  have hm : ∀ r : ℝ, 0 ≤ (∑ i, g i ω ^ r) / Fintype.card ι := fun r ↦
    div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hg0 i ω) r) (by positivity)
  rw [ENNReal.ofReal_rpow_of_nonneg (hm p) ht0.le,
    ENNReal.ofReal_rpow_of_nonneg (hm q) (sub_pos.2 ht1).le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hm p) t)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [exexist_sum_div, exexist_sum_div, exexist_sum_div]
  exact exexist_sum_holder (fun i ↦ hg0 i ω) hw hr ht0 ht1

/-- Hölder in the order: `𝒮_{tp+(1-t)q} ≤ 𝒮_p^t 𝒮_q^{1-t}`. -/
theorem exexistMom_convex {μ : Measure Ω} (g : ι → Ω → ℝ) (hg0 : ∀ i ω, 0 ≤ g i ω)
    (hg : ∀ i, AEMeasurable (g i) μ) {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht0 : 0 < t)
    (ht1 : t < 1) :
    exexistMom μ g (t * p + (1 - t) * q) ≤ exexistMom μ g p ^ t * exexistMom μ g q ^ (1 - t) :=
  exexist_convex_aux g hg0 hg (by nlinarith) ht0 ht1

/-- Lyapunov: `𝒮_p ≤ 𝒮_q^{p/q}` for `0 < p ≤ q`, on a probability space (Hölder between `q` and `0`). -/
theorem exexistMom_mono [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] (g : ι → Ω → ℝ)
    (hg0 : ∀ i ω, 0 ≤ g i ω) (hg : ∀ i, AEMeasurable (g i) μ) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) : exexistMom μ g p ≤ exexistMom μ g q ^ (p / q) := by
  rcases hpq.eq_or_lt with rfl | hlt
  · simp [div_self hp.ne']
  have hq : 0 < q := hp.trans hlt
  have h := exexist_convex_aux (μ := μ) g hg0 hg (p := q) (q := 0) (t := p / q)
    (by rw [mul_zero, add_zero, div_mul_cancel₀ _ hq.ne']; exact hp.ne') (div_pos hp hq)
    ((div_lt_one hq).2 hlt)
  have h0 : exexistMom μ g 0 = 1 := by
    simp [exexistMom, Fintype.card_ne_zero]
  rwa [mul_zero, add_zero, div_mul_cancel₀ _ hq.ne', h0, ENNReal.one_rpow, mul_one] at h

end IntermittentField
