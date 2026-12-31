module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The time weights of Proposition 4.8, Step 1 (*Lagrangian intermittency*)

`sections/12-decay.tex:12`: the short-time weight `ρ(r) = τ⁻¹ ρ₀(r / τ)` and the time cutoff
`χ(t) = χ₀(t / T)`.
-/

public section

open MeasureTheory

namespace LagrangianIntermittency.Decay

/-- Time weights `ρ₀` and `χ₀` as in 12:12 exist. -/
theorem lldec1b_exists_weights :
    ∃ ρ₀ χ₀ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ₀ ∧ tsupport ρ₀ ⊆ Set.Ioo 0 1 ∧ (∀ s, 0 ≤ ρ₀ s) ∧
      ∫ s, ρ₀ s = 1 ∧ ContDiff ℝ (⊤ : ℕ∞) χ₀ ∧ tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8) ∧
      (∀ t, 0 ≤ χ₀ t) ∧ (∀ t, χ₀ t ≤ 1) ∧ ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), χ₀ t = 1 := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let g : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, g, f.contDiff_normed, ?_, f.nonneg_normed, f.integral_normed,
    g.contDiff, ?_, fun _ ↦ g.nonneg, fun _ ↦ g.le_one, fun t ht ↦ g.one_of_mem_closedBall ?_⟩
  · rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Set.Icc_subset_Ioo (by norm_num [f]) (by norm_num [f])
  · rw [g.tsupport_eq, Real.closedBall_eq_Icc]
    exact Set.Icc_subset_Icc (by norm_num [g]) (by norm_num [g])
  · rw [Real.closedBall_eq_Icc]
    exact ⟨le_trans (by norm_num [g]) ht.1, ht.2.trans (by norm_num [g])⟩

/-- The cutoff `χ(t) = χ₀(t / T)`. -/
theorem lldec1b_cutoff {χ₀ : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ χ₀ (t / T)) ∧ HasCompactSupport (fun t ↦ χ₀ (t / T)) ∧
      tsupport (fun t ↦ χ₀ (t / T)) ⊆ Set.Icc (T / 8) (7 * T / 8) := by
  have h : tsupport (fun t ↦ χ₀ (t / T)) ⊆ Set.Icc (T / 8) (7 * T / 8) := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    have h := h0 (subset_tsupport χ₀ ht)
    rw [Set.mem_Icc, le_div_iff₀ hT, div_le_iff₀ hT] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact ⟨hs.comp (contDiff_id.div_const T),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h, h⟩

/-- The weight `ρ(r) = τ⁻¹ ρ₀(r / τ)`. -/
theorem lldec1b_mollifier {ρ₀ : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) ρ₀)
    (h0 : tsupport ρ₀ ⊆ Set.Ioo 0 1) (hnn : ∀ s, 0 ≤ ρ₀ s) (h1 : ∫ s, ρ₀ s = 1) {τ : ℝ}
    (hτ : 0 < τ) :
    let ρ := fun r ↦ τ⁻¹ * ρ₀ (r / τ)
    ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Set.Ioo 0 τ ∧ (∀ s, 0 ≤ ρ s) ∧
      ∫ s, ρ s = 1 := by
  intro ρ
  have hc : IsCompact (tsupport ρ₀) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h0.trans Set.Ioo_subset_Icc_self)
  have h : tsupport ρ ⊆ (fun s ↦ τ * s) '' tsupport ρ₀ := by
    refine closure_minimal (fun r hr ↦ ⟨r / τ, subset_tsupport ρ₀ ?_, mul_div_cancel₀ r hτ.ne'⟩)
      (hc.image (continuous_const_mul τ)).isClosed
    exact right_ne_zero_of_mul hr
  refine ⟨contDiff_const.mul (hs.comp (contDiff_id.div_const τ)),
    (hc.image (continuous_const_mul τ)).of_isClosed_subset (isClosed_tsupport _) h, ?_,
    fun s ↦ mul_nonneg (inv_nonneg.2 hτ.le) (hnn _), ?_⟩
  · refine h.trans ?_
    rintro _ ⟨s, hs', rfl⟩
    exact ⟨mul_pos hτ (h0 hs').1, mul_lt_of_lt_one_right hτ (h0 hs').2⟩
  · simp only [ρ]
    rw [integral_const_mul, Measure.integral_comp_div ρ₀ τ, h1, abs_of_pos hτ, smul_eq_mul,
      mul_one, inv_mul_cancel₀ hτ.ne']

/-- A function supported in `[T/8, 7T/8]` and bounded by `K` has `∫ h² ≤ K² T`. -/
theorem lldec1b_integral_sq_le {h : ℝ → ℝ} {T K : ℝ} (hT : 0 < T)
    (h0 : ∀ t ∉ Set.Icc (T / 8) (7 * T / 8), h t = 0) (hK : ∀ t, |h t| ≤ K) :
    ∫ t, h t ^ 2 ≤ K ^ 2 * T := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (T / 8) (7 * T / 8))
    fun t ht ↦ by rw [h0 t ht, zero_pow two_ne_zero]]
  refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((norm_setIntegral_le_of_norm_le_const (C := K ^ 2) measure_Icc_lt_top
      fun t _ ↦ ?_).trans ?_))
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK t) 2
  · rw [Real.volume_real_Icc_of_le (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end LagrangianIntermittency.Decay
