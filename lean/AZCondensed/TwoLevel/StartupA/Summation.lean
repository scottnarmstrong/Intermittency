module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # The (L^q) bound for a nonnegative series majorant -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Startup

/-- Minkowski's inequality for an extended nonnegative sum dominating the norm
of a real random variable. -/
theorem startup_eLpNorm_le_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f A : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hA₀ : ∀ ω, 0 ≤ A ω)
    {B : ℕ → Ω → ℝ} (hB₀ : ∀ k ω, 0 ≤ B k ω)
    (h : ∀ᵐ ω ∂μ, ENNReal.ofReal |f ω| ≤ ENNReal.ofReal (A ω) +
      ∑' k, ENNReal.ofReal (B k ω)) :
    eLpNorm f q μ ≤ eLpNorm A q μ + ∑' k, eLpNorm (B k) q μ := by
  let L := ∑' k, eLpNorm (B k) q μ
  by_cases hL : L = ⊤
  · rw [show (∑' k, eLpNorm (B k) q μ) = ⊤ from hL, add_top]
    exact le_top
  let : Fact (1 ≤ q) := ⟨hq⟩
  have hB (k : ℕ) : MemLp (B k) q μ :=
    memLp_iff.mpr ((ENNReal.le_tsum (f := fun k ↦ eLpNorm (B k) q μ) k).trans_lt (lt_top_iff_ne_top.mpr hL))
  let G (k : ℕ) := (hB k).toLp (B k)
  have hG (k : ℕ) : ‖G k‖ₑ = eLpNorm (B k) q μ := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp (hB k))
  have hsum : ∑' k, ‖G k‖ₑ ≠ ⊤ := by simpa only [hG] using hL
  let S := ∑' k, G k
  have hS : S =ᵐ[μ] fun ω ↦ ∑' k, B k ω := by
    refine (Lp.coeFn_tsum hsum).trans ?_
    have he := ae_all_iff.2 fun k ↦ (hB k).coeFn_toLp
    filter_upwards [he] with ω hω
    change (∑' k, G k ω) = ∑' k, B k ω
    exact tsum_congr hω
  have hs := summable_norm_of_tsum_eLpNorm_ne_top hq hL
  have hf' : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ (A + (S : Ω → ℝ)) ω := by
    filter_upwards [h, hS, hs] with ω hω hSω hsω
    have hs' : Summable (fun k ↦ B k ω) := by
      simpa only [Real.norm_of_nonneg (hB₀ _ _)] using hsω
    have hpos : 0 ≤ ∑' k, B k ω := tsum_nonneg fun k ↦ hB₀ k ω
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hB₀ k ω) hs',
      ← ENNReal.ofReal_add (hA₀ ω) hpos] at hω
    rw [Real.norm_eq_abs, Pi.add_apply, hSω]
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hA₀ ω) hpos)).1 hω
  refine (eLpNorm_mono_ae_real hf hf').trans ((eLpNorm_add_le hq).trans ?_)
  apply add_le_add_right
  rw [← Lp.enorm_def]
  exact enorm_tsum_le_tsum_enorm.trans_eq (tsum_congr hG)

/-- The (L^q) norm of a nonnegative real random variable is its integral moment root. -/
theorem startup_eLpNorm_eq_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 < q) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hX₀ : ∀ ω, 0 ≤ X ω) :
    eLpNorm X (ENNReal.ofReal q) μ =
      (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ q ∂μ) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top hX, ENNReal.toReal_ofReal hq.le]
  simp only [Real.enorm_of_nonneg (hX₀ _)]

end AZCondensed.Startup
