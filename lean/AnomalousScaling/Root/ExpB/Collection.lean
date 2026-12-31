module

public import AnomalousScaling.Root.Algebra.Expansion
import AnomalousScaling.Root.Moments.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Collecting the coefficients of a root expansion

The countable collection uses finite Minkowski followed by monotone convergence
(AZ §7, lines 346–348).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

private theorem rootCollect_eLpNorm_tsum_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    eLpNorm (fun ω ↦ ∑' i, f i ω) (ENNReal.ofReal q) μ ≤
      ∑' i, eLpNorm (f i) (ENNReal.ofReal q) μ := by
  classical
  have hq0 := zero_lt_one.trans_le hq
  have hpower {g : Ω → ℝ≥0∞} (hg : Measurable g) :
      eLpNorm g (ENNReal.ofReal q) μ = (∫⁻ ω, g ω ^ q ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq0])
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp only [enorm_eq_self]
  let S (s : Finset ι) (ω : Ω) : ℝ≥0∞ := ∑ i ∈ s, f i ω
  have hS (s : Finset ι) : Measurable (S s) := s.measurable_fun_sum fun i _ ↦ hf i
  have hm : Monotone fun s : Finset ι ↦ fun ω ↦ S s ω ^ q :=
    fun s t h ω ↦ ENNReal.rpow_le_rpow (Finset.sum_mono_set_of_nonneg (fun _ ↦ zero_le) h) hq0.le
  have he (ω : Ω) : (∑' i, f i ω) ^ q = ⨆ s, S s ω ^ q := by
    rw [ENNReal.tsum_eq_iSup_sum, ← ENNReal.orderIsoRpow_apply q hq0,
      (ENNReal.orderIsoRpow q hq0).map_iSup]
    simp only [ENNReal.orderIsoRpow_apply, S]
  rw [hpower (Measurable.tsum hf)]
  simp_rw [he]
  rw [lintegral_iSup_directed_of_measurable (μ := μ) (fun s ↦ (hS s).pow_const _) hm.directed_le,
    ← ENNReal.orderIsoRpow_apply (1 / q) (one_div_pos.mpr hq0),
    (ENNReal.orderIsoRpow (1 / q) (one_div_pos.mpr hq0)).map_iSup]
  simp only [ENNReal.orderIsoRpow_apply]
  refine iSup_le fun s ↦ le_trans ?_ (ENNReal.sum_le_tsum s)
  rw [← hpower (hS s)]
  change eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) _ _ ≤ _
  have hsum : S s = ∑ i ∈ s, f i := by
    funext ω
    simp only [S, Finset.sum_apply]
  change eLpNorm (S s) _ _ ≤ _
  rw [hsum]
  exact eLpNorm_sum_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq)

/-- Sum coefficients with the same pure factor. The resulting expansion works
at every order, and its norm is bounded by the norm before collection. -/
theorem exists_collect {Ω Atom ι κ : Type*} {m : MeasurableSpace Ω} [Countable ι] [Countable κ]
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside countExp error Y) (label : ι → κ) (index : κ → PureIndex Atom)
    (hindex : ∀ i, E.index i = index (label i)) :
    ∃ F : Expansion κ μ outside countExp error Y, F.index = index ∧
      ∀ CX prof (q : ℝ), 1 ≤ q →
        F.norm CX prof (ENNReal.ofReal q) ≤ E.norm CX prof (ENNReal.ofReal q) := by
  let coeff (k : κ) (ω : Ω) := ∑' i : label ⁻¹' {k}, E.coeff i ω
  have hcoeff (k : κ) : Measurable[outside] (coeff k) := Measurable.tsum fun i ↦ E.measurable_coeff i
  have hmatch (k : κ) (i : label ⁻¹' {k}) : E.index i = index k :=
    (hindex i).trans (congrArg index (Set.mem_singleton_iff.mp i.property))
  refine ⟨⟨coeff, hcoeff, index, ?_⟩, rfl, ?_⟩
  · filter_upwards [E.dominates] with ω hω
    refine hω.trans_eq ?_
    rw [← ENNReal.tsum_fiberwise _ label]
    congr 1
    funext k
    simp only [coeff, ← ENNReal.tsum_mul_right, hmatch]
  · intro CX prof q hq
    unfold norm
    rw [← ENNReal.tsum_fiberwise _ label]
    refine ENNReal.tsum_le_tsum fun k ↦ ?_
    simp only [hmatch, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (@rootCollect_eLpNorm_tsum_le Ω (label ⁻¹' {k}) m _ μ q hq _
      (fun i : label ⁻¹' {k} ↦ (E.measurable_coeff i).mono hout le_rfl)) _

end AnomalousScaling.Root.Algebra.Expansion
