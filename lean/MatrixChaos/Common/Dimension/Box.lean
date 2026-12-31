module

public import MatrixChaos.Frozen.Defs.packingDim
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Box-counting and packing dimension -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*} [EMetricSpace X]

/-- At small positive scales, a bound on the box-counting quotient is a power bound on the
covering number. -/
theorem coveringNumber_logRatio_le_iff {G : Set X} {r : ℝ≥0} (hr : 0 < r) (hr' : r < 1)
    (s : ℝ) :
    ENNReal.log (Metric.coveringNumber r G : ℝ≥0∞) / (Real.log (r⁻¹ : ℝ) : EReal) ≤
      (s : EReal) ↔ (Metric.coveringNumber r G : ℝ≥0∞) ≤ (r : ℝ≥0∞) ^ (-s) := by
  have hp : (0 : EReal) < (Real.log (r⁻¹ : ℝ) : EReal) :=
    EReal.coe_pos.2 (Real.log_pos ((one_lt_inv₀ (show (0 : ℝ) < r from hr)).2 hr'))
  rw [EReal.div_le_iff_le_mul hp (EReal.coe_ne_top _), ← ENNReal.log_le_log_iff,
    ENNReal.log_rpow, ENNReal.log_of_nnreal hr.ne', Real.log_inv,
    ← EReal.coe_mul, ← EReal.coe_mul]
  rw [show -(Real.log (r : ℝ)) * s = -s * Real.log r by ring]

/-- An eventual power bound for the covering numbers bounds the upper box dimension. -/
theorem upperBoxDim_le_of_eventually_coveringNumber_le {G : Set X} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) {s : ℝ}
    (h : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (Metric.coveringNumber r G : ℝ≥0∞) ≤ C * (r : ℝ≥0∞) ^ (-s)) :
    upperBoxDim G ≤ (s : EReal) := by
  by_contra! hlt
  obtain ⟨t, hst, ht⟩ := EReal.exists_between_coe_real hlt
  have hst' : s < t := EReal.coe_lt_coe_iff.1 hst
  have hc : Tendsto (fun r : ℝ≥0 => C * (r : ℝ≥0∞) ^ (t - s)) (𝓝[>] 0) (𝓝 0) := by
    refine (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC (sub_pos.2 hst')).comp ?_
    have hcoe : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.coe_zero] using ENNReal.continuous_coe.tendsto (0 : ℝ≥0)
    exact hcoe.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioo (0 : ℝ≥0) 1 :=
    (nhdsGT_basis _).mem_of_mem zero_lt_one
  have hb : upperBoxDim G ≤ (t : EReal) := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [h, hc.eventually (eventually_lt_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)),
      hnear] with r hr hsmall hnear
    apply (coveringNumber_logRatio_le_iff hnear.1 hnear.2 t).2
    refine hr.trans ?_
    have heq : C * (r : ℝ≥0∞) ^ (-s) =
        (C * (r : ℝ≥0∞) ^ (t - s)) * (r : ℝ≥0∞) ^ (-t) := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ (by exact_mod_cast hnear.1.ne') ENNReal.coe_ne_top,
        show t - s + -t = -s by ring]
    rw [heq]
    exact mul_le_of_le_one_left' hsmall.le
  exact ht.not_ge hb

/-- Every nonempty set has nonnegative upper box dimension. -/
theorem upperBoxDim_nonneg {G : Set X} (hG : G.Nonempty) : 0 ≤ upperBoxDim G := by
  have hnear : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioo (0 : ℝ≥0) 1 :=
    (nhdsGT_basis _).mem_of_mem zero_lt_one
  refine le_limsup_of_le (h := ?_)
  intro b hb
  obtain ⟨r, hr, hnear⟩ := (hb.and hnear).exists
  refine le_trans ?_ hr
  have hcount : 1 ≤ (Metric.coveringNumber r G : ℝ≥0∞) := by
    exact_mod_cast Order.one_le_iff_ne_zero.2 ((Metric.coveringNumber_pos_iff.2 hG).ne')
  have hp : (0 : EReal) < (Real.log (r⁻¹ : ℝ) : EReal) :=
    EReal.coe_pos.2 (Real.log_pos ((one_lt_inv₀ (show (0 : ℝ) < r from hnear.1)).2 hnear.2))
  exact EReal.div_nonneg (ENNReal.zero_le_log_iff.2 hcount) hp.le

/-- Every nonempty set has nonnegative packing dimension. -/
theorem packingDim_nonneg {G : Set X} (hG : G.Nonempty) : 0 ≤ packingDim G := by
  unfold packingDim
  refine le_iInf fun t => le_iInf fun ht => ?_
  obtain ⟨x, hx⟩ := hG
  obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
  exact (upperBoxDim_nonneg ⟨x, hn⟩).trans (le_iSup (fun n => upperBoxDim (t n)) n)

/-- Packing dimension is monotone. -/
theorem packingDim_mono {G H : Set X} (h : G ⊆ H) : packingDim G ≤ packingDim H := by
  unfold packingDim
  refine le_iInf fun t => le_iInf fun ht => ?_
  exact iInf_le_of_le t (iInf_le_of_le (h.trans ht) le_rfl)

/-- Packing dimension is bounded by the upper box dimension. -/
theorem packingDim_le_upperBoxDim (G : Set X) : packingDim G ≤ upperBoxDim G := by
  unfold packingDim
  refine iInf_le_of_le (fun _ => G) (iInf_le_of_le ?_ (iSup_le fun _ => le_rfl))
  exact subset_iUnion (fun _ : ℕ => G) 0

/-- Any countable cover bounds the packing dimension by the supremum of its upper box dimensions. -/
private theorem packingDim_le_iSup_upperBoxDim {G : Set X} {ι : Type*} [Countable ι]
    [Nonempty ι] (t : ι → Set X) (ht : G ⊆ ⋃ i, t i) :
    packingDim G ≤ ⨆ i, upperBoxDim (t i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  unfold packingDim
  refine iInf_le_of_le (t ∘ f) (iInf_le_of_le ?_ (iSup_le fun n => le_iSup (fun i => upperBoxDim (t i)) (f n)))
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (ht hx)
  obtain ⟨n, rfl⟩ := hf i
  exact mem_iUnion.2 ⟨n, hi⟩

/-- Packing dimension is countably stable. -/
theorem packingDim_iUnion {ι : Type*} [Countable ι] (G : ι → Set X) :
    packingDim (⋃ i, G i) = ⨆ i, packingDim (G i) := by
  refine le_antisymm ?_ (iSup_le fun i => packingDim_mono (subset_iUnion G i))
  cases isEmpty_or_nonempty ι
  · have hEmpty : upperBoxDim (∅ : Set X) = ⊥ := by
      apply le_antisymm ?_ bot_le
      refine limsup_le_of_le (h := ?_)
      have hnear : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioo (0 : ℝ≥0) 1 :=
        (nhdsGT_basis _).mem_of_mem zero_lt_one
      filter_upwards [hnear] with r hr
      have hp : (0 : EReal) < (Real.log (r⁻¹ : ℝ) : EReal) :=
        EReal.coe_pos.2 (Real.log_pos ((one_lt_inv₀ (show (0 : ℝ) < r from hr.1)).2 hr.2))
      simp only [Metric.coveringNumber_empty, ENat.toENNReal_zero, ENNReal.log_zero,
        EReal.bot_div_of_pos_ne_top hp (EReal.coe_ne_top _), le_rfl]
    simpa only [iUnion_of_empty, iSup_of_empty, hEmpty] using
      (packingDim_le_upperBoxDim (∅ : Set X))
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := exists_between h
    have hc (i : ι) : packingDim (G i) < b := (le_iSup (fun i => packingDim (G i)) i).trans_lt hb
    simp only [packingDim, iInf_lt_iff] at hc
    choose t ht htb using hc
    apply hb'.not_ge
    refine (packingDim_le_iSup_upperBoxDim (fun j : ι × ℕ => t j.1 j.2) ?_).trans
      (iSup_le fun j => (le_iSup (fun n => upperBoxDim (t j.1 n)) j.2).trans (htb j.1).le)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht i hi)
    exact mem_iUnion.2 ⟨(i, n), hn⟩

end MatrixChaos
