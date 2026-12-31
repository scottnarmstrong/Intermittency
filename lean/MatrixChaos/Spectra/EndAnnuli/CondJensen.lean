module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Inverse moments of a conditional mean

If `Z'` is the conditional mean of `Z ≥ 0` given `m`, then the inverse moments of `Z'` are at most
those of `Z` on every event of `m`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

private theorem lintegral_mul_eq_of_conditional_mean (hm : m ≤ mΩ) {Z Z' : Ω → ℝ≥0∞}
    (hZ : AEMeasurable Z P) (hZ' : Measurable[m] Z')
    (hmean : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Z ω ∂P = ∫⁻ ω in A, Z' ω ∂P)
    {g : Ω → ℝ≥0∞} (hg : Measurable[m] g) : ∫⁻ ω, Z ω * g ω ∂P = ∫⁻ ω, Z' ω * g ω ∂P := by
  have h : (P.withDensity Z).trim hm = (P.withDensity Z').trim hm := by
    refine @Measure.ext _ m _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      withDensity_apply _ (hm _ hA), hmean A hA]
  have hg' := (hg.mono hm le_rfl).aemeasurable (μ := P)
  refine (lintegral_withDensity_eq_lintegral_mul₀ hZ hg').symm.trans (Eq.trans ?_
    (lintegral_withDensity_eq_lintegral_mul₀ (hZ'.mono hm le_rfl).aemeasurable hg'))
  rw [← lintegral_trim hm hg, ← lintegral_trim hm hg, h]

/-- Conditional Jensen for the inverse powers. -/
theorem setLIntegral_rpow_neg_le_of_conditional_mean [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {Z Z' : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) (hZ' : Measurable[m] Z')
    (hZt : ∫⁻ ω, Z ω ∂P ≠ ∞)
    (hmean : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Z ω ∂P = ∫⁻ ω in A, Z' ω ∂P)
    {p : ℝ} (hp : 0 < p) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, Z' ω ^ (-p) ∂P ≤ ∫⁻ ω in A, Z ω ^ (-p) ∂P := by
  have hZm := hZ'.mono hm le_rfl
  have hp1 : 0 < p + 1 := by linarith
  let B (n : ℕ) : Set Ω := {ω | ((n : ℝ≥0∞) + 1)⁻¹ ≤ Z' ω}
  have hB (n : ℕ) : MeasurableSet[m] (B n) := hZ' measurableSet_Ici
  have hBmono : Monotone B := fun a b hab ω (hω : _ ≤ _) =>
    (ENNReal.inv_le_inv.2 (by gcongr)).trans hω
  -- on the events where `Z'` is bounded below
  have key (n : ℕ) : ∫⁻ ω in A ∩ B n, Z' ω ^ (-p) ∂P ≤ ∫⁻ ω in A ∩ B n, Z ω ^ (-p) ∂P := by
    have hS := hA.inter (hB n)
    let μ := P.restrict (A ∩ B n)
    let I := ∫⁻ ω, Z' ω ^ (-p) ∂μ
    let J := ∫⁻ ω, Z ω ^ (-p) ∂μ
    change I ≤ J
    by_cases hJ : J = ∞
    · rw [hJ]
      exact le_top
    have hpos : ∀ᵐ ω ∂μ, Z' ω ≠ 0 ∧ ((n : ℝ≥0∞) + 1)⁻¹ ≤ Z' ω :=
      (ae_restrict_mem (hm _ hS)).mono fun ω hω =>
        ⟨((ENNReal.inv_pos.2 (by finiteness)).trans_le hω.2).ne', hω.2⟩
    have hI : I ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ((n : ℝ≥0∞) + 1) ^ p * μ univ) (by finiteness) ?_
      rw [← lintegral_const]
      refine lintegral_mono_ae (hpos.mono fun ω hω => ?_)
      rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
      exact ENNReal.rpow_le_rpow (ENNReal.inv_le_iff_inv_le.1 hω.2) hp.le
    have hZ0 : ∀ᵐ ω ∂μ, Z ω ≠ 0 ∧ Z ω ≠ ∞ := by
      filter_upwards [ae_lt_top' (hZ.restrict.pow_const (-p)) hJ,
        ae_restrict_of_ae (ae_lt_top' hZ hZt)] with ω h1 h2
      refine ⟨fun h => ?_, h2.ne⟩
      rw [h, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 hp)] at h1
      exact h1.ne rfl
    have hZ't : ∀ᵐ ω ∂μ, Z' ω ≠ ∞ := by
      refine ae_restrict_of_ae ((ae_lt_top hZm ?_).mono fun ω h => h.ne)
      have h := hmean univ .univ
      simp only [Measure.restrict_univ] at h
      rwa [← h]
    have hconj : ((p + 1) / p).HolderConjugate (p + 1) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [lt_div_iff₀ hp]; linarith, ?_⟩
      field_simp
    have h1 : ∫⁻ ω, Z ω * Z' ω ^ (-(p + 1)) ∂μ = I := by
      have h := lintegral_mul_eq_of_conditional_mean hm (P := μ) hZ.restrict hZ'
        (fun D hD => by
          rw [Measure.restrict_restrict (hm _ hD)]
          exact hmean _ (hD.inter hS)) (hZ'.pow_const (-(p + 1)))
      rw [h]
      refine lintegral_congr_ae ?_
      filter_upwards [hpos, hZ't] with ω h h'
      nth_rewrite 1 [← ENNReal.rpow_one (Z' ω)]
      rw [← ENNReal.rpow_add _ _ h.1 h']
      congr 1
      ring
    have h2 : I ≤ I ^ (p / (p + 1)) * J ^ (1 / (p + 1)) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
        ((hZ.restrict.mul (hZm.pow_const (-(p + 1))).aemeasurable).pow_const (p / (p + 1)))
        (hZ.restrict.pow_const (-(p / (p + 1))))
      have e1 (x : ℝ≥0∞) : (x ^ (p / (p + 1))) ^ ((p + 1) / p) = x := by
        rw [← ENNReal.rpow_mul, show p / (p + 1) * ((p + 1) / p) = 1 by field_simp,
          ENNReal.rpow_one]
      have e2 (x : ℝ≥0∞) : (x ^ (-(p / (p + 1)))) ^ (p + 1) = x ^ (-p) := by
        rw [← ENNReal.rpow_mul, show -(p / (p + 1)) * (p + 1) = -p by field_simp]
      simp only [Pi.mul_apply, e1, e2, one_div_div, h1] at h
      refine le_trans (lintegral_mono_ae ?_) h
      filter_upwards [hpos, hZ0, hZ't] with ω h3 h4 h5
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_right_comm,
        ← ENNReal.rpow_add _ _ h4.1 h4.2, add_neg_cancel, ENNReal.rpow_zero, one_mul,
        ← ENNReal.rpow_mul, show -(p + 1) * (p / (p + 1)) = -p by field_simp]
    by_cases hI0 : I = 0
    · rw [hI0]
      exact zero_le
    have h3 : I ^ (p / (p + 1)) * I ^ (1 / (p + 1)) ≤ I ^ (p / (p + 1)) * J ^ (1 / (p + 1)) := by
      rwa [← ENNReal.rpow_add _ _ hI0 hI, show p / (p + 1) + 1 / (p + 1) = 1 by field_simp,
        ENNReal.rpow_one]
    exact (ENNReal.rpow_le_rpow_iff (by positivity)).1 ((ENNReal.mul_le_mul_iff_right
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hI).ne' (by finiteness)).1 h3)
  let D : Set Ω := {ω | Z' ω = 0}
  have hD : MeasurableSet[m] D := hZ' (measurableSet_singleton 0)
  have hU : A = (A ∩ D) ∪ ⋃ n, A ∩ B n := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_iUnion, ← and_or_left, exists_and_left]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    by_cases h0 : Z' ω = 0
    · exact Or.inl h0
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
      exact Or.inr ⟨n, (ENNReal.inv_le_inv.2 le_self_add).trans hn.le⟩
  have hdisj : Disjoint (A ∩ D) (⋃ n, A ∩ B n) := by
    refine disjoint_iUnion_right.2 fun n => disjoint_left.2 fun ω h h' => ?_
    have h1 : ((n : ℝ≥0∞) + 1)⁻¹ ≤ 0 := (show Z' ω = 0 from h.2) ▸ h'.2
    exact ((ENNReal.inv_pos.2 (by finiteness)).trans_le h1).ne rfl
  have hUm : MeasurableSet (⋃ n, A ∩ B n) := .iUnion fun n => hm _ (hA.inter (hB n))
  have hmono : Monotone fun n => A ∩ B n := fun a b hab => inter_subset_inter_right _ (hBmono hab)
  rw [hU, lintegral_union hUm hdisj, lintegral_union hUm hdisj]
  refine add_le_add ?_ ?_
  · have hz : ∀ᵐ ω ∂P.restrict (A ∩ D), Z ω = 0 := by
      refine (lintegral_eq_zero_iff' hZ.restrict).1 ?_
      rw [hmean _ (hA.inter hD)]
      exact (setLIntegral_congr_fun (hm _ (hA.inter hD)) fun ω hω => hω.2).trans (by simp)
    refine lintegral_mono_ae (hz.mono fun ω hω => ?_)
    rw [hω, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 hp)]
    exact le_top
  · rw [setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le fun n => (key n).trans
      (lintegral_mono_set (subset_iUnion (fun n => A ∩ B n) n))

end MatrixChaos.Spectra
