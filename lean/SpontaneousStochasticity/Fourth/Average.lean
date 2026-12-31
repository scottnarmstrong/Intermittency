module

public import SpontaneousStochasticity.Fourth.Expansion
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Fourth moments of iid averages and their restrictions to bad events -/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SpontaneousStochasticity.Fourth

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem lpNorm_four_eq {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 4 μ = (∫ ω, f ω ^ 4 ∂μ) ^ (1 / 4 : ℝ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  norm_num [Real.norm_eq_abs, Real.rpow_natCast, one_div,
    (by decide : Even (4 : ℕ)).pow_abs]

omit [IsProbabilityMeasure μ] in
private theorem memLp_indicator_of_nullMeasurable {Y : Ω → ℝ} {p : ℝ≥0∞}
    (hY : MemLp Y p μ) {G : Set Ω} (hG : NullMeasurableSet G μ) :
    MemLp (G.indicator Y) p μ :=
  hY.of_le (hY.aestronglyMeasurable.indicator₀ hG)
    (Filter.Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self Y ω)

private theorem abs_integral_indicator_le {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    {G : Set Ω} (hG : NullMeasurableSet G μ) :
    |∫ ω, G.indicator Y ω ∂μ| ≤ (μ.real G) ^ (3 / 4 : ℝ) * lpNorm Y 4 μ := by
  let I : Ω → ℝ := G.indicator fun _ ↦ 1
  have hI : MemLp I (ENNReal.ofReal (4 / 3)) μ :=
    memLp_indicator_of_nullMeasurable (memLp_const 1) hG
  have hc : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hY' : MemLp Y (ENNReal.ofReal 4) μ := by simpa using hY
  have h := integral_mul_norm_le_Lp_mul_Lq hc hI hY'
  have hIeq (ω : Ω) : ‖I ω‖ ^ (4 / 3 : ℝ) = I ω := by
    by_cases hω : ω ∈ G <;> simp [I, hω, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have hprod (ω : Ω) : ‖G.indicator Y ω‖ = ‖I ω‖ * ‖Y ω‖ := by
    by_cases hω : ω ∈ G <;> simp [I, hω]
  have hInt : (∫ ω, I ω ∂μ) = μ.real G := by
    change (∫ ω, G.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) = _
    rw [integral_indicator₀ hG, setIntegral_const, smul_eq_mul, mul_one]
  calc
    _ ≤ ∫ ω, ‖G.indicator Y ω‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ ω, ‖I ω‖ * ‖Y ω‖ ∂μ := integral_congr_ae (Filter.Eventually.of_forall hprod)
    _ ≤ _ := by
      have hYeq (ω : Ω) : ‖Y ω‖ ^ (4 : ℝ) = Y ω ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
          (by decide : Even (4 : ℕ)).pow_abs]
      rw [lpNorm_four_eq hY.aestronglyMeasurable]
      simpa only [hIeq, hInt, hYeq, show 1 / (4 / 3 : ℝ) = 3 / 4 by norm_num] using h

private theorem abs_integral_le_lpNorm_four {Y : Ω → ℝ} (hY : MemLp Y 4 μ) :
    |∫ ω, Y ω ∂μ| ≤ lpNorm Y 4 μ := by
  simpa using abs_integral_indicator_le hY MeasurableSet.univ.nullMeasurableSet

/-- Centering multiplies the fourth norm by at most two (Appendix A, line 93). -/
theorem iid_fourth_center_le (Y : ι → Ω → ℝ) (i₀ : ι)
    (hid : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ) (h4 : MemLp (Y i₀) 4 μ) (i : ι) :
    lpNorm (fun ω ↦ Y i ω - ∫ x, Y i₀ x ∂μ) 4 μ ≤ 2 * lpNorm (Y i₀) 4 μ := by
  have he : lpNorm (Y i) 4 μ = lpNorm (Y i₀) 4 μ :=
    congrArg ENNReal.toReal ((hid i).eLpNorm_eq (p := 4))
  calc
    _ ≤ lpNorm (Y i) 4 μ + lpNorm (fun _ : Ω ↦ ∫ x, Y i₀ x ∂μ) 4 μ :=
      lpNorm_sub_le ((hid i).memLp_iff.mpr h4) (by norm_num)
    _ ≤ _ := by
      rw [he, lpNorm_const' (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp),
        probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs, two_mul]
      exact add_le_add_right (abs_integral_le_lpNorm_four h4) _

private theorem fourth_root_three_le : (3 : ℝ) ^ (1 / 4 : ℝ) * 2 ≤ 3 := by
  have h : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
    calc
      _ ≤ ((3 / 2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3 / 2) 4 (1 / 4)]
        norm_num
  linarith only [h]

private theorem lpNorm_four_sum_le {Z : ι → Ω → ℝ} (i₀ : ι)
    (hind : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z i₀) μ μ)
    (h4 : MemLp (Z i₀) 4 μ) (hzero : ∫ ω, Z i₀ ω ∂μ = 0) (s : Finset ι) :
    lpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) 4 μ ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (s.card : ℝ) ^ (1 / 2 : ℝ) * lpNorm (Z i₀) 4 μ := by
  have hs := memLp_finsetSum s fun i _ ↦ (hid i).memLp_iff.mpr h4
  rw [lpNorm_four_eq hs.aestronglyMeasurable, lpNorm_four_eq h4.aestronglyMeasurable]
  have hm : 0 ≤ ∫ ω, Z i₀ ω ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  calc
    _ ≤ (3 * (s.card : ℝ) ^ 2 * (∫ ω, Z i₀ ω ^ 4 ∂μ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
        (iid_centered_fourth_sum_le Z i₀ hind hid h4 hzero s) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hm, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast_mul (by positivity : 0 ≤ (s.card : ℝ)) 2 (1 / 4)]
      norm_num

/-- Equation (A.7), with one common mean and the exact cell count. -/
theorem iid_fourth_average_le [Fintype ι] (Y : ι → Ω → ℝ) (i₀ : ι)
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h4 : MemLp (Y i₀) 4 μ) :
    lpNorm (fun ω ↦ (∑ i, Y i ω) / (Fintype.card ι : ℝ) - ∫ x, Y i₀ x ∂μ) 4 μ ≤
      3 * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ) * lpNorm (Y i₀) 4 μ := by
  let m := ∫ x, Y i₀ x ∂μ
  let Z (i : ι) (ω : Ω) := Y i ω - m
  have hmeas : Measurable (fun x : ℝ ↦ x - m) := measurable_id.sub_const _
  have hindZ : iIndepFun Z μ := hind.comp (fun _ x ↦ x - m) fun _ ↦ hmeas
  have hidZ i : IdentDistrib (Z i) (Z i₀) μ μ := (hid i).comp hmeas
  have hZ4 : MemLp (Z i₀) 4 μ := h4.sub (memLp_const m)
  have hZ0 : ∫ ω, Z i₀ ω ∂μ = 0 := by
    change (∫ ω, Y i₀ ω - m ∂μ) = 0
    rw [integral_sub (h4.integrable (by norm_num)) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hnR : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have havg : (fun ω ↦ (∑ i, Y i ω) / (Fintype.card ι : ℝ) - m) =
      fun ω ↦ (∑ i, Z i ω) / (Fintype.card ι : ℝ) := by
    funext ω
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hscale : (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) / (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hnR, Real.rpow_one]
  rw [show (∫ x, Y i₀ x ∂μ) = m from rfl, havg, lpNorm_fun_div_natCast hn.ne']
  calc
    _ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) *
        lpNorm (Z i₀) 4 μ) / (Fintype.card ι : ℝ) := by
      apply div_le_div_of_nonneg_right _ hnR.le
      simpa only [Finset.card_univ] using lpNorm_four_sum_le i₀ hindZ hidZ hZ4 hZ0 Finset.univ
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ) *
        lpNorm (Z i₀) 4 μ := by rw [← hscale]; ring
    _ ≤ _ := by
      have ht := iid_fourth_center_le Y i₀ hid h4 i₀
      change lpNorm (Z i₀) 4 μ ≤ _ at ht
      calc
        _ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ) *
            (2 * lpNorm (Y i₀) 4 μ) := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * 2) * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ) *
            lpNorm (Y i₀) 4 μ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right fourth_root_three_le (by positivity)) lpNorm_nonneg

omit [IsProbabilityMeasure μ] in
private theorem indicator_fourth_norm_le {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    {G : Set Ω} (hG : NullMeasurableSet G μ) :
    lpNorm (G.indicator Y) 4 μ ≤ lpNorm Y 4 μ :=
  ENNReal.toReal_mono hY.eLpNorm_ne_top
    (eLpNorm_mono_ae (hY.aestronglyMeasurable.indicator₀ hG)
      (Filter.Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self Y ω))

omit [IsProbabilityMeasure μ] in
private theorem nullMeasurableSet_of_pair_aemeasurable {Y : Ω → ℝ} {G : Set Ω}
    (h : AEMeasurable (fun ω ↦ (Y ω, G.indicator (fun _ ↦ (1 : ℝ)) ω)) μ) :
    NullMeasurableSet G μ :=
  (aemeasurable_indicator_const_iff (1 : ℝ)).mp (measurable_snd.comp_aemeasurable h)

omit [IsProbabilityMeasure μ] in
/-- The bad-event variables are iid measurable images of the original pairs. -/
theorem iid_fourth_restricted (Y : ι → Ω → ℝ) (G : ι → Set Ω) (i₀ : ι)
    (hind : iIndepFun (fun i ω ↦ (Y i ω, (G i).indicator (fun _ ↦ (1 : ℝ)) ω)) μ)
    (hid : ∀ i, IdentDistrib
      (fun ω ↦ (Y i ω, (G i).indicator (fun _ ↦ (1 : ℝ)) ω))
      (fun ω ↦ (Y i₀ ω, (G i₀).indicator (fun _ ↦ (1 : ℝ)) ω)) μ μ)
    (h4 : MemLp (Y i₀) 4 μ) :
    iIndepFun (fun i ↦ (G i)ᶜ.indicator (Y i)) μ ∧
      (∀ i, IdentDistrib ((G i)ᶜ.indicator (Y i)) ((G i₀)ᶜ.indicator (Y i₀)) μ μ) ∧
      MemLp ((G i₀)ᶜ.indicator (Y i₀)) 4 μ ∧
      (∫ ω, ((G i₀)ᶜ.indicator (Y i₀) ω) ^ 4 ∂μ) ≤ ∫ ω, Y i₀ ω ^ 4 ∂μ := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) * p.1
  have hψ : Measurable ψ := (measurable_const.sub measurable_snd).mul measurable_fst
  have he (i : ι) : (fun ω ↦ ψ (Y i ω, (G i).indicator (fun _ ↦ (1 : ℝ)) ω)) =
      (G i)ᶜ.indicator (Y i) := by
    funext ω
    by_cases hω : ω ∈ G i <;> simp [ψ, hω]
  have hG := (nullMeasurableSet_of_pair_aemeasurable (hid i₀).aemeasurable_fst).compl
  have hBad4 := memLp_indicator_of_nullMeasurable h4 hG
  refine ⟨?_, ?_, hBad4, ?_⟩
  · have hh := hind.comp (fun _ ↦ ψ) (fun _ ↦ hψ)
    simpa only [Function.comp_def, he] using hh
  · intro i
    simpa only [Function.comp_def, he] using (hid i).comp hψ
  · have hn := indicator_fourth_norm_le h4 hG
    rw [lpNorm_four_eq hBad4.aestronglyMeasurable, lpNorm_four_eq h4.aestronglyMeasurable] at hn
    exact (Real.rpow_le_rpow_iff (integral_nonneg fun _ ↦ by positivity)
      (integral_nonneg fun _ ↦ by positivity) (by norm_num : 0 < (1 / 4 : ℝ))).mp hn

/-- Equation (A.8) for a finite iid family of event-variable pairs. -/
theorem iid_fourth_bad_average_le [Fintype ι] (Y : ι → Ω → ℝ) (G : ι → Set Ω) (i₀ : ι)
    (hind : iIndepFun (fun i ω ↦ (Y i ω, (G i).indicator (fun _ ↦ (1 : ℝ)) ω)) μ)
    (hid : ∀ i, IdentDistrib
      (fun ω ↦ (Y i ω, (G i).indicator (fun _ ↦ (1 : ℝ)) ω))
      (fun ω ↦ (Y i₀ ω, (G i₀).indicator (fun _ ↦ (1 : ℝ)) ω)) μ μ)
    (h4 : MemLp (Y i₀) 4 μ) :
    lpNorm (fun ω ↦ (∑ i, (G i)ᶜ.indicator (Y i) ω) / (Fintype.card ι : ℝ)) 4 μ ≤
      ((μ.real (G i₀)ᶜ) ^ (3 / 4 : ℝ) + 3 * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ)) *
        lpNorm (Y i₀) 4 μ := by
  obtain ⟨hi, hd, hb, _⟩ := iid_fourth_restricted Y G i₀ hind hid h4
  have hG := (nullMeasurableSet_of_pair_aemeasurable (hid i₀).aemeasurable_fst).compl
  let B (i : ι) := (G i)ᶜ.indicator (Y i)
  let A (ω : Ω) := (∑ i, B i ω) / (Fintype.card ι : ℝ)
  let m := ∫ ω, B i₀ ω ∂μ
  let M : Ω → ℝ := fun _ ↦ m
  have hM : MemLp M 4 μ := memLp_const m
  have hsplit : A = (A - M) + M := by rw [sub_add_cancel]
  have hA := iid_fourth_average_le B i₀ hi hd hb
  have hB := indicator_fourth_norm_le h4 hG
  have hmean := abs_integral_indicator_le h4 hG
  change lpNorm A 4 μ ≤ _
  calc
    _ ≤ lpNorm (A - M) 4 μ + lpNorm M 4 μ := by
      have h := lpNorm_add_le' (f := A - M) hM (by norm_num)
      rwa [← hsplit] at h
    _ ≤ (3 * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ)) * lpNorm (Y i₀) 4 μ +
        (μ.real (G i₀)ᶜ) ^ (3 / 4 : ℝ) * lpNorm (Y i₀) 4 μ := by
      apply add_le_add
      · exact hA.trans (mul_le_mul_of_nonneg_left hB (by positivity))
      · change lpNorm (fun _ : Ω ↦ m) 4 μ ≤ _
        rw [lpNorm_const' (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp),
          probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs]
        exact hmean
    _ = _ := by ring

end SpontaneousStochasticity.Fourth
