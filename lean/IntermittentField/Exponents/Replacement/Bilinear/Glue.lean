module

public import AnomalousScaling.Prelim.Defs.Error
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Averages over overlapping sets

The glue step of Lemma 8.3 (08:127–128): for `T, T'` overlapping in two thirds of their volume,
`|(g)_T - (g)_{T'}| ≤ (3/2) (‖g - (g)_T‖_{L̲²(T)} + ‖g - (g)_{T'}‖_{L̲²(T')})`, and the variance split
`‖g - c‖_{L̲²(T)} ≤ ‖g - (g)_T‖_{L̲²(T)} + |(g)_T - c|`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Cauchy–Schwarz: `∫_T |h| ≤ |T| ‖h‖_{L̲²(T)}`. -/
theorem exrepl_bil_abs_int_le {T : Set (Vec d)} (hfin : volume T ≠ ∞) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict T)) :
    ∫ y in T, |h y| ≤ (volume T).toReal * normalizedL2On T h := by
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 hfin
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict T) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun y ↦ |h y|) (g := fun _ ↦ (1 : ℝ))
    (ae_of_all _ fun y ↦ abs_nonneg _) (ae_of_all _ fun y ↦ zero_le_one)
    (by simpa using hh.norm) (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : Vec d ↦ (1 : ℝ)) 2 (volume.restrict T)))
  simp only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const, smul_eq_mul, one_pow] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Measure.real, Measure.restrict_apply_univ] at hH
  refine hH.trans_eq ?_
  unfold normalizedL2On volumeAverage
  have hv0 : 0 ≤ (volume T).toReal := ENNReal.toReal_nonneg
  generalize (volume T).toReal = v at hv0 hH ⊢
  rcases eq_or_lt_of_le hv0 with h0 | h0
  · rw [← h0]; simp
  · have hs := Real.sqrt_pos.2 h0
    rw [Real.sqrt_mul (inv_nonneg.2 hv0), Real.sqrt_inv]
    have : v * (√v)⁻¹ = √v := by
      field_simp
      exact (Real.sq_sqrt hv0).symm
    rw [mul_comm, ← mul_assoc, this]

/-- The averages of `g` over two sets that overlap in two thirds of their volumes differ by at most
`3/2` times the sum of the normalised oscillations. -/
theorem exrepl_bil_glue {T T' : Set (Vec d)} (hf : volume T ≠ ∞) (hf' : volume T' ≠ ∞)
    (hp : 0 < volume T) (hp' : 0 < volume T')
    (h1 : ENNReal.ofReal (2 / 3) * volume T ≤ volume (T ∩ T'))
    (h2 : ENNReal.ofReal (2 / 3) * volume T' ≤ volume (T ∩ T'))
    {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict T)) (hg' : MemLp g 2 (volume.restrict T')) :
    |volumeAverage T g - volumeAverage T' g| ≤ 3 / 2 *
      (normalizedL2On T (fun y ↦ g y - volumeAverage T g) +
        normalizedL2On T' (fun y ↦ g y - volumeAverage T' g)) := by
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 hf
  have : IsFiniteMeasure (volume.restrict T') := isFiniteMeasure_restrict.2 hf'
  set S := T ∩ T' with hSdef
  set m := volumeAverage T g with hm
  set m' := volumeAverage T' g with hm'
  have hvT : 0 < (volume T).toReal := ENNReal.toReal_pos hp.ne' hf
  have hvT' : 0 < (volume T').toReal := ENNReal.toReal_pos hp'.ne' hf'
  have hSf : volume S ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono Set.inter_subset_left)
  have hS1 : 2 / 3 * (volume T).toReal ≤ (volume S).toReal := by
    have := ENNReal.toReal_mono hSf h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
  have hS2 : 2 / 3 * (volume T').toReal ≤ (volume S).toReal := by
    have := ENNReal.toReal_mono hSf h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
  have hvS : 0 < (volume S).toReal := by linarith
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf
  have hgS : IntegrableOn g S :=
    IntegrableOn.mono_set (show IntegrableOn g T volume from hg.integrable (by norm_num)) Set.inter_subset_left
  have hgS' : IntegrableOn g S :=
    IntegrableOn.mono_set (show IntegrableOn g T' volume from hg'.integrable (by norm_num)) Set.inter_subset_right
  have hid : (volume S).toReal * (m - m') = (∫ y in S, (m - g y)) + ∫ y in S, (g y - m') := by
    rw [integral_sub (integrable_const _) hgS, integral_sub hgS' (integrable_const _)]
    simp [Measure.real]
    ring
  have hbound : ∀ {U : Set (Vec d)}, volume U ≠ ∞ → MemLp g 2 (volume.restrict U) → ∀ c : ℝ,
      S ⊆ U → ∫ y in S, |g y - c| ≤ (volume U).toReal * normalizedL2On U (fun y ↦ g y - c) := by
    intro U hU hgU c hsub
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU
    have hmem : MemLp (fun y ↦ g y - c) 2 (volume.restrict U) := hgU.sub (memLp_const c)
    refine le_trans (setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun y hy ↦ hsub hy)) (exrepl_bil_abs_int_le hU hmem)
    exact (hmem.integrable (by norm_num)).abs
  have hc1 := hbound hf hg m Set.inter_subset_left
  have hc2 := hbound hf' hg' m' Set.inter_subset_right
  have hn1 : 0 ≤ normalizedL2On T (fun y ↦ g y - m) := Real.sqrt_nonneg _
  have hn2 : 0 ≤ normalizedL2On T' (fun y ↦ g y - m') := Real.sqrt_nonneg _
  have habs : (volume S).toReal * |m - m'| ≤ (∫ y in S, |g y - m|) + ∫ y in S, |g y - m'| := by
    have e : (volume S).toReal * |m - m'| = |(volume S).toReal * (m - m')| := by
      rw [abs_mul, abs_of_pos hvS]
    rw [e, hid]
    have e1 : |∫ y in S, (m - g y)| ≤ ∫ y in S, |g y - m| :=
      abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ abs_sub_comm _ _))
    have e4 : |∫ y in S, (g y - m')| ≤ ∫ y in S, |g y - m'| := abs_integral_le_integral_abs
    exact (abs_add_le _ _).trans (add_le_add e1 e4)
  have e2 : (volume T).toReal ≤ 3 / 2 * (volume S).toReal := by linarith
  have e3 : (volume T').toReal ≤ 3 / 2 * (volume S).toReal := by linarith
  have : (volume S).toReal * |m - m'| ≤ (volume S).toReal * (3 / 2 * (normalizedL2On T (fun y ↦ g y - m) +
      normalizedL2On T' (fun y ↦ g y - m'))) := by
    nlinarith [mul_le_mul_of_nonneg_right e2 hn1, mul_le_mul_of_nonneg_right e3 hn2]
  exact le_of_mul_le_mul_left this hvS

/-- `‖g - c‖_{L̲²(T)} ≤ ‖g - (g)_T‖_{L̲²(T)} + |(g)_T - c|`. -/
theorem exrepl_bil_var {T : Set (Vec d)} (hf : volume T ≠ ∞) (hp : 0 < volume T)
    {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict T)) (c : ℝ) :
    √(volumeAverage T fun y ↦ (g y - c) ^ 2) ≤
      normalizedL2On T (fun y ↦ g y - volumeAverage T g) + |volumeAverage T g - c| := by
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 hf
  have hv : 0 < (volume T).toReal := ENNReal.toReal_pos hp.ne' hf
  set m := volumeAverage T g with hm
  set v := (volume T).toReal with hvdef
  have hgi : Integrable g (volume.restrict T) := hg.integrable (by norm_num)
  have hgm : ∫ y in T, g y = v * m := by
    rw [hm, volumeAverage, ← hvdef]; field_simp
  have hs1 : Integrable (fun y ↦ (g y - m) ^ 2) (volume.restrict T) :=
    (hg.sub (memLp_const m)).integrable_sq
  have hgm' : Integrable (fun y ↦ g y - m) (volume.restrict T) := hgi.sub (integrable_const m)
  have hexp : ∫ y in T, (g y - c) ^ 2 = (∫ y in T, (g y - m) ^ 2) + v * (m - c) ^ 2 := by
    have e : ∀ y, (g y - c) ^ 2 = (g y - m) ^ 2 + (2 * (m - c)) * (g y - m) + (m - c) ^ 2 :=
      fun y ↦ by ring
    simp_rw [e]
    have h1 : Integrable (fun y ↦ (g y - m) ^ 2 + (2 * (m - c)) * (g y - m)) (volume.restrict T) :=
      hs1.add (hgm'.const_mul _)
    rw [integral_add h1 (integrable_const _), integral_add hs1 (hgm'.const_mul _),
      integral_const_mul, integral_sub hgi (integrable_const m), hgm]
    simp [Measure.real, hvdef]
  set a := normalizedL2On T (fun y ↦ g y - m) with ha
  have hI : 0 ≤ ∫ y in T, (g y - m) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hA : a ^ 2 = v⁻¹ * ∫ y in T, (g y - m) ^ 2 := by
    rw [ha, normalizedL2On, volumeAverage, ← hvdef, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hv.le) hI)]
  have hX : volumeAverage T (fun y ↦ (g y - c) ^ 2) = a ^ 2 + (m - c) ^ 2 := by
    rw [volumeAverage, ← hvdef, hexp, hA]
    field_simp
  rw [hX]
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.2 ⟨add_nonneg ha0 (abs_nonneg _), ?_⟩
  nlinarith [mul_nonneg ha0 (abs_nonneg (m - c)), sq_abs (m - c)]

end IntermittentField
