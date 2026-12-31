module

public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Dimension.Local
import MatrixChaos.Common.Dimension.PackingMass
import MatrixChaos.Frozen.local_and_global_dimensions
import MatrixChaos.Spectra.Addresses.Radii
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Covering.Vitali
import QuenchedIntermittency.Common.Rates.BorelCantelli

/-! # The dimensions of the sets of points of given local dimension (Lemma 10.1(a),(b))

Source: `sections/10-typical.tex:12-27`. The statements hold for a finite measure on a separable metric space. For the
Hausdorff dimension in (a) the balls of large mass are selected by the Vitali covering lemma, which replaces the count of
separated points of the source; no bounded support is needed. -/

public section

open MeasureTheory Filter Topology Set MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Typical

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- The lower local dimension of a finite measure is nonnegative. -/
theorem lowerLocalDim_nonneg [IsFiniteMeasure μ] (x : X) : 0 ≤ lowerLocalDim μ x := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs ↦ ?_
  have hs' : 0 < -s := neg_pos.2 (EReal.coe_neg'.1 hs)
  refine Spectra.Addresses.le_lowerLocalDim_of_eventually_ballMass_le ?_
  have ht : Tendsto (fun r : ℝ ↦ μ univ * ENNReal.ofReal r ^ (-s)) (𝓝[>] 0) (𝓝 0) := by
    refine (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (measure_ne_top μ _) hs').comp ?_
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with r hr hr0
  have h0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr0
  calc μ (Metric.ball x r) ≤ μ univ * (ENNReal.ofReal r ^ (-s) * ENNReal.ofReal r ^ s) := by
        rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top, neg_add_cancel, ENNReal.rpow_zero, mul_one]
        exact measure_mono (subset_univ _)
    _ ≤ 1 * ENNReal.ofReal r ^ s := by
        rw [← mul_assoc]
        exact mul_le_mul' hr.le le_rfl
    _ = _ := one_mul _

/-- One scale of the Vitali covering: countably many balls of radius at most `5δ` cover `E`, with bounded sum of the powers
`s` of the diameters, if every point of `E` has a ball of radius `r < δ` and mass at least `r^s`. -/
private theorem exists_cover [SecondCountableTopology X] {E : Set X} {s δ : ℝ} (hs : 0 ≤ s)
    (h : ∀ x ∈ E, ∃ r ∈ Ioo 0 δ, ENNReal.ofReal r ^ s ≤ μ (Metric.ball x r)) :
    ∃ (u : Set E) (T : u → Set X), u.Countable ∧ (∀ i, Metric.ediam (T i) ≤ ENNReal.ofReal (10 * δ)) ∧
      E ⊆ ⋃ i, T i ∧ ∑' i, Metric.ediam (T i) ^ s ≤ 10 ^ s * μ univ := by
  choose! r hr hm using h
  obtain ⟨u, -, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (univ : Set E)
    (fun x ↦ (x : X)) (fun x ↦ r x) δ (fun x _ ↦ (hr x x.2).2.le) 5 (by norm_num)
  have hu : u.Countable := hdisj.countable_of_nonempty_interior fun x _ ↦
    ⟨x, interior_mono Metric.ball_subset_closedBall (by
      rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (hr x x.2).1)⟩
  have hdiam (i : u) : Metric.ediam (Metric.closedBall (i : X) (5 * r i)) ≤ 10 * ENNReal.ofReal (r i) := by
    rw [← Metric.closedEBall_ofReal (by linarith [(hr i i.1.2).1])]
    refine Metric.ediam_closedEBall_le.trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    norm_num
  refine ⟨u, fun i ↦ Metric.closedBall (i : X) (5 * r i), hu, fun i ↦ (hdiam i).trans ?_, fun x hx ↦ ?_, ?_⟩
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    exact (hr i i.1.2).2.le
  · obtain ⟨b, hb, hsub⟩ := hcov ⟨x, hx⟩ (mem_univ _)
    exact mem_iUnion.2 ⟨⟨b, hb⟩, hsub (Metric.mem_closedBall_self (hr x hx).1.le)⟩
  · have : Countable u := hu.to_subtype
    calc _ ≤ ∑' i : u, 10 ^ s * μ (Metric.closedBall (i : X) (r i)) := ENNReal.tsum_le_tsum fun i ↦ by
          refine (ENNReal.rpow_le_rpow (hdiam i) hs).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs]
          gcongr
          exact (hm i i.1.2).trans (measure_mono Metric.ball_subset_closedBall)
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          refine (tsum_meas_le_meas_iUnion_of_disjoint μ (fun _ ↦ measurableSet_closedBall) fun i j hij ↦ ?_).trans
            (measure_mono (subset_univ _))
          exact hdisj i.2 j.2 (Subtype.coe_injective.ne hij)

/-- **Lemma 10.1(a), Hausdorff dimension**: `dim_H {dim_loc(μ, ·) ≤ t} ≤ t`. -/
theorem hausdorffDim_lowerLocalDim_le [SecondCountableTopology X] [IsFiniteMeasure μ] (t : ℝ) :
    hausdorffDim {x | lowerLocalDim μ x ≤ t} ≤ t := by
  set E := {x | lowerLocalDim μ x ≤ t}
  rcases E.eq_empty_or_nonempty with hE | hE
  · simp [hausdorffDim, hE]
  have ht : 0 ≤ t := EReal.coe_nonneg.1 ((lowerLocalDim_nonneg _).trans hE.some_mem)
  refine EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ ?_
  have hts : t < s := EReal.coe_lt_coe_iff.1 hs
  have hs0 : 0 ≤ s := ht.trans hts.le
  have hball (n : ℕ) : ∀ x ∈ E, ∃ r ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), ENNReal.ofReal r ^ s ≤ μ (Metric.ball x r) := by
    intro x hx
    by_contra! hcon
    refine (hx.trans_lt hs).not_ge (Spectra.Addresses.le_lowerLocalDim_of_eventually_ballMass_le ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] with r hr using (hcon r hr).le
  choose u T hu hd hcov hsum using fun n ↦ exists_cover hs0 (hball n)
  have (n : ℕ) : Countable (u n) := (hu n).to_subtype
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (10 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 10)
  have hH := (Measure.hausdorffMeasure_le_liminf_tsum s E _ hlim T (Eventually.of_forall hd)
    (Eventually.of_forall hcov)).trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦
      let ⟨n, hn⟩ := hb.exists
      hn.trans (hsum n))
  have hne : Measure.hausdorffMeasure ((⟨s, hs0⟩ : ℝ≥0) : ℝ) E ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs0 (by norm_num)) (measure_ne_top μ _)) hH
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.2 (dimH_le_of_hausdorffMeasure_ne_top hne)
  rwa [hausdorffDim, ite_eq_right hE.ne_empty]

/-- **Lemma 10.1(a), packing dimension**: `dim_P {Dim_loc(μ, ·) ≤ t} ≤ t`. -/
theorem packingDim_upperLocalDim_le [IsFiniteMeasure μ] (t : ℝ) :
    packingDim {x | upperLocalDim μ x ≤ t} ≤ t := by
  refine EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ ?_
  have hsub : {x | upperLocalDim μ x ≤ t} ⊆
      ⋃ n : ℕ, {x | ∀ r ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), ENNReal.ofReal r ^ s ≤ μ (Metric.ball x r)} := by
    intro x hx
    obtain ⟨ρ, hρ, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (eventually_rpow_le_ballMass (hx.trans_lt hs))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
    exact mem_iUnion.2 ⟨n, fun r hr ↦ h ⟨hr.1, hr.2.trans hn⟩⟩
  refine (packingDim_mono hsub).trans ((packingDim_iUnion _).trans_le (iSup_le fun n ↦ ?_))
  exact (packingDim_le_upperBoxDim _).trans
    (upperBoxDim_le_of_rpow_le_ballMass (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) fun _ hx ↦ hx)

/-- **Lemma 5.1(1) on a set**: a lower bound for the lower local dimension almost everywhere on a set of
positive mass bounds the Hausdorff dimension of the set. -/
theorem le_hausdorffDim_of_ae [IsFiniteMeasure μ] {t : ℝ} {E : Set X} (hE : MeasurableSet E) (hpos : 0 < μ E)
    (h : ∀ᵐ x ∂μ, x ∈ E → (t : EReal) ≤ lowerLocalDim μ x) : (t : EReal) ≤ hausdorffDim E := by
  rcases lt_or_ge t 0 with ht | ht
  · exact (EReal.coe_neg'.2 ht).le.trans (hausdorffDim_nonneg (nonempty_of_measure_ne_zero hpos.ne'))
  have hν : 0 < μ.restrict E E := by rwa [Measure.restrict_apply_self]
  refine (local_and_global_dimensions (μ := μ.restrict E) (fun h0 ↦ by simp [h0] at hν) ht).1 ?_ E hE hν
  filter_upwards [(ae_restrict_iff' hE).2 h] with x hx
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs ↦
    Spectra.Addresses.le_lowerLocalDim_of_eventually_ballMass_le ?_
  exact (eventually_ballMass_le_rpow (hs.trans_le hx)).mono fun r hr ↦ (Measure.restrict_apply_le _ _).trans hr

omit [BorelSpace X] in
/-- The points of a set of small box dimension near which the mass is small have small mass. -/
private theorem measure_light_le {T : Set X} {s s' r : ℝ} (hr : 0 < r)
    (hN : (Metric.coveringNumber r.toNNReal T : ℝ≥0∞) ≤ ENNReal.ofReal r ^ (-s)) :
    μ (T ∩ {x | μ (Metric.ball x (3 * r)) < ENNReal.ofReal r ^ s'}) ≤ ENNReal.ofReal r ^ (s' - s) := by
  have h0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
  have hfin : Metric.coveringNumber r.toNNReal T ≠ ⊤ := fun h ↦ by
    rw [h, ENat.toENNReal_top, top_le_iff] at hN
    exact ENNReal.rpow_ne_top_of_ne_zero h0 ENNReal.ofReal_ne_top hN
  set C := Metric.minimalCover r.toNNReal T
  have hC : C.Finite := Metric.finite_minimalCover
  have hsub : T ∩ {x | μ (Metric.ball x (3 * r)) < ENNReal.ofReal r ^ s'} ⊆
      ⋃ c ∈ hC.toFinset, Metric.closedBall c r ∩ {x | μ (Metric.ball x (3 * r)) < ENNReal.ofReal r ^ s'} := by
    rintro x ⟨hxT, hx⟩
    obtain ⟨c, hc, hxc⟩ := Metric.isCover_minimalCover hfin hxT
    refine mem_biUnion (hC.mem_toFinset.2 hc) ⟨?_, hx⟩
    rw [Metric.mem_closedBall, dist_edist]
    refine ENNReal.toReal_le_of_le_ofReal hr.le ?_
    simpa [ENNReal.ofReal] using hxc
  have hcell (c : X) : μ (Metric.closedBall c r ∩ {x | μ (Metric.ball x (3 * r)) < ENNReal.ofReal r ^ s'}) ≤
      ENNReal.ofReal r ^ s' := by
    rcases (Metric.closedBall c r ∩ {x | μ (Metric.ball x (3 * r)) < ENNReal.ofReal r ^ s'}).eq_empty_or_nonempty
      with h | ⟨x, hxc, hx⟩
    · simp [h]
    refine (measure_mono fun y hy ↦ ?_).trans hx.le
    have h1 := Metric.mem_closedBall.1 hy.1
    have h2 := Metric.mem_closedBall'.1 hxc
    exact Metric.mem_ball.2 (by linarith [dist_triangle y c x])
  calc _ ≤ ∑ _c ∈ hC.toFinset, ENNReal.ofReal r ^ s' :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c _ ↦ hcell c))
    _ = (Metric.coveringNumber r.toNNReal T : ℝ≥0∞) * ENNReal.ofReal r ^ s' := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Metric.encard_minimalCover hfin, hC.encard_eq_coe_toFinset_card]
        simp
    _ ≤ ENNReal.ofReal r ^ (-s) * ENNReal.ofReal r ^ s' := by gcongr
    _ = _ := by rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top, neg_add_eq_sub]

/-- The upper local dimension is at most the upper box dimension almost everywhere on a set. -/
private theorem ae_upperLocalDim_le_of_upperBoxDim {T : Set X} {s s' : ℝ} (hs : s < s')
    (hT : upperBoxDim T < (s : EReal)) : ∀ᵐ x ∂μ, x ∈ T → upperLocalDim μ x ≤ (s' : EReal) := by
  have hr (n : ℕ) : (0 : ℝ) < 1 / 3 ^ n := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 3 ^ n : ℝ).toNNReal) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ Real.toNNReal_pos.2 (hr n)⟩
    have := tendsto_real_toNNReal (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num))
    simpa using this
  have hcov : ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (1 / 3 ^ n : ℝ).toNNReal T : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 3 ^ n) ^ (-s) := by
    filter_upwards [hlim.eventually (eventually_lt_of_limsup_lt hT),
      hlim.eventually (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ≥0)))] with n hn hn1
    exact (coveringNumber_logRatio_le_iff hn1.1 hn1.2 s).1 hn.le
  have hBC := QuenchedIntermittency.Common.qicommon_ae_eventually_notMem_exp μ
    (S := fun n : ℕ ↦ T ∩ {x | μ (Metric.ball x (3 * (1 / 3 ^ n))) < ENNReal.ofReal (1 / 3 ^ n) ^ s'})
    (c := Real.log 3 * (s' - s)) (mul_pos (Real.log_pos (by norm_num)) (sub_pos.2 hs)) 1 (hcov.mono fun n hn ↦ by
      refine (measure_light_le (hr n) hn).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (hr n), one_mul, Real.rpow_def_of_pos (hr n), one_div, Real.log_inv, Real.log_pow]
      congr 2
      ring)
  filter_upwards [hBC] with x hx hxT
  refine Spectra.Addresses.upperLocalDim_le_of_scaled_triadic one_pos three_pos (hx.mono fun n hn ↦ ?_)
  rw [mul_div_assoc]
  exact not_lt.1 fun h ↦ hn ⟨hxT, h⟩

/-- **Lemma 10.1(b)**: if `μ(E) > 0` and `Dim_loc(μ, x) ≥ t` at `μ`-almost every `x ∈ E`, then `dim_P E ≥ t`. -/
theorem le_packingDim_of_ae {t : ℝ} {E : Set X} (hpos : 0 < μ E)
    (h : ∀ᵐ x ∂μ, x ∈ E → (t : EReal) ≤ upperLocalDim μ x) : (t : EReal) ≤ packingDim E := by
  by_contra! hlt
  obtain ⟨s, hs, hst⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨s', hs', hst'⟩ := exists_between (EReal.coe_lt_coe_iff.1 hst)
  simp only [packingDim, iInf_lt_iff] at hs
  obtain ⟨T, hET, hT⟩ := hs
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h, ae_all_iff.2 fun n ↦ ae_upperLocalDim_le_of_upperBoxDim (μ := μ) hs'
    ((le_iSup (fun n ↦ upperBoxDim (T n)) n).trans_lt hT)] with x hx hxT hxE
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hET hxE)
  exact ((hx hxE).trans (hxT n hn)).not_gt (EReal.coe_lt_coe_iff.2 hst')

end ScalarMultifractal.Typical
