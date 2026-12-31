module

public import Homogenization.Geometry.CubeMetric
public import Homogenization.Geometry.TriadicPartition
public import Homogenization.Multiscale.NormalizedNorms
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Homogenization.Besov.Poincare.Projection
import Homogenization.Geometry.Translation
import Homogenization.Deterministic.CoarseCaccioppoli.CutoffProduct.Geometry
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The difference of two means as an integral of the gradient

For two children `R` and `R'` of a triadic cube `Q`, and `R' = R + z`, the difference of the means
of a smooth function over `R'` and `R` is the integral over `Q` of `z · ∇u` against the weight
`Φ(y)`, the time which the segment `t ↦ y - tz`, `0 ≤ t ≤ 1`, spends in `R`. This weight is
bounded by one and Lipschitz on the children of `Q`.
-/

public section

open MeasureTheory Homogenization

namespace AnomalousScaling

variable {d : ℕ}

/-- The time which the segment `t ↦ y - tz`, `0 ≤ t ≤ 1`, spends in the cube `R`. -/
@[expose] noncomputable def crossingTime (R : TriadicCube d) (z y : Vec d) : ℝ :=
  volume.real {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ y - t • z ∈ cubeSet R}

private theorem segment_finite (p : ℝ → Prop) : volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ p t} ≠ ⊤ :=
  ((measure_mono fun _ ht ↦ ht.1).trans_lt (by simp : volume (Set.Icc (0 : ℝ) 1) < ⊤)).ne

theorem crossingTime_nonneg (R : TriadicCube d) (z y : Vec d) : 0 ≤ crossingTime R z y :=
  measureReal_nonneg

theorem crossingTime_le_one (R : TriadicCube d) (z y : Vec d) : crossingTime R z y ≤ 1 := by
  refine (measureReal_mono (fun _ ht ↦ ht.1) (by simp)).trans_eq
    (b := volume.real (Set.Icc (0 : ℝ) 1)) ?_
  simp

theorem measurable_crossingTime (R : TriadicCube d) (z : Vec d) :
    Measurable (crossingTime R z) := by
  have h1 : MeasurableSet {q : Vec d × ℝ | q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ q.1 - q.2 • z ∈ cubeSet R} := by
    have h : Measurable fun q : Vec d × ℝ ↦ q.1 - q.2 • z := by fun_prop
    exact (measurable_snd measurableSet_Icc).inter (h (measurableSet_cubeSet R))
  exact (measurable_measure_prodMk_left h1).ennreal_toReal

/-- One coordinate: the times at which exactly one of two points is in the interval. -/
private theorem volume_mismatch_le {a b α β w δ h : ℝ} (hh : 0 < h) (hab : |a - b| ≤ δ)
    (hw : h ≤ |w|) :
    volume.real {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬(a - t * w ∈ Set.Ico α β ↔ b - t * w ∈ Set.Ico α β)} ≤ 4 * (δ / h) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hab
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hw; linarith
  have hball : ∀ (γ t : ℝ), |a - t * w - γ| ≤ δ → t ∈ Metric.closedBall ((a - γ) / w) (δ / h) := by
    intro γ t ht
    rw [Metric.mem_closedBall, Real.dist_eq]
    have h1 : t - (a - γ) / w = -((a - t * w - γ) / w) := by field_simp; ring
    rw [h1, abs_neg, abs_div]
    gcongr
  have hsub : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬(a - t * w ∈ Set.Ico α β ↔ b - t * w ∈ Set.Ico α β)} ⊆
      Metric.closedBall ((a - α) / w) (δ / h) ∪ Metric.closedBall ((a - β) / w) (δ / h) := by
    rintro t ⟨-, ht⟩
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 := mt (hball α t) hcon.1
    have h2 := mt (hball β t) hcon.2
    rw [not_le] at h1 h2
    have h3 := abs_le.1 hab
    apply ht
    simp only [Set.mem_Ico]
    rcases lt_abs.1 h1 with h1 | h1 <;> rcases lt_abs.1 h2 with h2 | h2 <;>
      constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
  refine (measureReal_mono hsub ?_).trans ((measureReal_union_le _ _).trans ?_)
  · exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨Metric.isBounded_closedBall.measure_lt_top, Metric.isBounded_closedBall.measure_lt_top⟩)).ne
  · rw [Real.volume_real_closedBall (by positivity), Real.volume_real_closedBall (by positivity)]
    linarith

private theorem mem_cubeSet_iff (R : TriadicCube d) (x : Vec d) :
    x ∈ cubeSet R ↔ ∀ i, x i ∈ Set.Ico (((R.index i : ℝ) - 1 / 2) * cubeScaleFactor R)
      (((R.index i : ℝ) + 1 / 2) * cubeScaleFactor R) :=
  Iff.rfl

/-- Two points of one child are in the same position with respect to the faces of the children. -/
private theorem mem_Ico_iff_of_child {P R : TriadicCube d} (hs : P.scale = R.scale) {x y : Vec d}
    (hx : x ∈ cubeSet P) (hy : y ∈ cubeSet P) (i : Fin d) :
    x i ∈ Set.Ico (((R.index i : ℝ) - 1 / 2) * cubeScaleFactor R)
        (((R.index i : ℝ) + 1 / 2) * cubeScaleFactor R) ↔
      y i ∈ Set.Ico (((R.index i : ℝ) - 1 / 2) * cubeScaleFactor R)
        (((R.index i : ℝ) + 1 / 2) * cubeScaleFactor R) := by
  have hc : 0 < cubeScaleFactor R := zpow_pos (by norm_num) _
  have hPR : cubeScaleFactor P = cubeScaleFactor R := by rw [cubeScaleFactor, cubeScaleFactor, hs]
  have key : ∀ v : Vec d, v ∈ cubeSet P →
      (v i ∈ Set.Ico (((R.index i : ℝ) - 1 / 2) * cubeScaleFactor R)
        (((R.index i : ℝ) + 1 / 2) * cubeScaleFactor R) ↔ P.index i = R.index i) := by
    intro v hv
    obtain ⟨h1, h2⟩ := (mem_cubeSet_iff P v).1 hv i
    rw [hPR] at h1 h2
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := lt_of_mul_lt_mul_right (h1.trans_lt h4) hc.le
      have h6 := lt_of_mul_lt_mul_right (h3.trans_lt h2) hc.le
      have h7 : (P.index i : ℝ) < R.index i + 1 := by linarith
      have h8 : (R.index i : ℝ) < P.index i + 1 := by linarith
      have h9 : P.index i < R.index i + 1 := by exact_mod_cast h7
      have h10 : R.index i < P.index i + 1 := by exact_mod_cast h8
      omega
    · intro h
      rw [h] at h1 h2
      exact ⟨h1, h2⟩
  rw [key x hx, key y hy]

/-- The oscillation of the crossing time on the subcubes. -/
theorem abs_crossingTime_sub_le {Q R T : TriadicCube d} {n : ℕ} (hn : 1 ≤ n)
    (hR : R ∈ descendantsAtDepth Q 1) (hT : T ∈ descendantsAtDepth Q n) {z : Vec d}
    (hz : ∀ i, z i = 0 ∨ cubeScaleFactor Q / 3 ≤ |z i|) {x y : Vec d} (hx : x ∈ cubeSet T)
    (hy : y ∈ cubeSet T) :
    |crossingTime R z x - crossingTime R z y| ≤ 12 * d * (3 ^ n)⁻¹ := by
  have hQ : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  set A : Vec d → Set ℝ := fun v ↦ {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ v - t • z ∈ cubeSet R}
  have hmeasA : ∀ v, MeasurableSet (A v) := by
    intro v
    have : Measurable fun t : ℝ ↦ v - t • z := by fun_prop
    exact measurableSet_Icc.inter (this (measurableSet_cubeSet R))
  -- the child which contains `T`
  have hxQ := cubeSet_subset_of_mem_descendantsAtDepth hT hx
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  obtain ⟨P, hP, hTP⟩ : ∃ P ∈ descendantsAtDepth Q 1, T ∈ descendantsAtDepth P m := by
    obtain ⟨P, ⟨hP, hxP⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet 1 hxQ
    obtain ⟨S, ⟨hS, hxS⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet m hxP
    have h := (existsUnique_descendantAtDepth_mem_cubeSet (1 + m) hxQ).unique
      ⟨mem_descendantsAtDepth_add hP hS, hxS⟩ ⟨hT, hx⟩
    exact ⟨P, hP, h ▸ hS⟩
  have hPR : P.scale = R.scale := by
    rw [scale_eq_sub_of_mem_descendantsAtDepth hP, scale_eq_sub_of_mem_descendantsAtDepth hR]
  have hxP := cubeSet_subset_of_mem_descendantsAtDepth hTP hx
  have hyP := cubeSet_subset_of_mem_descendantsAtDepth hTP hy
  have hdist : ∀ i, |x i - y i| ≤ cubeScaleFactor Q / 3 ^ (1 + m) := by
    intro i
    have h1 := Gagliardo.dist_le_cubeScaleFactor_of_mem_cubeSet hx hy
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hT] at h1
    exact (dist_le_pi_dist x y i).trans h1
  set E : Fin d → Set ℝ := fun i ↦ {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ¬(x i - t * z i ∈ Set.Ico (((R.index i : ℝ) - 1 / 2) * cubeScaleFactor R)
        (((R.index i : ℝ) + 1 / 2) * cubeScaleFactor R) ↔
      y i - t * z i ∈ Set.Ico (((R.index i : ℝ) - 1 / 2) * cubeScaleFactor R)
        (((R.index i : ℝ) + 1 / 2) * cubeScaleFactor R))}
  have hE : ∀ i, volume.real (E i) ≤ 12 * (3 ^ (1 + m))⁻¹ := by
    intro i
    rcases hz i with h0 | h0
    · have : E i = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun t ht ↦ ht.2 ?_
        rw [h0, mul_zero, sub_zero, sub_zero]
        exact mem_Ico_iff_of_child hPR hxP hyP i
      rw [this, measureReal_empty]
      positivity
    · refine (volume_mismatch_le (by positivity) (hdist i) h0).trans (le_of_eq ?_)
      field_simp
      norm_num
  have hsub : symmDiff (A x) (A y) ⊆ ⋃ i, E i := by
    intro t ht
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists] at hcon
    have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      rcases ht with h | h
      · exact h.1.1
      · exact h.1.1
    have hiff : x - t • z ∈ cubeSet R ↔ y - t • z ∈ cubeSet R := by
      rw [mem_cubeSet_iff, mem_cubeSet_iff]
      refine forall_congr' fun i ↦ ?_
      have h1 : ¬(t ∈ Set.Icc (0 : ℝ) 1 ∧ _) := hcon i
      exact not_not.1 fun h2 ↦ h1 ⟨hIcc, h2⟩
    rcases ht with h | h
    · exact h.2 ⟨hIcc, hiff.1 h.1.2⟩
    · exact h.2 ⟨hIcc, hiff.2 h.1.2⟩
  have hEfin : volume (⋃ i, E i) ≠ ⊤ :=
    ((measure_mono (Set.iUnion_subset fun i _ ht ↦ ht.1)).trans_lt
      (by simp : volume (Set.Icc (0 : ℝ) 1) < ⊤)).ne
  calc |crossingTime R z x - crossingTime R z y| ≤ volume.real (symmDiff (A x) (A y)) :=
        abs_measureReal_sub_le_measureReal_symmDiff' (hmeasA x).nullMeasurableSet
          (hmeasA y).nullMeasurableSet (segment_finite _) (segment_finite _)
    _ ≤ volume.real (⋃ i, E i) := measureReal_mono hsub hEfin
    _ ≤ ∑ i, volume.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin d, 12 * ((3 : ℝ) ^ (1 + m))⁻¹ := Finset.sum_le_sum fun i _ ↦ hE i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### The integral identity -/

private theorem sub_eq_setIntegral {u : Vec d → ℝ} (hu : ContDiff ℝ 1 u) (x z : Vec d) :
    u (x + z) - u x = ∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ u (x + t • z) z := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ u (x + t • z)) (fderiv ℝ u (x + t • z) z) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add x
    exact ((hu.differentiable one_ne_zero) (x + t • z)).hasFDerivAt.comp_hasDerivAt t h1
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ u (x + t • z) z :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hc.intervalIntegrable 0 1)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, h]
  simp

/-- The difference of the means over two children of `Q`. -/
theorem cubeAverage_sub_cubeAverage_eq {Q R R' : TriadicCube d} (hR : R ∈ descendantsAtDepth Q 1)
    (hR' : R' ∈ descendantsAtDepth Q 1) {z : Vec d} (hz : z = cubeCenter R' - cubeCenter R)
    {u : Vec d → ℝ} (hu : ContDiff ℝ 1 u) :
    cubeAverage R' u - cubeAverage R u =
      3 ^ d * cubeAverage Q fun y ↦ fderiv ℝ u y z * crossingTime R z y := by
  set g : Vec d → ℝ := fun y ↦ fderiv ℝ u y z with hg
  have hgc : Continuous g := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsR := cubeSet_subset_of_mem_descendantsAtDepth hR
  have hsR' := cubeSet_subset_of_mem_descendantsAtDepth hR'
  have hc : cubeScaleFactor R' = cubeScaleFactor R := by
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR,
      cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR']
  have hvR : cubeVolume R' = cubeVolume R := by
    rw [cubeVolume_eq_scaleFactor_pow, cubeVolume_eq_scaleFactor_pow, hc]
  have hvQ : cubeVolume Q = 3 ^ d * cubeVolume R := by
    rw [cubeVolume_eq_scaleFactor_pow, cubeVolume_eq_scaleFactor_pow,
      cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR, div_pow]
    field_simp
  have hset : cubeSet R' = translateSet z (cubeSet R) := by
    ext x
    rw [mem_translateSet_iff_sub_mem]
    refine forall_congr' fun i ↦ ?_
    rw [hc, hz]
    simp only [Pi.sub_apply, cubeCenter, hc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hfinQ : IsFiniteMeasure (volume.restrict (cubeSet Q)) :=
    isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
  have hfinR : IsFiniteMeasure (volume.restrict (cubeSet R)) :=
    isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top R).ne
  have hbdd : ∀ S : TriadicCube d, Bornology.IsBounded (cubeSet S) := fun S ↦
    (Metric.isBounded_closedBall (x := cubeCenter S) (r := cubeScaleFactor S)).subset fun x hx ↦
      Gagliardo.dist_le_cubeScaleFactor_of_mem_cubeSet hx (by
        have : 0 < cubeScaleFactor S := zpow_pos (by norm_num) _
        intro i
        rw [cubeCenter]
        constructor <;> nlinarith)
  -- the points of the segment are in `Q`
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, translateSet (t • z) (cubeSet R) ⊆ cubeSet Q := by
    intro t ht x hx
    rw [mem_translateSet_iff_sub_mem] at hx
    have h1 : x - t • z + z ∈ cubeSet R' := by
      rw [hset, mem_translateSet_iff_sub_mem, add_sub_cancel_right]
      exact hx
    have h2 := (convex_cubeSet Q).add_smul_sub_mem (hsR hx) (hsR' h1) ht
    convert h2 using 1
    rw [add_sub_cancel_left, sub_add_cancel]
  set Z : Vec d × ℝ → ℝ := Set.indicator {q | q.1 - q.2 • z ∈ cubeSet R} fun q ↦ g q.1 with hZ
  have hmS : MeasurableSet {q : Vec d × ℝ | q.1 - q.2 • z ∈ cubeSet R} := by
    have : Measurable fun q : Vec d × ℝ ↦ q.1 - q.2 • z := by fun_prop
    exact this (measurableSet_cubeSet R)
  have hgQ : IntegrableOn g (cubeSet Q) :=
    (hgc.continuousOn.integrableOn_compact (hbdd Q).isCompact_closure).mono_set subset_closure
  have hZint : Integrable Z ((volume.restrict (cubeSet Q)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    (Integrable.comp_fst hgQ _).indicator hmS
  have hWint : Integrable (fun q : Vec d × ℝ ↦ g (q.1 + q.2 • z))
      ((volume.restrict (cubeSet R)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hcont : Continuous fun q : Vec d × ℝ ↦ g (q.1 + q.2 • z) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact
      ((hbdd R).isCompact_closure.prod isCompact_Icc)).mono_set
      (Set.prod_mono subset_closure le_rfl)
  have huR : ∀ S : TriadicCube d, IntegrableOn u (cubeSet S) := fun S ↦
    (hu.continuous.continuousOn.integrableOn_compact (hbdd S).isCompact_closure).mono_set
      subset_closure
  have hshift : IntegrableOn (fun x ↦ u (x + z)) (cubeSet R) := by
    have : Continuous fun x ↦ u (x + z) := hu.continuous.comp (by fun_prop)
    exact (this.continuousOn.integrableOn_compact (hbdd R).isCompact_closure).mono_set
      subset_closure
  have hmain : (∫ x in cubeSet R', u x) - ∫ x in cubeSet R, u x =
      ∫ y in cubeSet Q, g y * crossingTime R z y := by
    calc (∫ x in cubeSet R', u x) - ∫ x in cubeSet R, u x
        = ∫ x in cubeSet R, ∫ t in Set.Icc (0 : ℝ) 1, g (x + t • z) := by
          rw [hset, ← setIntegral_comp_addRight_translateSet, ← integral_sub hshift (huR R)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ sub_eq_setIntegral hu x z)
      _ = ∫ t in Set.Icc (0 : ℝ) 1, ∫ x in cubeSet R, g (x + t • z) :=
          integral_integral_swap hWint
      _ = ∫ t in Set.Icc (0 : ℝ) 1, ∫ y in cubeSet Q, Z (y, t) := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
          have h1 : (fun y ↦ Z (y, t)) = (translateSet (t • z) (cubeSet R)).indicator g := by
            funext y
            by_cases h : y - t • z ∈ cubeSet R
            · exact (Set.indicator_of_mem (show (y, t) ∈ _ from h) _).trans
                (Set.indicator_of_mem (mem_translateSet_iff_sub_mem.2 h) g).symm
            · exact (Set.indicator_of_notMem (show (y, t) ∉ _ from h) _).trans
                (Set.indicator_of_notMem (mt mem_translateSet_iff_sub_mem.1 h) g).symm
          have hm : MeasurableSet (translateSet (t • z) (cubeSet R)) := by
            rw [← preimage_subRight_eq_translateSet]
            exact (measurable_id.sub_const _) (measurableSet_cubeSet R)
          simp only [h1]
          rw [integral_indicator hm, Measure.restrict_restrict hm,
            Set.inter_eq_left.2 (hseg t ht)]
          exact setIntegral_comp_addRight_translateSet (t • z) (cubeSet R) g
      _ = ∫ y in cubeSet Q, ∫ t in Set.Icc (0 : ℝ) 1, Z (y, t) :=
          (integral_integral_swap (f := fun y t ↦ Z (y, t)) hZint).symm
      _ = ∫ y in cubeSet Q, g y * crossingTime R z y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          have hm : MeasurableSet {t : ℝ | y - t • z ∈ cubeSet R} := by
            have : Measurable fun t : ℝ ↦ y - t • z := by fun_prop
            exact this (measurableSet_cubeSet R)
          have h1 : (fun t ↦ Z (y, t)) =
              {t : ℝ | y - t • z ∈ cubeSet R}.indicator fun _ ↦ g y := by
            funext t
            by_cases h : y - t • z ∈ cubeSet R
            · exact (Set.indicator_of_mem (show (y, t) ∈ _ from h) _).trans
                (Set.indicator_of_mem (show t ∈ {t : ℝ | y - t • z ∈ cubeSet R} from h)
                  (fun _ ↦ g y)).symm
            · exact (Set.indicator_of_notMem (show (y, t) ∉ _ from h) _).trans
                (Set.indicator_of_notMem (show t ∉ {t : ℝ | y - t • z ∈ cubeSet R} from h)
                  (fun _ ↦ g y)).symm
          simp only [h1]
          rw [integral_indicator hm, Measure.restrict_restrict hm, setIntegral_const, smul_eq_mul,
            mul_comm, crossingTime, Set.inter_comm]
          rfl
  have hV : cubeVolume R ≠ 0 := (cubeVolume_pos R).ne'
  rw [cubeAverage, cubeAverage, cubeAverage, hvR, hvQ, ← mul_sub, hmain]
  field_simp
  rfl

end AnomalousScaling
