module

public import SpontaneousStochasticity.Strongrate.CellOscillation
public import Homogenization.Sobolev.L2Ambient
public import Mathlib.MeasureTheory.Function.L2Space
import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy

/-! # Indicator tests and the orthogonal cell-average decomposition -/

public section

namespace SpontaneousStochasticity.Strongrate

open Homogenization MeasureTheory Filter Set
open scoped ENNReal BigOperators

/-- The inner product against the unnormalized indicator equals the open-cell integral. -/
theorem strongrate_inner_indicator {d : ℕ} {Q V : Set (Vec d)}
    (hV : MeasurableSet V) (hVQ : V ⊆ Q) (hfin : (volume.restrict Q) V ≠ ⊤)
    (u : ScalarL2 Q) :
    inner ℝ (indicatorConstLp (μ := volume.restrict Q) 2 hV hfin (1 : ℝ)) u =
      ∫ x in V, u x := by
  rw [L2.inner_def]
  have hres : (volume.restrict Q).restrict V = (volume : Measure (Vec d)).restrict V := by
    rw [Measure.restrict_restrict hV, Set.inter_eq_left.mpr hVQ]
  rw [← hres, ← integral_indicator hV]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (μ := volume.restrict Q) (p := 2)
    (hs := hV) (hμs := hfin) (c := (1 : ℝ))] with x hx
  change inner ℝ (indicatorConstLp (μ := volume.restrict Q) 2 hV hfin (1 : ℝ) x) (u x) = _
  rw [hx]
  by_cases h : x ∈ V
  · rw [indicator_of_mem h, indicator_of_mem h, Real.inner_apply, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]

/-- Every cell indicator has essential supremum at most one. -/
theorem strongrate_indicator_eLpNorm {d : ℕ} {Q V : Set (Vec d)}
    (hV : MeasurableSet V) (hfin : (volume.restrict Q) V ≠ ⊤) :
    let e := indicatorConstLp (μ := volume.restrict Q) 2 hV hfin (1 : ℝ)
    MemLp e ∞ (volume.restrict Q) ∧ eLpNorm e ∞ (volume.restrict Q) ≤ 1 := by
  intro e
  have he : ∀ᵐ x ∂volume.restrict Q, ‖e x‖ ≤ 1 := by
    filter_upwards [indicatorConstLp_coeFn (μ := volume.restrict Q) (p := 2)
      (hs := hV) (hμs := hfin) (c := (1 : ℝ))] with x hx
    rw [show e x = _ from hx]
    by_cases h : x ∈ V
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  have hmem := memLp_top_of_bound (Lp.aestronglyMeasurable e) 1 he
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_exponent_top hmem.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  exact he.mono fun x hx => by rwa [← ofReal_norm, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one]

/-- The cell-average projection has the indicated constant value almost
everywhere on each open descendant. -/
private theorem strongrate_cellProjection_ae {d : ℕ} (Q : Homogenization.TriadicCube d) (m : ℕ)
    (u : ScalarL2 (openCubeSet Q)) {R : Homogenization.TriadicCube d}
    (hR : R ∈ descendantsAtDepth Q m) :
    let S := descendantsAtDepth Q m
    let μ := volume.restrict (openCubeSet Q)
    let e := fun T : S => indicatorConstLp (μ := μ) 2 (measurableSet_openCubeSet T.1)
      ((measure_mono (subset_univ _)).trans_lt (by
        rw [Measure.restrict_apply_univ]
        exact volume_openCubeSet_lt_top Q)).ne (1 : ℝ)
    let w := ∑ T : S, volumeAverage (openCubeSet T.1) u • e T
    (w : Vec d → ℝ) =ᵐ[volume.restrict (openCubeSet R)]
      fun _ => volumeAverage (openCubeSet R) u := by
  classical
  intro S μ e w
  have hrestrict : volume.restrict (openCubeSet R) ≤ μ :=
    Measure.restrict_mono_set volume (openCubeSet_subset_of_mem_descendantsAtDepth hR)
  have he : ∀ᵐ x ∂μ, ∀ T : S,
      (volumeAverage (openCubeSet T.1) u • e T : ScalarL2 (openCubeSet Q)) x =
        volumeAverage (openCubeSet T.1) u * (openCubeSet T.1).indicator (fun _ => (1 : ℝ)) x := by
    refine ae_all_iff.2 fun T => ?_
    have hcoe : (e T : Vec d → ℝ) =ᵐ[μ] (openCubeSet T.1).indicator (fun _ => 1) :=
      indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul (volumeAverage (openCubeSet T.1) u) (e T), hcoe]
      with x hx hy
    change _ = _ at hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, hy]
  have hw := Lp.coeFn_finsetSum (Finset.univ : Finset S)
    (fun T => volumeAverage (openCubeSet T.1) u • e T)
  filter_upwards [hw.filter_mono (ae_mono hrestrict), he.filter_mono (ae_mono hrestrict),
    ae_restrict_mem (measurableSet_openCubeSet R)] with x hx hxe hxR
  rw [show w x = ∑ T : S, (volumeAverage (openCubeSet T.1) u • e T :
      ScalarL2 (openCubeSet Q)) x from by simpa only [w, Finset.sum_apply] using hx]
  simp_rw [hxe]
  rw [Finset.sum_eq_single (⟨R, hR⟩ : S)]
  · rw [indicator_of_mem hxR, mul_one]
  · intro T _ hTR
    have hd : Disjoint (cubeSet T.1) (cubeSet R) :=
      pairwiseDisjoint_descendantsAtDepth Q m T.2 hR
        (fun h => hTR (Subtype.ext h))
    have hxT : x ∉ openCubeSet T.1 := fun ht =>
      hd.le_bot ⟨openCubeSet_subset_cubeSet T.1 ht, openCubeSet_subset_cubeSet R hxR⟩
    rw [indicator_of_notMem hxT, mul_zero]
  · simp

/-- The identity underlying the base case: the integral of the square is
the sum of the within-cell variances and the squares of the means. -/
private theorem strongrate_integral_sq_cells {d : ℕ} (Q : Homogenization.TriadicCube d) (m : ℕ)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (openCubeSet Q))) :
    (∫ x in openCubeSet Q, u x ^ 2) =
      (∑ R ∈ descendantsAtDepth Q m,
        ∫ x in openCubeSet R, (u x - volumeAverage (openCubeSet R) u) ^ 2) +
      (∑ R ∈ descendantsAtDepth Q m, cubeVolume R * volumeAverage (openCubeSet R) u ^ 2) := by
  rw [strongrate_integral_cells Q m _ hu.integrable_sq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro R hR
  let V := openCubeSet R
  let : IsFiniteMeasure (volume.restrict V) :=
    (isOpenBoundedConvexDomain_openCubeSet R).isFiniteMeasure_restrict_volume
  have hmem := hu.mono_measure (Measure.restrict_mono_set volume (openCubeSet_subset_of_mem_descendantsAtDepth hR))
  have hvol : 0 < (volume V).toReal := by
    rw [show V = openCubeSet R from rfl, volume_openCubeSet_toReal]
    exact cubeVolume_pos R
  have hh := Algsuperdiff.Section4.Provider.ExcessDecay.volumeAverage_sub_const_sq
    (measurableSet_openCubeSet R) hvol (volume_openCubeSet_lt_top R).ne
    (hmem.integrable one_le_two) hmem.integrable_sq (volumeAverage V u)
  have he : (∫ x in V, u x ^ 2) = (volume V).toReal * volumeAverage V (fun x => u x ^ 2) := by
    rw [volumeAverage, ← mul_assoc, mul_inv_cancel₀ hvol.ne', one_mul]
  have he' : (∫ x in V, (u x - volumeAverage V u) ^ 2) =
      (volume V).toReal * volumeAverage V (fun x => (u x - volumeAverage V u) ^ 2) := by
    conv_rhs => rw [volumeAverage]
    rw [← mul_assoc, mul_inv_cancel₀ hvol.ne', one_mul]
  change (∫ x in V, u x ^ 2) = (∫ x in V, (u x - volumeAverage V u) ^ 2) + _
  rw [he, he', hh, ← volume_openCubeSet_toReal R]
  ring


/-- The absolute value of a cell mean inherits an almost-everywhere bound. -/
theorem strongrate_abs_cell_mean_le {d : ℕ} (R : Homogenization.TriadicCube d)
    {u : Vec d → ℝ} {M : ℝ} (hb : ∀ᵐ x ∂volume.restrict (openCubeSet R), |u x| ≤ M) :
    |volumeAverage (openCubeSet R) u| ≤ M := by
  let V := openCubeSet R
  let : IsFiniteMeasure (volume.restrict V) :=
    (isOpenBoundedConvexDomain_openCubeSet R).isFiniteMeasure_restrict_volume
  have hn := norm_integral_le_of_norm_le_const
    (μ := volume.restrict V) (f := u) (C := M) (by simpa only [Real.norm_eq_abs] using hb)
  rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ, volume_openCubeSet_toReal] at hn
  rw [volumeAverage, abs_mul, abs_of_nonneg (by positivity), volume_openCubeSet_toReal]
  calc
    _ ≤ (cubeVolume R)⁻¹ * (M * cubeVolume R) :=
      mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (cubeVolume_pos R).le)
    _ = _ := by field_simp [(cubeVolume_pos R).ne']

private theorem strongrate_mean_mul_cellVolume {d : ℕ} (R : Homogenization.TriadicCube d)
    (u : Vec d → ℝ) :
    cubeVolume R * volumeAverage (openCubeSet R) u = ∫ x in openCubeSet R, u x := by
  rw [volumeAverage, volume_openCubeSet_toReal, ← mul_assoc, mul_inv_cancel₀ (cubeVolume_pos R).ne',
    one_mul]

/-- With a bounded half-Hölder representative, the square of the norm is
controlled by cell oscillation and the sum of absolute indicator pairings. -/
theorem strongrate_cell_energy {d : ℕ} (Q : Homogenization.TriadicCube d) (m : ℕ)
    {U : Set (Vec d)} (hU : U = openCubeSet Q)
    (u : ScalarL2 U) (v : Vec d → ℝ) (hv : v =ᵐ[volume.restrict U] u)
    {M K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ x ∂volume.restrict U, |u x| ≤ M)
    (hh : ∀ x ∈ U, ∀ y ∈ U, |v x - v y| ≤ K * euclideanDist x y ^ (1 / 2 : ℝ)) :
    ‖u‖ ^ 2 ≤ Real.sqrt (d : ℝ) * (cubeScaleFactor Q / (3 : ℝ) ^ m) * cubeVolume Q * K ^ 2 +
      M * ∑ R ∈ descendantsAtDepth Q m, |∫ x in openCubeSet R, u x| := by
  subst U
  have hvLp := (Lp.memLp u).ae_eq hv.symm
  have hnorm : ‖u‖ ^ 2 = ∫ x in openCubeSet Q, v x ^ 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hv.symm]
    exact toReal_eLpNorm_two_sq_eq_integral_sq hvLp
  rw [hnorm, strongrate_integral_sq_cells Q m hvLp]
  refine add_le_add (strongrate_cell_oscillation Q m hvLp hK hh) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro R hR
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hR
  have hrestrict := Measure.restrict_mono_set volume hsub
  have hmeanEq : volumeAverage (openCubeSet R) v = volumeAverage (openCubeSet R) u := by
    unfold volumeAverage
    rw [integral_congr_ae (hv.filter_mono (ae_mono hrestrict))]
  rw [hmeanEq]
  let a := volumeAverage (openCubeSet R) u
  have hmean := strongrate_abs_cell_mean_le R (hb.filter_mono (ae_mono hrestrict))
  calc
    cubeVolume R * a ^ 2 = |a| * |cubeVolume R * a| := by
      rw [abs_mul, abs_of_pos (cubeVolume_pos R), ← mul_left_comm, ← pow_two, sq_abs]
    _ ≤ M * |cubeVolume R * a| := mul_le_mul_of_nonneg_right hmean (abs_nonneg _)
    _ = _ := by rw [strongrate_mean_mul_cellVolume]

/-- The Hilbert norm of the projection residual is the sum of the same
within-cell squared oscillations used in the one-resolvent estimate. -/
theorem strongrate_cell_residual_sq {d : ℕ} (Q : Homogenization.TriadicCube d) (m : ℕ)
    {U : Set (Vec d)} (hU : U = openCubeSet Q)
    (u : ScalarL2 U) (v : Vec d → ℝ) (hv : v =ᵐ[volume.restrict U] u) :
    let S := descendantsAtDepth Q m
    let μ := volume.restrict U
    let e := fun R : S => indicatorConstLp (μ := μ) 2 (measurableSet_openCubeSet R.1)
      ((measure_mono (subset_univ _)).trans_lt (by
        rw [Measure.restrict_apply_univ, hU]
        exact volume_openCubeSet_lt_top Q)).ne (1 : ℝ)
    let w := ∑ R : S, volumeAverage (openCubeSet R.1) u • e R
    ‖u - w‖ ^ 2 = ∑ R ∈ S, ∫ x in openCubeSet R, (v x - volumeAverage (openCubeSet R) v) ^ 2 := by
  subst U
  intro S μ e w
  rw [Lp.norm_def, toReal_eLpNorm_two_sq_eq_integral_sq (Lp.memLp (u - w)),
    strongrate_integral_cells Q m _ (Lp.memLp (u - w)).integrable_sq]
  apply Finset.sum_congr rfl
  intro R hR
  have hmono := ae_mono (Measure.restrict_mono_set volume (openCubeSet_subset_of_mem_descendantsAtDepth hR))
  have hvR := hv.filter_mono hmono
  have hmeanEq : volumeAverage (openCubeSet R) v = volumeAverage (openCubeSet R) u := by
    unfold volumeAverage
    rw [integral_congr_ae hvR]
  rw [hmeanEq]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_sub u w).filter_mono hmono, hvR,
    strongrate_cellProjection_ae Q m u hR] with x hx hV hW
  rw [hx, Pi.sub_apply, hV, hW]

end SpontaneousStochasticity.Strongrate
