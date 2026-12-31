module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.AffineExcess
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Mathlib.MeasureTheory.Measure.OpenPos
import AZCondensed.Prelim.LocalCube.HarmonicGradient
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderExcess
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.BallForcing
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.CampanatoGeometry
import Homogenization.Geometry.CubeMetric

/-! # Interior harmonic estimates for the nested-cube argument -/

public section

namespace AZCondensed.Prelim

open Homogenization MeasureTheory Metric Set InnerProductSpace
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Homogenization.Book.Ch01 (meanSquareDeviationOn volume_euclideanBall_toReal_ne_zero)
open scoped ENNReal Pointwise

variable {d : ℕ}

private theorem localCube_eq_ball (z : Vec d) (i : ℤ) :
    cube z i = ball z ((3 : ℝ) ^ i / 2) := by
  rw [cube, ← ball_cubeCenter_eq_openCubeSet]
  have hc : cubeCenter (originCube d i) = 0 := by
    ext k
    simp [cubeCenter, originCube]
  have hr : cubeRadius (originCube d i) = (3 : ℝ) ^ i / 2 := by
    simp [cubeRadius, cubeScaleFactor, originCube]
    ring
  rw [hc, hr]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [mem_ball, dist_eq_norm, vadd_eq_add] using hv
  · intro hx
    refine ⟨x - z, ?_, by simp [vadd_eq_add]⟩
    simpa [mem_ball, dist_eq_norm] using hx

private theorem localCube_volume (z : Vec d) (i : ℤ) :
    (volume (cube z i)).toReal = ((3 : ℝ) ^ i) ^ d := by
  rw [localCube_eq_ball, volume_metricBall_toReal z (by positivity)]
  congr 1
  ring

private theorem localCube_interior_derivative_bounds (d : ℕ) [NeZero d] :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ (y z : Vec d) (j a : ℤ) (w : Vec d → ℝ),
        MemLp w 2 (volume.restrict (cube y j)) →
        HarmonicOnNhd (w ∘ toEuc.symm) (toEuc '' cube y j) →
        (∀ x ∈ cube z a, ball x ((3 : ℝ) ^ (j - 2)) ⊆ cube y j) →
        ∀ x ∈ cube z a,
          ‖fderiv ℝ (w ∘ toEuc.symm) (toEuc x)‖ ≤
            B₁ * (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) w ∧
          ‖fderiv ℝ (fderiv ℝ (w ∘ toEuc.symm)) (toEuc x)‖ ≤
            B₂ * ((3 : ℝ) ^ (-j)) ^ 2 * normalizedL2On (cube y j) w := by
  obtain ⟨C₁, hC₁, HC₁⟩ := exists_harmonic_gradient_l2_bound d
  obtain ⟨C₂, hC₂, HC₂⟩ := interiorSecondDerivEstimateL2 d
  let ω := (volume (smallContrastUnitBall d)).toReal
  let P := Real.sqrt ((18 : ℝ) ^ d / ω)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  refine ⟨18 * C₁ * P, 18 ^ 2 * C₂ * P, by positivity, by positivity, ?_⟩
  intro y z j a w hw hharm hsep x hx
  let r : ℝ := (3 : ℝ) ^ j / 18
  let R : ℝ := (3 : ℝ) ^ (j - 2)
  have hr : 0 < r := by positivity
  have hR : R = 2 * r := by
    dsimp [R, r]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
    ring
  have hrR : r < R := by linarith
  have hball : euclideanBall x r ⊆ cube y j :=
    fun p hp ↦ hsep x hx ((ball_subset_ball hrR.le) (euclideanBall_subset_metricBall hr hp))
  have hEball : ball (toEuc x) R ⊆ toEuc '' cube y j := by
    intro p hp
    have hp' : toEuc.symm p ∈ euclideanBall x R :=
      (mem_euclideanBall_toEuc_iff (toEuc.symm p) x (by linarith : 0 < R)).1 (by simpa using hp)
    exact ⟨toEuc.symm p, hsep x hx (euclideanBall_subset_metricBall (by linarith) hp'),
      toEuc.apply_symm_apply p⟩
  have hv : 0 < (volume (euclideanBall x r)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (volume_euclideanBall_toReal_ne_zero x hr))
  have hω : 0 < ω := by
    have h := volume_euclideanBall_toReal_ne_zero (0 : Vec d) (by norm_num : 0 < (1 : ℝ))
    change (volume (euclideanBall (0 : Vec d) 1)).toReal ≠ 0 at h
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
  have hratio : Real.sqrt ((volume (cube y j)).toReal / (volume (euclideanBall x r)).toReal) = P := by
    rw [localCube_volume, volume_euclideanBall_toReal_eq_unit_mul_pow x hr]
    change Real.sqrt (((3 : ℝ) ^ j) ^ d / (ω * r ^ d)) = _
    congr 1
    dsimp [r]
    rw [div_pow]
    field_simp [hω.ne', pow_ne_zero _ (zpow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))]
  have hL2 := normalizedL2On_le_of_subset hball (by rw [localCube_volume]; positivity)
      hv hw.integrable_sq
  rw [hratio] at hL2
  have hmsd : Real.sqrt (meanSquareDeviationOn (euclideanBall (toEuc.symm (toEuc x)) r)
        ((w ∘ toEuc.symm) ∘ toEuc) 0) = normalizedL2On (euclideanBall x r) w := by
    rw [ContinuousLinearEquiv.symm_apply_apply, comp_toEuc_symm_toEuc]
    simp only [meanSquareDeviationOn, normalizedL2On, sub_zero]
  have h1 := HC₁ (w ∘ toEuc.symm) (toEuc x) hr hrR (hharm.mono hEball)
  have h2 := HC₂ (w ∘ toEuc.symm) (toEuc x) 0 hr hrR (hharm.mono hEball)
  rw [hmsd] at h1 h2
  have hinv : r⁻¹ = 18 * (3 : ℝ) ^ (-j) := by
    dsimp [r]
    rw [inv_div, zpow_neg]
    ring
  constructor
  · refine h1.trans ((mul_le_mul_of_nonneg_left hL2 (by positivity)).trans_eq ?_)
    rw [hinv]
    ring
  · refine h2.trans ((mul_le_mul_of_nonneg_left hL2 (by positivity)).trans_eq ?_)
    rw [hinv]
    ring

private theorem continuousOn_essSup_bounds {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : ContinuousOn f U) (hf₀ : ∀ x ∈ U, 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x ∈ U, f x ≤ B) :
    let S := eLpNormEssSup f (volume.restrict U)
    S ≠ ∞ ∧ (∀ x ∈ U, f x ≤ S.toReal) ∧ S.toReal ≤ B := by
  dsimp only
  let S := eLpNormEssSup f (volume.restrict U)
  have hS : S ≤ ENNReal.ofReal B := by
    refine eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem hU.measurableSet).mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ x hx)]
    exact hbound x hx
  have hfin : S ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  have hae : ∀ᵐ x ∂volume.restrict U, f x ≤ S.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict U)] with x hx
    have := ENNReal.toReal_mono hfin hx
    exact (le_abs_self _).trans (by simpa using this)
  have heq : (fun x ↦ max (f x) S.toReal) =ᵐ[volume.restrict U] fun _ ↦ S.toReal :=
    hae.mono fun _ hx ↦ max_eq_right hx
  have hcont : ContinuousOn (fun x ↦ max (f x) S.toReal) U :=
    continuous_max.comp_continuousOn (hf.prodMk continuousOn_const)
  have heqOn := Measure.eqOn_open_of_ae_eq heq hU hcont continuousOn_const
  refine ⟨hfin, fun x hx ↦ (le_max_left _ _).trans_eq (heqOn hx), ?_⟩
  simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS

/-- Equation (3.51) (interior harmonic). Taylor approximation and interior harmonic estimates on an inner
cube. The boundary distance is encoded by inclusion of the open balls of radius `3^(j-2)` around every inner
point. The derivative norms are the finite essential suprema of the Euclidean operator norms. -/
theorem exists_harmonic_interior_oscillation_excess (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y z : Vec d) (j a : ℤ) (w : Vec d → ℝ),
      MemLp w 2 (volume.restrict (cube y j)) →
      HarmonicOnNhd (w ∘ toEuc.symm) (toEuc '' cube y j) →
      (∀ x ∈ cube z a, ball x ((3 : ℝ) ^ (j - 2)) ⊆ cube y j) →
      let D := cube z a
      let G := eLpNormEssSup (fun x : Vec d ↦ ‖fderiv ℝ (w ∘ toEuc.symm) (toEuc x)‖)
        (volume.restrict D)
      let H := eLpNormEssSup (fun x : Vec d ↦ ‖fderiv ℝ (fderiv ℝ (w ∘ toEuc.symm)) (toEuc x)‖)
        (volume.restrict D)
      G ≠ ∞ ∧ H ≠ ∞ ∧
      (3 : ℝ) ^ (-a) * normalizedL2On D (fun x ↦ w x - volumeAverage D w) +
        (3 : ℝ) ^ (j - a) * affineExcessScaled a D w ≤ C * (G.toReal + (3 : ℝ) ^ j * H.toReal) ∧
      G.toReal + (3 : ℝ) ^ j * H.toReal ≤ C * (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) w := by
  obtain ⟨B₁, B₂, hB₁, hB₂, HB⟩ := localCube_interior_derivative_bounds d
  let K := Real.sqrt (d : ℝ)
  let C := 1 + K + K ^ 2 + B₁ + B₂
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y z j a w hw hharm hsep
  dsimp only
  set D := cube z a
  let u := w ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d)
  let Z := toEuc z
  let l : ℝ := (3 : ℝ) ^ a
  let G := (eLpNormEssSup (fun x : Vec d ↦ ‖fderiv ℝ u (toEuc x)‖) (volume.restrict D)).toReal
  let H := (eLpNormEssSup (fun x : Vec d ↦ ‖fderiv ℝ (fderiv ℝ u) (toEuc x)‖)
    (volume.restrict D)).toReal
  have hl : 0 < l := by positivity
  have hD : D = ball z (l / 2) := localCube_eq_ball z a
  have hz : z ∈ D := by rw [hD]; exact mem_ball_self (by positivity)
  have hsub : D ⊆ cube y j := fun x hx ↦ hsep x hx (mem_ball_self (by positivity))
  have hDopen : IsOpen D := by rw [hD]; exact isOpen_ball
  have hDfin : volume D ≠ ∞ := by rw [hD]; exact measure_ball_lt_top.ne
  have hDpos : 0 < volume D := by rw [hD]; exact measure_ball_pos volume z (by positivity)
  have hDreal : 0 < (volume D).toReal := ENNReal.toReal_pos hDpos.ne' hDfin
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hDfin
  have hwD := hw.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hbounds := HB y z j a w hw hharm hsep
  have hconv : Convex ℝ (toEuc '' D) := by
    rw [hD]
    exact (convex_ball z (l / 2)).linear_image toEuc.toLinearMap
  have hharD : HarmonicOnNhd u (toEuc '' D) := hharm.mono (image_mono hsub)
  have hGcont : ContinuousOn (fun x : Vec d ↦ ‖fderiv ℝ u (toEuc x)‖) D := by
    intro x hx
    exact (((hharD _ ⟨x, hx, rfl⟩).1.fderiv_right (m := 1) (by norm_num)).continuousAt.norm.comp
      toEuc.continuous.continuousAt).continuousWithinAt
  have hHcont : ContinuousOn (fun x : Vec d ↦ ‖fderiv ℝ (fderiv ℝ u) (toEuc x)‖) D := by
    intro x hx
    have hc := ((hharD _ ⟨x, hx, rfl⟩).1.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)
    exact (hc.continuousAt.norm.comp toEuc.continuous.continuousAt).continuousWithinAt
  have hnorm := normalizedL2On_nonneg (cube y j) w
  obtain ⟨hGfin, hG, hGupper⟩ := continuousOn_essSup_bounds hDopen hGcont (fun _ _ ↦ norm_nonneg _)
    (by positivity : 0 ≤ B₁ * (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) w)
    (fun x hx ↦ (hbounds x hx).1)
  obtain ⟨hHfin, hH, hHupper⟩ := continuousOn_essSup_bounds hDopen hHcont (fun _ _ ↦ norm_nonneg _)
    (by positivity : 0 ≤ B₂ * ((3 : ℝ) ^ (-j)) ^ 2 * normalizedL2On (cube y j) w)
    (fun x hx ↦ (hbounds x hx).2)
  change (∀ x ∈ D, ‖fderiv ℝ u (toEuc x)‖ ≤ G) at hG
  change (∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ u) (toEuc x)‖ ≤ H) at hH
  change G ≤ _ at hGupper
  change H ≤ _ at hHupper
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  refine ⟨hGfin, hHfin, ?_⟩
  have hdiff (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ toEuc '' D) :
      DifferentiableAt ℝ u p := (hharD p hp).1.differentiableAt (by norm_num)
  have hdG (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ toEuc '' D) :
      DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hharD p hp).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdist (x : Vec d) (hx : x ∈ D) : ‖toEuc x - Z‖ ≤ K * l := by
    have hx' : ‖x - z‖ ≤ l := by rw [hD, mem_ball, dist_eq_norm] at hx; linarith
    rw [show toEuc x - Z = toEuc (x - z) from (map_sub toEuc x z).symm]
    exact (norm_toEuc_le _).trans (mul_le_mul_of_nonneg_left hx' hK)
  have hvalue (x : Vec d) (hx : x ∈ D) : |w x - w z| ≤ G * (K * l) := by
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun p ⟨v, hv, heq⟩ ↦ heq ▸ hG v hv) ⟨z, hz, rfl⟩ ⟨x, hx, rfl⟩
    have he : u (toEuc x) = w x := by simp [u]
    have hez : u Z = w z := by simp [u, Z]
    rw [he, hez, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdist x hx) hG0)
  have hosc : normalizedL2On D (fun x ↦ w x - volumeAverage D w) ≤ G * (K * l) := by
    refine (normalizedL2On_sub_average_le_sub_const hDpos hDfin
      (hwD.integrable (by norm_num)) hwD.integrable_sq (w z)).trans ?_
    exact normalizedL2On_le_of_abs_le hDopen.measurableSet hDreal hDfin (by positivity)
      (hwD.sub (memLp_const (w z))).integrable_sq hvalue
  let L := fderiv ℝ u Z
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ u p - L (p - Z)
  have hF (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ toEuc '' D) :
      HasFDerivAt F (fderiv ℝ u p - L) p :=
    (hdiff p hp).hasFDerivAt.sub (L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const Z))
  have hrem (x : Vec d) (hx : x ∈ D) :
      |w x - (w z + L (toEuc x - Z))| ≤ H * (K * l) ^ 2 := by
    have hgrad (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ toEuc '' D) :
        ‖fderiv ℝ u p - L‖ ≤ H * (K * l) := by
      obtain ⟨v, hv, rfl⟩ := hp
      exact (hconv.norm_image_sub_le_of_norm_fderiv_le hdG
        (fun p ⟨x, hx, heq⟩ ↦ heq ▸ hH x hx) ⟨z, hz, rfl⟩ ⟨v, hv, rfl⟩).trans
          (mul_le_mul_of_nonneg_left (hdist v hv) hH0)
    have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p hp ↦ (hF p hp).hasFDerivWithinAt) hgrad ⟨z, hz, rfl⟩ ⟨x, hx, rfl⟩
    have he : F (toEuc x) - F Z = w x - (w z + L (toEuc x - Z)) := by
      simp only [F, u, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, Z,
        sub_self, map_zero, sub_zero]
      ring
    rw [he, Real.norm_eq_abs] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hdist x hx) (by positivity)).trans_eq ?_)
    ring
  let ξ := gradField w z
  let c := w z - vecDot ξ z
  have hwd : fderiv ℝ w z = L.comp toEuc.toContinuousLinearMap := by
    have h := (hdiff Z ⟨z, hz, rfl⟩).hasFDerivAt.comp z toEuc.hasFDerivAt
    have hcomp : (u ∘ (toEuc : Vec d → EuclideanSpace ℝ (Fin d))) = w := comp_toEuc_symm_toEuc w
    have he := h.fderiv
    change fderiv ℝ (u ∘ (toEuc : Vec d → EuclideanSpace ℝ (Fin d))) z = _ at he
    rw [hcomp] at he
    exact he
  have haff (x : Vec d) : affineEval c ξ x = w z + L (toEuc x - Z) := by
    have hs : vecDot ξ (x - z) = L (toEuc x - Z) := by
      rw [← slopeCLM_apply, show slopeCLM ξ = fderiv ℝ w z from slopeCLM_gradField w z,
        hwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]
    dsimp only [c]
    rw [affineEval, ← hs, Algsuperdiff.Section4.Provider.ExcessDecay.vecDot_sub_right]
    ring
  have hafmem : MemLp (affineEval c ξ) 2 (volume.restrict D) := by
    refine MemLp.of_bound (continuous_affineEval c ξ).aestronglyMeasurable
      (|w z| + ‖L‖ * (K * l)) ?_
    filter_upwards [ae_restrict_mem hDopen.measurableSet] with x hx
    rw [Real.norm_eq_abs, haff]
    have hL := (L.le_opNorm (toEuc x - Z)).trans (mul_le_mul_of_nonneg_left (hdist x hx) (norm_nonneg _))
    rw [Real.norm_eq_abs] at hL
    exact (abs_add_le _ _).trans (add_le_add_right hL _)
  have hexc : affineExcessRaw D w ≤ H * (K * l) ^ 2 := by
    refine (affineExcessRaw_le_affineDistOn D w c ξ).trans ?_
    apply normalizedL2On_le_of_abs_le hDopen.measurableSet hDreal hDfin (by positivity)
      (hwD.sub hafmem).integrable_sq
    intro x hx
    change |w x - affineEval c ξ x| ≤ _
    rw [haff]
    exact hrem x hx
  change (3 : ℝ) ^ (-a) * normalizedL2On D (fun x ↦ w x - volumeAverage D w) +
    (3 : ℝ) ^ (j - a) * affineExcessScaled a D w ≤ C * (G + (3 : ℝ) ^ j * H) ∧
    G + (3 : ℝ) ^ j * H ≤ C * (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) w
  have hpow : (3 : ℝ) ^ (j - a) = (3 : ℝ) ^ j / l := zpow_sub₀ (by norm_num) _ _
  rw [affineExcessScaled, zpow_neg, hpow]
  constructor
  · calc
      _ ≤ l⁻¹ * (G * (K * l)) + ((3 : ℝ) ^ j / l) * (l⁻¹ * (H * (K * l) ^ 2)) := by
        gcongr
      _ = K * G + K ^ 2 * ((3 : ℝ) ^ j * H) := by field_simp
      _ ≤ C * (G + (3 : ℝ) ^ j * H) := by
        rw [mul_add]
        gcongr <;> dsimp [C] <;> linarith [sq_nonneg K]
  · have hJ : (0 : ℝ) < 3 ^ j := by positivity
    calc
      _ ≤ B₁ * (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) w +
          (3 : ℝ) ^ j * (B₂ * ((3 : ℝ) ^ (-j)) ^ 2 * normalizedL2On (cube y j) w) :=
        add_le_add hGupper (mul_le_mul_of_nonneg_left hHupper hJ.le)
      _ = (B₁ + B₂) * (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) w := by
        rw [zpow_neg]
        field_simp
      _ ≤ _ := by
        have := normalizedL2On_nonneg (cube y j) w
        gcongr
        dsimp [C]
        linarith [sq_nonneg K]

end AZCondensed.Prelim
