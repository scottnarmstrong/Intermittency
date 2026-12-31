module

public import SpontaneousStochasticity.Omit.MovingTiles
public import SpontaneousStochasticity.Omit.MovingRepresentative
import SpontaneousStochasticity.Omit.BoxShift
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The spatial approximation of the remainder by its moving average -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The spatial approximation error is bounded by the root mean square
of the padded-tile oscillations. This uses all tiles with their normalized
weights and thus incurs no loss depending on their number. -/
theorem omission_tiled_potential_error {d : ℕ} (a b : ℤ) (hab : a < b)
    (u : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))))
    (v : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ b)))
    (hv : ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ b),
      v.toFun x = volumeAverage (openCube x ((3 : ℝ) ^ a)) u.toFun) :
    let Q := originCube d b
    let T := descendantsAtDepth Q (b - a).toNat
    let s := (3 : ℝ) ^ a
    let Z (R : TriadicCube d) := openCube (cubeCenter R) (3 * s)
    (3 : ℝ) ^ (-b) * normalizedL2On (openCube (0 : Vec d) ((3 : ℝ) ^ b)) (fun x => u.toFun x - v.toFun x) ≤
      Real.sqrt (4 * (3 : ℝ) ^ d) * (3 : ℝ) ^ (a - b) *
        Real.sqrt (((T.card : ℝ)⁻¹) *
          ∑ R ∈ T, ((3 : ℝ) ^ (-a) *
            normalizedL2On (Z R) (fun x => u.toFun x - volumeAverage (Z R) u.toFun)) ^ 2) := by
  intro Q T s Z
  let W := openCube (0 : Vec d) ((3 : ℝ) ^ b)
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
  let k := (b - a).toNat
  have hk : (k : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hk₀ : 0 < k := by omega
  have ha : b - (k : ℤ) = a := by omega
  have hW : W = openCubeSet Q := by
    change openCube (0 : Vec d) ((3 : ℝ) ^ b) = openCubeSet (originCube d b)
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
  have hWm : MeasurableSet W := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ b)).isOpen.measurableSet
  have hWU : W ⊆ U := Dirmean.dirichlet_openCube_mono 0 (by omega)
  have hZU (R : TriadicCube d) (hR : R ∈ T) : Z R ⊆ U := by
    have H := omission_moving_tile_padding b hk₀ hR
    have hscale : R.scale = a := (scale_eq_sub_of_mem_descendantsAtDepth hR).trans ha
    rw [hscale, zpow_add₀ (by norm_num), zpow_one, mul_comm] at H
    exact H
  have hfit (x : Vec d) (hx : x ∈ W) : openCube x s ⊆ U := by
    change x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ b) at hx
    change openCube x s ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
    rw [Classical.openCube_eq_supBall _ (by positivity)] at hx
    rw [Classical.openCube_eq_supBall _ (show 0 < s by dsimp [s]; positivity),
      Classical.openCube_eq_supBall _ (by positivity)]
    intro y hy
    rw [Metric.mem_ball] at hx hy ⊢
    have hs : s ≤ (3 : ℝ) ^ b := zpow_le_zpow_right₀ (by norm_num) hab.le
    have he : (3 : ℝ) ^ (b + 1) = ((3 : ℝ) ^ b) * 3 := by
      rw [zpow_add₀ (by norm_num), zpow_one]
    rw [he]
    have htri := dist_triangle y x (0 : Vec d)
    have hpos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
    linarith only [hx, hy, hs, htri, hpos]
  let f := u.memL2.aestronglyMeasurable.mk u.toFun
  have hfm : Measurable f := u.memL2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfe : u.toFun =ᵐ[volume.restrict U] f := u.memL2.aestronglyMeasurable.ae_eq_mk
  have he : (fun x => f x - volumeAverage (openCube x s) f) =ᵐ[volume.restrict W]
      fun x => u.toFun x - v.toFun x := by
    have H := omission_moving_error_congr hWm hWU hfe.symm s hfit
    filter_upwards [H, ae_restrict_mem hWm] with x hx hx'
    rwa [hv x hx']
  have huW : MemLp u.toFun 2 (volume.restrict W) := u.memL2.mono_measure (Measure.restrict_mono hWU le_rfl)
  have hm := (huW.sub v.memL2).ae_eq he.symm
  have hmI : IntegrableOn (fun x => (f x - volumeAverage (openCube x s) f) ^ 2) W := by
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hlocal (R : TriadicCube d) (hR : R ∈ T) :
      MemLp (fun x => f x - volumeAverage (Z R) f) 2 (volume.restrict (Z R)) := by
    let : IsFiniteMeasure (volume.restrict (Z R)) := isFiniteMeasure_restrict.mpr
      ((Classical.volume_openCube_side _ (by dsimp [s]; positivity)).trans_ne ENNReal.ofReal_ne_top)
    have hu' := u.memL2.mono_measure (Measure.restrict_mono (hZU R hR) le_rfl)
    exact (hu'.sub (memLp_const (volumeAverage (Z R) u.toFun))).ae_eq
      (omission_centered_value_congr (hfe.filter_mono (ae_mono (Measure.restrict_mono (hZU R hR) le_rfl))))
  have H := omission_moving_tiles_square b k f hfm
  dsimp only at H
  rw [ha] at H
  have hsquare := H (hW ▸ hmI) hlocal
  rw [← hW] at hsquare
  have hsc (R : TriadicCube d) (hR : R ∈ T) :
      volumeAverage (Z R) (fun x => (f x - volumeAverage (Z R) f) ^ 2) =
        volumeAverage (Z R) (fun x => (u.toFun x - volumeAverage (Z R) u.toFun) ^ 2) := by
    have hh := (omission_centered_value_congr
      (hfe.filter_mono (ae_mono (Measure.restrict_mono (hZU R hR) le_rfl)))).symm
    have H := integral_congr_ae (hh.mono fun x hx => congrArg (· ^ (2 : ℕ)) hx)
    exact congrArg (fun t : ℝ => (volume (Z R)).toReal⁻¹ * t) H
  have he' : volumeAverage W (fun x => (f x - volumeAverage (openCube x s) f) ^ 2) =
      volumeAverage W (fun x => (u.toFun x - v.toFun x) ^ 2) := by
    have H := integral_congr_ae (he.mono fun x hx => congrArg (· ^ (2 : ℕ)) hx)
    exact congrArg (fun t : ℝ => (volume W).toReal⁻¹ * t) H
  change _ ≤ (4 * (3 : ℝ) ^ d) * ((T.card : ℝ)⁻¹ * ∑ R ∈ T, _) at hsquare
  rw [he', Finset.sum_congr rfl hsc] at hsquare
  have hrw (R : TriadicCube d) :
      ((3 : ℝ) ^ (-a) * normalizedL2On (Z R) (fun x => u.toFun x - volumeAverage (Z R) u.toFun)) ^ 2 =
        ((3 : ℝ) ^ (-a)) ^ 2 * volumeAverage (Z R) (fun x => (u.toFun x - volumeAverage (Z R) u.toFun) ^ 2) := by
    rw [mul_pow, normalizedL2On, Real.sq_sqrt]
    unfold volumeAverage
    positivity
  simp_rw [hrw, ← Finset.mul_sum]
  have hA : 0 ≤ (T.card : ℝ)⁻¹ *
      ∑ R ∈ T, volumeAverage (Z R) (fun x => (u.toFun x - volumeAverage (Z R) u.toFun) ^ 2) := by
    unfold volumeAverage
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => sq_nonneg _))
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsquare)
    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-b))
  refine hs.trans_eq ?_
  rw [show (T.card : ℝ)⁻¹ * (((3 : ℝ) ^ (-a)) ^ 2 *
        ∑ R ∈ T, volumeAverage (Z R) (fun x => (u.toFun x - volumeAverage (Z R) u.toFun) ^ 2)) =
      (((3 : ℝ) ^ (-a)) ^ 2) * ((T.card : ℝ)⁻¹ *
        ∑ R ∈ T, volumeAverage (Z R) (fun x => (u.toFun x - volumeAverage (Z R) u.toFun) ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zpow_nonneg (by norm_num) _),
    Real.sqrt_mul (by positivity : 0 ≤ 4 * (3 : ℝ) ^ d), zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    zpow_neg, zpow_neg, div_eq_mul_inv]
  calc
    _ = _ := by
      field_simp [show ((3 : ℝ) ^ a) ≠ 0 by positivity]

end SpontaneousStochasticity.Omit
