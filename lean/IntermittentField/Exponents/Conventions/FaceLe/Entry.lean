module

public import AnomalousScaling.Frozen.Defs.cubeAverage
import AnomalousScaling.Exports.InnerCells
import AnomalousScaling.Fresh.InnerBound.Solution
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Field

/-!
# (e.ex.face), the entries of the mean gradient on an off-centre cell (08:25-29)

For a cell `c + □_n ⊆ □_m` the mean gradient `(∇F(□_m, ξ, 0; a_m))_{c + □_n}` of the solution differs from `ξ`
by at most `2 (∑ᵢ |ξᵢ|) 3^{m-n}` in every entry: the solution is `ℓ_ξ + w`, `|w| ≤ (∑|ξᵢ|) 3^m` by the maximum
principle (the symmetric part of `a_m` is `ν I`), and the faces of the cell give `|∫ ∂ᵢw| ≤ 2 M 3^{n(d-1)}`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace IntermittentField

variable {d : ℕ}

/-- The entries of the mean gradient of the solution on the cube `□_m` over a cell `c + □_n ⊆ □_m`:
`|(∇F)_{c+□_n} ξ - ξ|ᵢ ≤ 2 (∑ⱼ |ξⱼ|) 3^m / 3^n`. -/
theorem exconv_cubeAverage_sub_le [NeZero d] {ν : ℝ} (hν : 0 < ν) {n m : ℤ} (hnm : n ≤ m)
    (ω : ℤ → ShellField d) {c : Vec d}
    (hc : AnomalousScaling.cube c n ⊆ openCubeSet (originCube d m)) (ξ : Vec d) (i : Fin d) :
    |AnomalousScaling.cubeAverage hν m 0 ω (AnomalousScaling.cube c n) ξ i - ξ i| ≤
      2 * ((∑ j, |ξ j|) * (3 : ℝ) ^ m) / (3 : ℝ) ^ n := by
  have ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m ω
    (AnomalousScaling.cube_isDomain (0 : Vec d) m).2.1
  obtain ⟨w, hw, hae⟩ := AnomalousScaling.Exports.exists_innerCells_solution_ae m 0 ha ξ
  have hmax := AnomalousScaling.frInner_abs_le_ae hν
    (fun y ζ ↦ AnomalousScaling.vecDot_matVecMul_of_add_swap
      (AnomalousScaling.coeffField_add_swap ν m ω (y + 0)) ζ) hw
  have hflux := AnomalousScaling.Exports.innerCells_abs_setIntegral_grad_le hnm hc w
    (by positivity) hmax i
  have hvol : (volume (AnomalousScaling.cube c n)).toReal = ((3 : ℝ) ^ n) ^ d := by
    rw [AnomalousScaling.cube, measure_vadd]
    exact volume_openCubeSet_toReal _
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hcm : MeasurableSet (AnomalousScaling.cube c n) :=
    ((isOpen_openCubeSet _).vadd c).measurableSet
  have : IsFiniteMeasure (volume.restrict (AnomalousScaling.cube c n)) :=
    isFiniteMeasure_restrict.2 (((isBounded_openCubeSet _).vadd c).measure_lt_top.ne)
  have hint : Integrable (fun y ↦ w.toH1Function.grad y i) (volume.restrict (AnomalousScaling.cube c n)) :=
    memLp_one_iff_integrable.1 (MemLp.mono_exponent
      ((MemLp.eval w.toH1Function.grad_memVectorL2 i).mono_measure (Measure.restrict_mono hc le_rfl))
      one_le_two)
  have hrestr := ae_restrict_of_ae_restrict_of_subset hc hae
  have hG : AnomalousScaling.cubeAverage hν m 0 ω (AnomalousScaling.cube c n) ξ i =
      (volume (AnomalousScaling.cube c n)).toReal⁻¹ *
        ∫ y in AnomalousScaling.cube c n, (ξ i + w.toH1Function.grad y i) := by
    refine congrArg _ (integral_congr_ae (hrestr.mono fun y hy ↦ ?_))
    rw [add_zero] at hy
    simp only [hy, Pi.add_apply]
  have hpow : ((3 : ℝ) ^ n) ^ d = 3 ^ n * ((3 : ℝ) ^ n) ^ (d - 1) :=
    (mul_pow_sub_one (NeZero.ne d) _).symm
  rw [hG, integral_add (integrable_const _) hint, integral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply_univ, mul_add, inv_mul_cancel_left₀ (by rw [hvol]; positivity), add_sub_cancel_left,
    abs_mul, abs_of_pos (inv_pos.2 (by rw [hvol]; positivity)), hvol,
    inv_mul_eq_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ h3]
  rw [hpow]
  nlinarith [mul_le_mul_of_nonneg_right hflux h3.le]

end IntermittentField
