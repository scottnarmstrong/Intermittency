module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Ext.IncUpper.Increment
import ScalarMultifractal.Forced.Increments.Cubes

/-!
# Increments with a window at one scale

`sections/14-forced.tex:108-112`: Lemma 11.6 of *The intermittent field*, rescaled from `□_0` to
`□_M` and with a window `χ` supported in `□_{M-2}`. The right side depends neither on the direction
nor, up to the factor `r`, on the radius; its expectation gives the bound (e.fo.annealed).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- A window `|χ| ≤ B` supported in a cube, against a nonnegative continuous function. -/
theorem integral_window_mul_le {χ : Vec d → ℝ} (hχ : Continuous χ) {k : ℤ}
    (hk : tsupport χ ⊆ cube 0 k) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {F : Vec d → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) :
    ∫ x, χ x * F x ≤ B * ∫ x in cube 0 k, F x := by
  rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
    cube 0 k) fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hk h), zero_mul]]
  exact setIntegral_mono (integrableOn_cube (hχ.mul hF))
    (integrableOn_cube (continuous_const.mul hF)) fun x ↦
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB x)) (hF0 x)

/-- **The increments with a window at one scale** (`sections/14-forced.tex:108-112`). -/
theorem exists_window_increment_le_tsum (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Vec d → ℝ}, Continuous u → ∀ {χ : Vec d → ℝ}, Continuous χ →
      ∀ {B : ℝ}, (∀ x, |χ x| ≤ B) → ∀ M : ℤ, tsupport χ ⊆ cube 0 (M - 2) → ∀ N : ℤ, 4 ≤ N →
      ∀ r : ℝ, (3 : ℝ) ^ (M - N - 1) ≤ r → r < (3 : ℝ) ^ (M - N) → ∀ v : Vec d, vecNorm v = 1 →
        ∀ p : ℝ, 2 ≤ p →
        ENNReal.ofReal (∫ x, χ x * |u (x + r • v) - u x| ^ p) ≤
          ENNReal.ofReal B * volume (cube (0 : Vec d) (M - 2)) * (ENNReal.ofReal (C * r) * ∑' s : ℕ,
            ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ))) *
              ENNReal.ofReal (cellAvg (cellIndex d (M - N - s) (M - 1)) fun y ↦
                vecNorm (cubeFaceGrad (latticePt (M - N - s) y) (M - N - s) u) ^ p) ^ (1 / p)) ^
                  p := by
  obtain ⟨C, hC, H⟩ := increment_le_faceGrad_lib d hd
  refine ⟨C, hC, fun {u} hu {χ} hχ {B} hB M hk N hN r hr hr' v hv p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ M := zpow_pos (by norm_num) _
  have hr0 : 0 < r := (zpow_pos (by norm_num) _).trans_le hr
  have e (j : ℤ) : (3 : ℝ) ^ M * (3 : ℝ) ^ j = (3 : ℝ) ^ (M + j) :=
    (zpow_add₀ (by norm_num) _ _).symm
  have h := H (fun x ↦ u (0 + (3 : ℝ) ^ M • x)) (show Continuous fun x ↦ u (0 + (3 : ℝ) ^ M • x) by
    fun_prop).continuousOn N hN (((3 : ℝ) ^ M)⁻¹ * r)
    (by rw [le_inv_mul_iff₀ h3, e]; convert hr using 2; ring)
    (by rw [inv_mul_lt_iff₀ h3, e]; exact hr') v hv p hp
  rw [volumeAverage_increment_affine] at h
  set Q := cube (0 : Vec d) (M - 2) with hQ
  set J := ∫ x in Q, |u (x + r • v) - u x| ^ p with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x ↦ by positivity
  have hV0 := (volume_cube_pos (0 : Vec d) (M - 2)).ne'
  have hVt := (volume_cube_lt_top (0 : Vec d) (M - 2)).ne
  have hterm (s : ℕ) : ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ)) *
      (cellAvg (cellIndex d (-N - s) (-1)) fun y ↦
        vecNorm (cubeFaceGrad (latticePt (-N - s) y) (-N - s)
        fun x ↦ u (0 + (3 : ℝ) ^ M • x)) ^ p) ^ (1 / p)) =
      ENNReal.ofReal ((3 : ℝ) ^ M) * (ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ))) *
        ENNReal.ofReal (cellAvg (cellIndex d (M - N - s) (M - 1)) fun y ↦
          vecNorm (cubeFaceGrad (latticePt (M - N - s) y) (M - N - s) u) ^ p) ^ (1 / p)) := by
    rw [cellAvg_faceGrad_affine, show -N - (s : ℤ) + M = M - N - s by ring, show -1 + M =
      M - 1 by ring]
    simp only [zero_add]
    have hA : 0 ≤ cellAvg (cellIndex d (M - N - s) (M - 1)) fun y ↦
        vecNorm (cubeFaceGrad (latticePt (M - N - s) y) (M - N - s) u) ^ p :=
      div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
    rw [Real.mul_rpow (by positivity) hA, ← Real.rpow_mul h3.le, mul_one_div_cancel hp0.ne',
      Real.rpow_one,
      mul_left_comm, ENNReal.ofReal_mul h3.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hA (by positivity)]
  simp only [hterm] at h
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show C * (((3 : ℝ) ^ M)⁻¹ * r) * (3 : ℝ) ^ M = C * r by field_simp] at h
  have hp' := ENNReal.rpow_le_rpow h hp0.le
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV0 hVt), ENNReal.ofReal_toReal hVt,
    ENNReal.mul_le_iff_le_inv (ENNReal.inv_ne_zero.2 hVt) (ENNReal.inv_ne_top.2 hV0),
      inv_inv] at hp'
  refine (ENNReal.ofReal_le_ofReal (integral_window_mul_le hχ hk hB ((show Continuous fun x ↦
    |u (x + r • v) - u x| by fun_prop).rpow_const fun _ ↦ Or.inr hp0.le) fun x ↦ by
      positivity)).trans ?_
  rw [ENNReal.ofReal_mul hB0, mul_assoc]
  exact mul_le_mul' le_rfl hp'

end ScalarMultifractal.Forced
