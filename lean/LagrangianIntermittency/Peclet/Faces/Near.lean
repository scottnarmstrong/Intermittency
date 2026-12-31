module

public import LagrangianIntermittency.Peclet.Faces.Def
public import LagrangianIntermittency.Peclet.Faces.Cell
import LagrangianIntermittency.Peclet.Faces.Pathwise
import LagrangianIntermittency.Process.Martingale.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Exponents.Dimension.Sphere

/-! # The upper bound for `m < n + k_b + 6` (`sections/05-peclet.tex:125`)

The maximum principle gives `|u_m[ξ]| ≤ ½ √d 3^m` on `□_m`, so the increment across a cell is at most
`3^{-n} √d 3^m` for every sample: `E ≤ (√d 3^{m-n})^p`. -/

public section

open MeasureTheory Set Metric Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- **The upper bound for `m < n + k_b + 6`**. -/
theorem lifaces_near (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) (i : Fin d) {p : ℝ} (hp : 0 ≤ p) :
    lifacesE M n m p i ≤ ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ (m - n)) ^ p) := by
  have hN := neZero_of_model M
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_sphereProb hd
  set K := Real.sqrt d * (3 : ℝ) ^ (m - n)
  have hK : 0 ≤ K := by positivity
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hpt : ∀ (ω : ℤ → ShellField d) (ξ : Vec d), vecNorm ξ = 1 → ∀ z ∈ cellIndex d n (m - 2),
      ∫ t in cube (0 : Vec d) 0, |(3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ^ p ≤
      K ^ p := fun ω ξ hξ z hz ↦ by
    refine lifaces_setIntegral_le (lifaces_incr_continuous M m n z ξ ω i) hp fun t ht ↦ ?_
    have hmem : ∀ s : ℝ, |s| = 1 / 2 → latticePt n z + (3 : ℝ) ^ n • Function.update t i s ∈
        cube (0 : Vec d) m := fun s hs ↦ by
      refine (liface_closedBall_subset hnm hz).trans (compare_cube_mono 0 (by omega)) ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact lifaces_norm_le ht i hs
    have hx := hmem (-1 / 2) (by norm_num)
    have hx' : latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) +
        (3 : ℝ) ^ n • Pi.single i 1 ∈ cube (0 : Vec d) m := by
      have := hmem (1 / 2) (by norm_num)
      convert this using 1
      ext k
      by_cases hk : k = i
      · subst hk; simp; ring
      · simp [hk]
    have e := Process.ljmartA_abs_continuousSolution_le M m ξ ω (subset_closure hx)
    have e' := Process.ljmartA_abs_continuousSolution_le M m ξ ω (subset_closure hx')
    rw [hξ, mul_one] at e e'
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) (-n))]
    calc _ ≤ (3 : ℝ) ^ (-n) * (Real.sqrt d / 2 * (3 : ℝ) ^ m + Real.sqrt d / 2 * (3 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _ |>.trans (add_le_add e' e))
            (zpow_pos (by norm_num : (0 : ℝ) < 3) (-n)).le
      _ = K := by
        simp only [K]
        rw [show m - n = m + -n by ring, zpow_add₀ (by norm_num)]; ring
  unfold lifacesE
  calc _ ≤ ∫⁻ ω, (∫⁻ _ξ, ENNReal.ofReal (K ^ p) ∂sphereProb d) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ lintegral_mono_ae ?_
        have hS : ∀ᵐ ξ : USphere d ∂sphereProb d, vecNorm (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) = 1 :=
          Filter.Eventually.of_forall fun ξ ↦ by simp [vecNorm]
        filter_upwards [hS] with ξ hξ
        refine ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity) fun y ↦ hpt ω _ hξ y.1 y.2)
    _ = _ := by simp

end LagrangianIntermittency
