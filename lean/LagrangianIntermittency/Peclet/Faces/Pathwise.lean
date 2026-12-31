module

public import LagrangianIntermittency.Peclet.Faces.Cell
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Block.Remainders.Columns
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.continuousSolution_eq

/-! # The increment across a cell from the Hölder estimate (`sections/05-peclet.tex:121-123`)

If `v` represents `u_m[ξ]` on `y + □_{n+2}` with the Hölder bound of (e.pe.holder) at `α = 1/2`,
`j = n + 3`, then the continuous representative satisfies, for `x, x + 3^n eᵢ ∈ closure (y + □_n)`,
`|3^{-n}(u(x + 3^n eᵢ) - u(x))| ≤ 3^{3/2} C_reg 3^{X/4} M_{n+3}`. -/

public section

open MeasureTheory Set Metric Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `u_m[ξ]` agrees a.e. on `□_m` with AZ's `solutionFun`. -/
theorem lifaces_cs_ae [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    continuousSolution M m ξ ω =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 := by
  obtain ⟨u₀, hu₀⟩ := (existsUnique_isContinuousRep_cube M m 0 m ξ ω).exists
  rw [continuousSolution_eq M hu₀]
  exact hu₀.2.2

private theorem lifaces_arith {n : ℤ} {Creg osc X : ℝ} :
    (3 : ℝ) ^ (-n) * (Creg * (3 : ℝ) ^ ((1 - 1 / 2) * X / 2) *
      ((3 : ℝ) ^ ((1 - 1 / 2) * ((n + 3 : ℤ) : ℝ)) * osc) * ((3 : ℝ) ^ n) ^ (1 / 2 : ℝ)) =
      Creg * (3 : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (X / 4) * osc := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have e : (3 : ℝ) ^ (-n) * (3 : ℝ) ^ ((1 - 1 / 2) * ((n + 3 : ℤ) : ℝ)) * ((3 : ℝ) ^ n) ^ (1 / 2 : ℝ) =
      (3 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_intCast 3 n, ← Real.rpow_intCast 3 (-n), ← Real.rpow_mul h3.le,
      ← Real.rpow_add h3, ← Real.rpow_add h3]
    congr 1; push_cast; ring
  have e2 : (3 : ℝ) ^ ((1 - 1 / 2) * X / 2) = (3 : ℝ) ^ (X / 4) := by congr 1; ring
  rw [e2]
  calc _ = Creg * (3 : ℝ) ^ (X / 4) * osc * ((3 : ℝ) ^ (-n) * (3 : ℝ) ^ ((1 - 1 / 2) * ((n + 3 : ℤ) : ℝ)) *
        ((3 : ℝ) ^ n) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [e]; ring

/-- **The increment across a cell** from a Hölder representative on `y + □_{n+2}`. -/
theorem lifaces_increment_le [NeZero d] (M : ABKModel d) {m n : ℤ} {z : Fin d → ℤ}
    (hsub : cube (latticePt n z) (n + 3) ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d)
    (i : Fin d) {Creg X : ℝ} {v : Vec d → ℝ}
    (hvc : ContinuousOn v (cube (latticePt n z) (n + 3 - 1)))
    (hvu : v =ᵐ[volume.restrict (cube (latticePt n z) (n + 3 - 1))]
      TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)
    (hv : ∀ x ∈ cube (latticePt n z) (n + 3 - 1), ∀ w ∈ cube (latticePt n z) (n + 3 - 1),
      |v x - v w| ≤ Creg * (3 : ℝ) ^ ((1 - 1 / 2) * X / 2) *
        ((3 : ℝ) ^ ((1 - 1 / 2) * ((n + 3 : ℤ) : ℝ)) * chainOscillation M m ξ n z (n + 3) ω) *
          vecNorm (x - w) ^ (1 / 2 : ℝ))
    {t : Vec d} (ht : t ∈ cube (0 : Vec d) 0) :
    |(3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ≤
      Creg * (3 : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (X / 4) * chainOscillation M m ξ n z (n + 3) ω := by
  set P := latticePt n z with hP
  set U := cube P (n + 3 - 1) with hU
  have hUo : IsOpen U := (cube_isDomain P (n + 3 - 1)).1
  have hUm : U ⊆ cube (0 : Vec d) m := (compare_cube_mono P (by omega)).trans hsub
  have heq : EqOn (continuousSolution M m ξ ω) v U := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hUo (lifaces_continuous M m ξ ω).continuousOn hvc
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hUm (lifaces_cs_ae M m ξ ω))
      hvu.symm
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hmem : ∀ s : ℝ, |s| = 1 / 2 → P + (3 : ℝ) ^ n • Function.update t i s ∈ U := fun s hs ↦ by
    rw [hU, mem_cube_iff_norm_sub_lt, add_sub_cancel_left]
    have h9 : (3 : ℝ) ^ (n + 3 - 1) = 9 * (3 : ℝ) ^ n := by
      rw [show n + 3 - 1 = n + 2 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [h9]
    nlinarith [lifaces_norm_le (n := n) ht i hs]
  have hx := hmem (-1 / 2) (by norm_num)
  have hx' : P + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1 ∈ U := by
    have := hmem (1 / 2) (by norm_num)
    convert this using 1
    ext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  rw [heq hx, heq hx']
  have hd : vecNorm (P + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1 -
      (P + (3 : ℝ) ^ n • Function.update t i (-1 / 2))) = (3 : ℝ) ^ n := by
    rw [add_sub_cancel_left]
    have : vecNorm ((3 : ℝ) ^ n • (Pi.single i 1 : Vec d)) = |(3 : ℝ) ^ n| * vecNorm (Pi.single i 1) := by
      simp [vecNorm, norm_smul]
    rw [this, bkrem_vecNorm_single, abs_of_pos h3, mul_one]
  have h := hv _ hx' _ hx
  rw [hd] at h
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) (-n)), ← lifaces_arith]
  exact mul_le_mul_of_nonneg_left h (zpow_pos (by norm_num : (0 : ℝ) < 3) (-n)).le

end LagrangianIntermittency
