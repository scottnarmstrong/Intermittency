module

public import IntermittentField.Frozen.Defs.chainOscillation
import LagrangianIntermittency.Cubes.MaxPrinciple.Bound
import IntermittentField.Dissipation.Chain.Top
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! Proof of the theorem `LagrangianIntermittency.chainOscillation_three_le`
(`sections/01-statements.tex:493`, `03-cubes.tex:78`): the weak maximum principle
`limax_abs_solutionFun_le` gives `|u_m[ξ]| ≤ ½√d 3^m` on `□_m`, and the oscillation of a bounded
function on `P = y + □_{n+3} ⊆ □_m` is at most `3^{-(n+3)}` times the bound. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem chainOscillation_three_le (M : ABKModel d) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (n m : ℤ) (hnm : n + 6 ≤ m) (y : Fin d → ℤ) (hy : y ∈ cellIndex d n (m - 2))
    (ω : ℤ → ShellField d) :
    chainOscillation M m ξ n y (n + 3) ω ≤ Real.sqrt d * (3 : ℝ) ^ (m - n - 3) := by
  have hNe := neZero_of_model M
  let x := latticePt n y
  let P := cube x (n + 3)
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let hu := cube_isDomain (0 : Vec d) m
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hu.2.1
  let F := TwoLevel.solutionFun U hu a ha ξ 0
  have hU := (compare_cube_domain (0 : Vec d) m).1
  have hx : x ∈ cube (0 : Vec d) (m - 2) := by
    rw [cube_zero_eq]
    exact hy
  have hsub : P ⊆ U :=
    (TwoLevel.chainA_cube_subset x (by omega : n + 3 ≤ m - 1)).trans
      (LocalStability.loc_far_top_subset_child hx)
  obtain ⟨u, huF, -⟩ := TwoLevel.exists_twoLevel_affine_h1 hU hu a ha ξ
  have hPF : AEMeasurable F (volume.restrict P) :=
    ((memLp_congr_ae huF).mp u.memL2 |>.mono_measure
      (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable.aemeasurable
  have hP : 0 < (volume P).toReal := by
    rw [(compare_cube_domain x (n + 3)).2.2.2]
    positivity
  have h3 : (0 : ℝ) < 3 ^ m := zpow_pos (by norm_num) m
  have hC : 0 ≤ Real.sqrt d / 2 * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ := by positivity
  change cubeOscillation P (n + 3) F ≤ _
  refine (chainPath_oscillation_le hP hPF hC
    (ae_restrict_of_ae_restrict_of_subset hsub (limax_abs_solutionFun_le M m ξ ω)) _).trans ?_
  rw [hξ, show m - n - 3 = m + -(n + 3) by ring, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have h4 : (0 : ℝ) < 3 ^ (-(n + 3)) := zpow_pos (by norm_num) _
  have h5 := Real.sqrt_nonneg (d : ℝ)
  nlinarith [mul_pos h3 h4, mul_nonneg h5 (mul_pos h3 h4).le]

end LagrangianIntermittency.Provider
