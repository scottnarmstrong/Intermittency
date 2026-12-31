module

public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Shared.Subdivision
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Weighted.TransferB.Fields

/-! # Locality of the bottom count

All unmarked path cubes entering the bottom count fit in the enlarged far
cube of Step 3 (`sections/05-lower.tex:30–32`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem qilowB_unmarked_error_eq (M : ABKModel d) {ω η : ℤ → ShellField d}
    (x : Vec d) (r m : ℤ)
    (htop : Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m η) (cube x r))
    (hbase : Set.EqOn (coeffField M.nu r ω) (coeffField M.nu r η) (cube x r)) :
    pathError M.nu (sigmaBar M) ∅ 1 ω x r m =
      pathError M.nu (sigmaBar M) ∅ 1 η x r m := by
  let U := cube x r
  let H (ξ : ℤ → ShellField d) := volumeAverageMat U
    (fun z ↦ coeffField M.nu m ξ z - coeffField M.nu r ξ z)
  have hU := (cube_isDomain x r).2.1
  have hH : H ω = H η := by
    ext i j
    unfold H volumeAverageMat volumeAverage
    refine congrArg (fun t : ℝ ↦ (volume U).toReal⁻¹ * t) ?_
    exact setIntegral_congr_fun (cube_isDomain x r).1.measurableSet fun z hz ↦
      congrFun (congrFun (congrArg₂ (· - ·) (htop hz) (hbase hz)) i) j
  have hskew : matTranspose (H ω) = -H ω := by
    apply matTranspose_volumeAverageMat_of_skew (cube_isDomain x r).1.measurableSet
    intro z _
    ext i j
    change coeffField M.nu m ω z j i - coeffField M.nu r ω z j i =
      -(coeffField M.nu m ω z i j - coeffField M.nu r ω z i j)
    linarith only [coeffField_add_swap M.nu m ω z i j, coeffField_add_swap M.nu r ω z i j]
  let a : CoeffField d := fun z ↦ coeffField M.nu m ω z - H ω
  let b : CoeffField d := fun z ↦ coeffField M.nu m η z - H η
  have heq : Set.EqOn a b U := fun z hz ↦ by dsimp only [a, b]; rw [htop hz, hH]
  have hr : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hn : matTranspose (-H ω) = -(-H ω) := by
    change (-H ω).transpose = -(-H ω)
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg hskew
  have haa : IsUniformlyElliptic (rotCube (1 : Mat d) x r) a := by
    rw [compare_rotCube_one]
    simpa only [a, sub_eq_add_neg] using
      (@IsUniformlyElliptic.add_constant_skew d U _ (coeffField_isUniformlyElliptic M.nu_pos m ω hU)
        (isFiniteMeasure_restrict.2 hU.measure_lt_top.ne) _ hn)
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hr haa
  have hF' : IsFamilyOn F r (rigidPull 1 x b) := by
    refine hF.trans ?_
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet (originCube d r))] with z hz
    unfold rigidPull
    have hz' : matVecMul (1 : Mat d) (z + x) ∈ rotCube (1 : Mat d) x r := by
      exact ⟨z + x, ⟨z, hz, add_comm x z⟩, rfl⟩
    rw [compare_rotCube_one] at hz'
    rw [heq hz']
  simp only [pathError, pathCentre_empty, compare_rotCube_one]
  change homogErrorS _ _ _ _ a _ = homogErrorS _ _ _ _ b _
  rw [homogErrorS, homogErrorS, homogError_eq hF, homogError_eq hF']

/-- The enlarged far cube determines every path error in the count (B3). -/
theorem qilowB_lowCount_eq (M : ABKModel d) {ω η : ℤ → ShellField d}
    (ε₀ δcnt h : ℝ) (l : ℤ) (u : Fin d → ℤ)
    (hagree : ∀ r ≤ l + 2, Set.EqOn (coeffField M.nu r ω) (coeffField M.nu r η)
      (closure (cube (latticePt (l - 5) u) (l - 1)))) :
    lowCount M ω ε₀ δcnt h l u = lowCount M η ε₀ δcnt h l u := by
  classical
  unfold lowCount badScaleCount
  refine iSup_congr fun l₀ ↦ iSup_congr fun _ ↦ iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
  refine congrArg (fun S : Finset ℤ ↦ ENNReal.ofReal
    ((S.card : ℝ) - δcnt * (((l - 2 : ℤ) : ℝ) - l₀ + 1))) ?_
  apply Finset.filter_congr
  intro r hr
  let x : Vec d := (3 : ℝ) ^ (l₀ - 1) • fun i ↦ (z i : ℝ)
  have hle := (Finset.mem_Icc.1 hr).2
  have hsub : cube x r ⊆ cube (latticePt (l - 5) u) (l - 1) := by
    intro y hy
    rw [AnomalousScaling.Root.rootNear_mem_cube_iff] at hy ⊢
    intro i
    have hrad : (3 : ℝ) ^ r ≤ 3 ^ (l - 2) := zpow_le_zpow_right₀ (by norm_num) hle
    have hnext : (3 : ℝ) ^ (l - 1) = 3 ^ (l - 2) * 3 := by
      rw [show l - 1 = l - 2 + 1 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    have hdist := abs_sub_le (y i) (x i) (latticePt (l - 5) u i)
    rw [hnext]
    linarith only [hrad, hdist, hy i, hz i, zpow_pos (by norm_num : (0 : ℝ) < 3) (l - 2)]
  have heq := qilowB_unmarked_error_eq M x r (l + 2)
    ((hagree _ le_rfl).mono (hsub.trans subset_closure))
    ((hagree _ (by omega)).mono (hsub.trans subset_closure))
  rw [heq]

end QuenchedIntermittency
