module

public import IntermittentField.Inviscid.Scaling.Solution
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Inviscid.Scaling.Average
import AnomalousScaling.Prelim.Pullback.Solution

/-! Exact scaling of the cell matrices `𝔹` and `𝕐` at positive viscosity, (e.inv.cells.scaling)
and the proof of the assertions in Definition 2.4 of §7.3. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh
open Homogenization MeasureTheory SpontaneousStochasticity
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The gradient of the solution at scale `m + k`, composed with the dilation, is the gradient of the
solution at scale `m` in the dilated sample. -/
private theorem ivscale_solutionGrad (M : ABKModel d) (hγ : 0 < M.gamma)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m k : ℤ)
    (ν : {v : ℝ // 0 < v}) (ξ : Vec d) :
    ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) m),
      solutionGrad (cube 0 m) (cube_isDomain 0 m)
          (coeffField (ivscale_viscosity M.gamma k ν).1 m (Shell.dilate M.gamma k ω))
          (coeffField_isUniformlyElliptic (ivscale_viscosity M.gamma k ν).2 m _
            (cube_isDomain 0 m).2.1) ξ 0 y =
        solutionGrad (cube 0 (m + k)) (cube_isDomain 0 (m + k)) (coeffField ν.1 (m + k) ω)
          (coeffField_isUniformlyElliptic ν.2 (m + k) ω (cube_isDomain 0 (m + k)).2.1)
          ξ 0 ((3 : ℝ) ^ k • y) :=
  inner_solutionGrad_dilation (zpow_pos (by norm_num) k) (zero_cube_dilation (d := d) m k)
    (isOpenBoundedConvexDomain_cube_zero m) (isOpenBoundedConvexDomain_cube_zero (m + k))
    (cube_isDomain 0 m) (cube_isDomain 0 (m + k))
    (coeffField_isUniformlyElliptic ν.2 (m + k) ω (cube_isDomain 0 (m + k)).2.1)
    (coeffField_isUniformlyElliptic (ivscale_viscosity M.gamma k ν).2 m _ (cube_isDomain 0 m).2.1)
    (fun y ↦ ivscale_coeffField M hγ hω m k ν y) ξ

/-- (e.inv.cells.scaling) at positive viscosity: `𝔹^{(m+k,ν)}_{3^k Q}(ω) = 𝔹^{(m,3^{-γk}ν)}_Q(T_kω)`
for every `Q ⊆ □_m`. -/
theorem ivscale_cubeMatrix (M : ABKModel d) (hγ : 0 < M.gamma)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m k : ℤ)
    (ν : {v : ℝ // 0 < v}) {Q : Set (Vec d)} (hQ : Q ⊆ cube (0 : Vec d) m) :
    cubeMatrix ν.2 (m + k) 0 ((3 : ℝ) ^ k • Q) ω =
      cubeMatrix (ivscale_viscosity M.gamma k ν).2 m 0 Q (Shell.dilate M.gamma k ω) := by
  have hr : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) k
  ext i j
  simp only [cubeMatrix, AnomalousScaling.cubeAverage, Matrix.of_apply, volumeAverageVec]
  rw [ivscale_volumeAverage hr]
  unfold volumeAverage
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hQ
    (ivscale_solutionGrad M hγ hω m k ν (Pi.single j 1))).mono fun x hx ↦ (congrFun hx i).symm)

/-- (e.inv.cells.scaling) for the energy tensor (§7.3, proof of the assertions of Definition 2.4):
`𝕐^{(m+k,ν)}_{3^k Q}(ω) = 𝕐^{(m,ν')}_Q(T_kω)`, `ν' = 3^{-γk}ν`, in the model with viscosity
`ν'` (the factors `3^{dm}` cancel in the normalized averages). -/
theorem ivscale_energyTensor {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hγ : 0 < γ)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m k : ℤ) {Q : Set (Vec d)}
    (hQ : Q ⊆ cube (0 : Vec d) m) :
    energyTensor M (m + k) ((3 : ℝ) ^ k • Q) ω =
      energyTensor { M with nu := (ivscale_viscosity γ k ⟨M.nu, M.nu_pos⟩).1
                            nu_pos := (ivscale_viscosity γ k ⟨M.nu, M.nu_pos⟩).2 }
        m Q (Shell.dilate γ k ω) := by
  have hr : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hratio := ivscale_molecularRatio M hM hc m k ⟨M.nu, M.nu_pos⟩
  obtain ⟨rfl, -, -⟩ := hM
  have hJ : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
      gradMatrix (ivscale_viscosity M.gamma k ⟨M.nu, M.nu_pos⟩).2 m (Shell.dilate M.gamma k ω) x =
        gradMatrix M.nu_pos (m + k) ω ((3 : ℝ) ^ k • x) := by
    filter_upwards [ae_all_iff.2 fun j : Fin d ↦
      ivscale_solutionGrad M hγ hω m k ⟨M.nu, M.nu_pos⟩ (Pi.single j 1)] with x hx
    ext i j
    exact congrFun (hx j) i
  simp only [energyTensor]
  rw [show M.nu / sigmaBar M (m + k) = _ from hratio]
  congr 1
  ext i j
  simp only [volumeAverageMat]
  rw [ivscale_volumeAverage hr]
  unfold volumeAverage
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hQ hJ).mono fun x hx ↦ by
    simp only [hx])

end IntermittentField
