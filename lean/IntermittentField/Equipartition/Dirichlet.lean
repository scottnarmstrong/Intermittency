module

public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Frozen.vecDot_energyTensor
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.B12.FreshAverage
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.Prelim.Pullback.Measurable

/-! Spatial averages of the affine Dirichlet solution and its energy. -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem equi_dirichlet_grad_ae [NeZero d] (M : ABKModel d) (m : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) :
    let U := cube (0 : Vec d) m
    let a := coeffField M.nu m ω
    let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
    let G := solutionGrad U (cube_isDomain 0 m) a ha e 0
    ∃ w : H10Function U, G =ᵐ[volume.restrict U] fun x ↦ e + w.toH1Function.grad x := by
  intro U a ha G
  let z := solutionZeroTrace U (cube_isDomain 0 m) a ha e 0
  obtain ⟨w, _, hw⟩ := ZeroTraceSobolev.exists_h10Function (compare_cube_domain 0 m).1 z
  refine ⟨w, ?_⟩
  filter_upwards [w.toH1Function.coeFn_gradToHilbertVectorL2,
    coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z)] with x hwx hzx
  change e + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x = _
  rw [hzx, ← hw, hwx]
  rfl

/-- The average gradient on the full cube is the prescribed affine slope. -/
theorem equi_dirichlet_grad_mean (M : ABKModel d) (m : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) :
    haveI := neZero_of_model M
    volumeAverageVec (cube 0 m)
      (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0) = e := by
  let := neZero_of_model M
  let U := cube (0 : Vec d) m
  have hins : IsFiniteMeasure (volumeMeasureOn U) := (compare_cube_domain 0 m).1.isFiniteMeasure_restrict_volume
  obtain ⟨w, hw⟩ := equi_dirichlet_grad_ae M m ω e
  have hz := IsPotentialZeroTraceOn.integral_eq_zero w.isPotentialZeroTraceOn
  ext i
  have hzi : (∫ x in U, w.toH1Function.grad x i) = 0 := congrFun hz i
  change volumeAverage U (fun x ↦ (solutionGrad U (cube_isDomain 0 m) _ _ e 0 x) i) = e i
  simp only [volumeAverage]
  rw [integral_congr_ae (hw.mono fun x hx ↦ congrFun hx i)]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((w.toH1Function.grad_memL2 i).integrable (by norm_num)),
    hzi, add_zero, integral_const, smul_eq_mul, measureReal_def]
  have hvol : 0 < (volume U).toReal := ENNReal.toReal_pos (volume_cube_pos 0 m).ne'
    (volume_cube_lt_top 0 m).ne
  rw [Measure.restrict_apply_univ, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]

/-- On a tiling of any centred cube inside the Dirichlet cube, the mean energy is preserved. -/
theorem equi_cellAvg_energyTensor (M : ABKModel d) (m k n : ℤ)
    (hk : k ≤ m) (hn : n ≤ k) (ω : ℤ → ShellField d) (e : Vec d) :
    cellAvg (cellIndex d n k) (fun y ↦
      vecDot e (matVecMul (energyTensor M m (cube (latticePt n y) n) ω) e)) =
      vecDot e (matVecMul (energyTensor M m (cube 0 k) ω) e) := by
  let := neZero_of_model M
  let I := cellIndex d n k
  let : Fintype I := (finite_cellIndex d n k).fintype
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  let G := solutionGrad U (cube_isDomain 0 m) a ha e 0
  have hkU : cube (0 : Vec d) k ⊆ U := compare_cube_mono 0 hk
  have hQ (y : I) : cube (latticePt n y) n ⊆ cube (0 : Vec d) k := by
    simpa only [zero_add, latticePt] using (cube_cellPartition hn (0 : Vec d)).2.1 y.1 y.2
  obtain ⟨F, _, hFg, _, _⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
    (cube_isDomain 0 m) a ha e
  have hG : MemVectorL2 U G := F.grad_memVectorL2.ae_eq hFg
  have hF : IntegrableOn (fun x ↦ M.nu * vecNormSq (G x)) U :=
    (compare_integrable_vecNormSq hG).const_mul M.nu
  have htile := volumeAverage_cube_eq_cellAvg hn (0 : Vec d) (hF.mono_set hkU)
  simp only [zero_add] at htile
  rw [vecDot_energyTensor M m 0 k hkU ω e, htile]
  simp_rw [fun y : I ↦ vecDot_energyTensor M m _ n ((hQ y).trans hkU) ω e]
  simp only [cellAvg, finsum_eq_sum_of_fintype, latticePt]
  rw [← Finset.mul_sum, mul_div_assoc]

end IntermittentField
