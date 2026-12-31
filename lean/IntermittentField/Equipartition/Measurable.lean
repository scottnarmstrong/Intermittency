module

public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Frozen.vecDot_energyTensor
import AnomalousScaling.Block.Defect3.EnergyMeasurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable

/-! Measurability of the directional energy on a subcube. -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

/-- The dissipated energy is measurable through the canonical Hilbert-space gradient. -/
theorem equi_measurable_energyTensor {d : ℕ} (M : ABKModel d) (m l : ℤ)
    (x e : Vec d) (hQ : cube x l ⊆ cube 0 m) :
    Measurable fun ω ↦ vecDot e (matVecMul (energyTensor M m (cube x l) ω) e) := by
  let := neZero_of_model M
  let U := cube (0 : Vec d) m
  let a (ω : ℤ → ShellField d) : CoeffField d := coeffField M.nu m ω
  let ha (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  let w (ω : ℤ → ShellField d) := solutionZeroTrace U (cube_isDomain 0 m) (a ω) (ha ω) e 0
  let G (ω : ℤ → ShellField d) := solutionGrad U (cube_isDomain 0 m) (a ω) (ha ω) e 0
  have hw : StronglyMeasurable w := stronglyMeasurable_solutionZeroTrace M.nu_pos (cube_isDomain 0 m)
    (fun ω i j ↦ (continuous_coeffField M.nu m ω).matrix_elem i j) (coeffField_add_swap M.nu m)
    (fun z _ i j ↦ (measurable_apply_entry z i j).comp (measurable_coeffField M.nu m)) ha e 0
  let : IsFiniteMeasure (volumeMeasureOn U) := (compare_cube_domain 0 m).1.isFiniteMeasure_restrict_volume
  let v : HilbertVectorL2 U := (memLp_const (hilbertifyVecField (fun _ : Vec d ↦ e) 0)).toLp _
  let g (ω : ℤ → ShellField d) := v + ZeroTraceSobolev.gradient (w ω)
  have hg : StronglyMeasurable g := stronglyMeasurable_const.add
    ((ZeroTraceSobolev.gradient (U := U)).continuous.comp_stronglyMeasurable hw)
  have hG (ω : ℤ → ShellField d) : g ω =ᵐ[volume.restrict U] hilbertifyVecField (G ω) := by
    have hv : v =ᵐ[volume.restrict U] fun _ ↦ hilbertifyVecField (fun _ : Vec d ↦ e) 0 :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_add v (ZeroTraceSobolev.gradient (w ω)), hv,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω))] with z h1 h2 h3
    change g ω z = hilbertifyVecField (fun p ↦ e + hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (w ω)) p) z
    rw [h1]
    change v z + (ZeroTraceSobolev.gradient (w ω)) z = _
    rw [h2]
    change HilbertVec.ofVec e + _ = HilbertVec.ofVec (e + _)
    rw [h3]
    rfl
  have hE := (Block.blk_measurable_foEnergy hQ (sigmaBar M m) M.nu hg hG).pow_const (2 : ℕ)
  convert hE using 1
  funext ω
  rw [vecDot_energyTensor M m x l hQ ω e]
  let A := volumeAverage (cube x l) fun p ↦ vecNormSq (G ω p)
  have hA : 0 ≤ A := compare_average_nonneg (fun _ ↦ vecNormSq_nonneg _)
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  simp only [FirstOrder.foEnergy, normalizedL2On, Book.Ch02.vecNorm_sq_eq_vecNormSq]
  change (sigmaBar M m)⁻¹ * (volumeAverage (cube x l) fun p ↦ M.nu * vecNormSq (G ω p)) =
    ((Real.sqrt (sigmaBar M m))⁻¹ * (Real.sqrt M.nu * Real.sqrt A)) ^ 2
  have hroot : (Real.sqrt (sigmaBar M m))⁻¹ * (Real.sqrt M.nu * Real.sqrt A) =
      Real.sqrt (M.nu * A / sigmaBar M m) := by
    rw [← Real.sqrt_mul M.nu_pos.le, Real.sqrt_div (mul_nonneg M.nu_pos.le hA)]
    exact inv_mul_eq_div _ _
  rw [hroot, Real.sq_sqrt (div_nonneg (mul_nonneg M.nu_pos.le hA) hσ.le)]
  simp only [A, volumeAverage, integral_const_mul, div_eq_inv_mul]
  ring

end IntermittentField
