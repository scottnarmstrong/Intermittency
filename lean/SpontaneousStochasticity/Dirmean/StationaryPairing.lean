module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.MeasurableSlice
import SpontaneousStochasticity.Dirmean.StationaryAverage
import SpontaneousStochasticity.Dirmean.MixedMean
import SpontaneousStochasticity.Dirmean.BumpAverage
import SpontaneousStochasticity.Dirmean.PatchTest
import Mathlib.MeasureTheory.Function.Holder

/-! # The expected stationary pairing on the Dirichlet cell -/

public section

namespace SpontaneousStochasticity.Dirmean

open Grad Diffstat Homogenization MeasureTheory Interfaces.Dirmean
open scoped ENNReal InnerProductSpace

/-- The spatial realization of the affine-plus-corrector gradient gives
a measurable L² class on the whole cell. -/
theorem exists_dirichlet_stationary_gradient_class {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Q : Set (Vec d)) [IsFiniteMeasure (volumeMeasureOn Q)] (e : Vec d) (F : ShellGradientL2 P) :
    ∃ G : ShellSequence d → HilbertVectorL2 Q, Measurable G ∧
      ∀ᵐ ω ∂P.toMeasure, (G ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q]
        hilbertifyVecField (fun x => e + (shellRealization F ω x).toVec) := by
  let f (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hm : StronglyMeasurable f := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  obtain ⟨G, hG, hGe⟩ :=
    exists_dirichlet_measurable_l2_slice (η := volumeMeasureOn Q) (measurable_shellRealization hm.measurable)
  refine ⟨G, hG, ?_⟩
  have hf : MemLp f 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  filter_upwards [ae_memLp_two_shellRealization hP hm.measurable hf (volumeMeasureOn Q)] with ω hω
  rw [hGe ω hω]
  refine hω.coeFn_toLp.trans (Filter.Eventually.of_forall fun x => ?_)
  change HilbertVec.ofVec e + shellRealization F ω x = HilbertVec.ofVec (e + (shellRealization F ω x).toVec)
  exact ((HilbertVec.continuousLinearEquivVec d).symm.map_add e _).symm.trans
    ((congrArg (fun y => HilbertVec.ofVec (e + y))
      ((HilbertVec.continuousLinearEquivVec d).apply_symm_apply _)).trans (by rfl))

/-- The stationary spatial pairing has the derivative mean of the source
formula, including the cell-weight average. -/
theorem dirichlet_stationary_pairing_average {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (e e' : Vec d) (he : vecNormSq e = 1) (he' : vecNormSq e' = 1)
    {ψ : Vec d → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : isDirichletCellBump j C ψ) :
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ j)
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e'
    let He := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    let f := fun ω => ν.1 * volumeAverage U
      (fun x => ψ x * vecDot (e + (shellRealization F ω x).toVec) (e' + (shellRealization H ω x).toVec))
    Integrable f P.toMeasure ∧
    (∫ ω, f ω ∂P.toMeasure) =
      (3 : ℝ) ^ (-(d : ℤ)) * vecDot e e' * ν.1 *
        ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + He ω⟫_ℝ ∂P.toMeasure := by
  intro U hκ F H He f
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ j)).isFiniteMeasure_restrict_volume
  let g (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let h (ω : ShellSequence d) := HilbertVec.ofVec e' + H ω
  let t (ω : ShellSequence d) := ⟪g ω, h ω⟫_ℝ
  have hg : StronglyMeasurable g := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hh : StronglyMeasurable h := stronglyMeasurable_const.add (Lp.stronglyMeasurable H)
  have ht : Integrable t P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1
      ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F))
      ((memLp_const (HilbertVec.ofVec e')).add (Lp.memLp H)))
  have ht' : Measurable t := (hg.inner hh).measurable
  have heq : f = fun ω => ν.1 * volumeAverage U (fun x => ψ x * shellRealization t ω x) := by
    funext ω
    apply congrArg (fun h => ν.1 * volumeAverage U h)
    funext x
    congr 1
    rw [show shellRealization t ω x = ⟪shellRealization g ω x, shellRealization h ω x⟫_ℝ from rfl,
      HilbertVec.inner_def]
    rfl
  have ⟨hi, hI⟩ := dirichlet_stationary_weighted_average hP U ht' ht hψ.1.continuous.measurable
    (fun x => (dirichlet_bump_pointwise hC hψ x).1)
  have hmean := dirichlet_stationary_mixed_mean hP m ν e e' he he'
  change (∫ ω, t ω ∂P.toMeasure) = _ at hmean
  rw [heq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hI, hmean, dirichlet_cell_bump_average hψ]
  ring

end SpontaneousStochasticity.Dirmean
