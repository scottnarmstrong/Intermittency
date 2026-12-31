module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Weighted.Basic.Homogeneity

/-!
# Measurable affine solution classes for the block

The affine correction in AZ Step 1 is represented in CoarseGraining's
zero-trace space. Its value and gradient are measurable as `L²` classes.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support

namespace AnomalousScaling.Block

/-- A representative of the affine correction, with the measurable canonical
value and gradient classes and the weak equation on the full cube. -/
theorem blk_exists_measurable_affine_correction {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (x : Vec d) (m : ℤ) (ξ : Vec d) :
    let V := cube x m
    let a : (ℤ → ShellField d) → CoeffField d := fun ω ↦ coeffField ν m ω
    let w := fun ω ↦ solutionZeroTrace V (cube_isDomain x m) (a ω)
      (coeffField_isUniformlyElliptic hν m ω (cube_isDomain x m).2.1) ξ 0
    ∃ ℓ : H1Function V, (∀ z, ℓ.toFun z = vecDot ξ z) ∧ (∀ z, ℓ.grad z = ξ) ∧
      ∃ f : (ℤ → ShellField d) → H10Function V,
        (∀ ω, (f ω).toH1Function.toScalarL2 = (w ω).toL2) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.toScalarL2) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.gradToHilbertVectorL2) ∧
        ∀ ω, IsDivFormWeakSolutionOn (a ω) V (ℓ + (f ω).toH1Function) 0 := by
  intro V a w
  have ha ω : IsUniformlyElliptic V (a ω) :=
    coeffField_isUniformlyElliptic hν m ω (cube_isDomain x m).2.1
  have hw : StronglyMeasurable w := stronglyMeasurable_solutionZeroTrace hν (cube_isDomain x m)
    (fun ω i j ↦ (continuous_coeffField ν m ω).matrix_elem i j) (coeffField_add_swap ν m)
    (fun z _ i j ↦ (measurable_apply_entry z i j).comp (measurable_coeffField ν m)) ha ξ 0
  have hV := (compare_cube_domain x m).1
  have : IsFiniteMeasure (volumeMeasureOn V) := hV.isBoundedDomain.isFiniteMeasure_restrict_volume
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hV.isSobolevRegularDomain ξ
  refine ⟨ℓ, fun z ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ z,
    fun z ↦ H1Function.affineOnIsSobolevRegularDomain_grad _ _ z, ?_⟩
  choose f hval hgrad using (fun ω ↦ ZeroTraceSobolev.exists_h10Function hV (w ω))
  refine ⟨f, hval, ?_, ?_, ?_⟩
  · simpa only [hval] using (ZeroTraceSobolev.toL2 (U := V)).continuous.comp_stronglyMeasurable hw
  · simpa only [hgrad] using
      (ZeroTraceSobolev.gradient (U := V)).continuous.comp_stronglyMeasurable hw
  intro ω v
  have hwk := (eq_solution_iff V (cube_isDomain x m) (a ω) (ha ω) ξ 0 (w ω)).1 rfl
    (ZeroTraceSobolev.ofH10Function v)
  have hueq : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω)) =ᵐ[volume.restrict V]
      (f ω).toH1Function.grad := by
    rw [← hgrad]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (f ω).toH1Function.gradToHilbertVectorL2,
      H1Function.coeFn_gradToHilbertVectorL2 (f ω).toH1Function] with z h1 h2
    rw [h1, h2]
    rfl
  have hveq : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v))
      =ᵐ[volume.restrict V] v.toH1Function.grad := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      H1Function.coeFn_gradToHilbertVectorL2 v.toH1Function] with z h1 h2
    rw [h1, h2]
    rfl
  calc
    _ = _ := integral_congr_ae (by
      filter_upwards [hueq, hveq] with z hz hz'
      simp only [H1Function.add_grad, ℓ, H1Function.affineOnIsSobolevRegularDomain_grad, hz, hz'])
    _ = _ := hwk
    _ = _ := congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V), hveq] with z hz hz'
      rw [hz, hz']))

end AnomalousScaling.Block
