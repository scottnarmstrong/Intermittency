module

public import SpontaneousStochasticity.Reinsert.Close.HolderPatch
public import SpontaneousStochasticity.Classical.CampanatoAverages
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Algsuperdiff.Section5.Support.SolutionScaling

/-! # Compatibility of centered potentials from different windows -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Algsuperdiff.Section4.Support

/-- Subtracting the average removes the choice of additive constant in a
local potential. -/
theorem reinsertion_centered_values_ae_eq {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v u : H1Function U)
    (hg : v.grad =ᵐ[volumeMeasureOn U] u.grad)
    (hvU : (volume U).toReal ≠ 0) :
    (fun x => v x - volumeAverage U v.toFun) =ᵐ[volumeMeasureOn U]
      fun x => u x - volumeAverage U u.toFun := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let b := integralAverage U (v - u : H1Function U).toFun
  have he := reinsertion_equal_gradient_offset hU v u hg
  have hint : IntegrableOn v.toFun U := v.memL2.integrable (by norm_num)
  have hc : IntegrableOn (fun _ : Vec d => b) U := integrable_const _
  have hb : volumeAverage U v.toFun - b = volumeAverage U u.toFun := by
    rw [← volumeAverage_const hvU (c := b), ← volumeAverage_sub hint hc]
    unfold volumeAverage
    apply congrArg ((volume U).toReal⁻¹ * ·)
    exact integral_congr_ae he
  filter_upwards [he] with x hx
  change v x - b = u x at hx
  linarith only [hx, hb]

/-- At continuous representatives the centered potentials agree
pointwise on the open observation cube. -/
theorem reinsertion_centered_values_eqOn {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v u : H1Function U)
    (hg : v.grad =ᵐ[volumeMeasureOn U] u.grad) (hvU : (volume U).toReal ≠ 0)
    (hv : ContinuousOn v.toFun U) (hu : ContinuousOn u.toFun U) :
    Set.EqOn (fun x => v x - volumeAverage U v.toFun)
      (fun x => u x - volumeAverage U u.toFun) U :=
  Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn hU.isOpen
    (reinsertion_centered_values_ae_eq hU v u hg hvU)
    (hv.sub continuousOn_const) (hu.sub continuousOn_const)

/-- The normalized oscillation depends only on the gradient of the
potential on its observation cube. -/
theorem reinsertion_centered_oscillation_eq {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v u : H1Function U)
    (hg : v.grad =ᵐ[volumeMeasureOn U] u.grad) (hvU : (volume U).toReal ≠ 0) :
    Classical.normalizedCubeOscillation U v.toFun = Classical.normalizedCubeOscillation U u.toFun := by
  unfold Classical.normalizedCubeOscillation normalizedL2On volumeAverage
  have h := (reinsertion_centered_values_ae_eq hU v u hg hvU).fun_comp (fun a : ℝ => a ^ 2)
  exact congrArg (fun t : ℝ => Real.sqrt ((volume U).toReal⁻¹ * t)) (integral_congr_ae h)

end SpontaneousStochasticity.Reinsert
