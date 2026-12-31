module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# Poincaré inequality on bounded zero-trace Sobolev domains

Zero extension to an enclosing ball gives the estimate on the (H^1_0) graph.
The estimate passes to its Hilbert completion.

Adapted from `AnomalousScaling/Model/Solution/Poincare.lean`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed.Model

variable {d : ℕ} {U : Set (Vec d)}

private theorem norm_toLp_indicator_restrict {E : Type*} [NormedAddCommGroup E]
    {V : Set (Vec d)} (hU : MeasurableSet U) (hUV : U ⊆ V) {f g : Vec d → E}
    (hg : g = U.indicator f) (hf : MemLp f 2 (volume.restrict U))
    (hfV : MemLp g 2 (volume.restrict V)) :
    ‖hfV.toLp g‖ = ‖hf.toLp f‖ := by
  rw [← coe_nnnorm, ← coe_nnnorm, Lp.nnnorm_toLp, Lp.nnnorm_toLp, hg,
    eLpNorm_indicator_eq_eLpNorm_restrict hU, Measure.restrict_restrict_of_subset hUV]

/-- On a bounded open set the zero-trace value norm is controlled by the gradient norm. -/
theorem exists_poincare_zeroTraceSobolev [NeZero d] (hU : IsOpen U)
    (hbounded : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ZeroTraceSobolev U,
      ‖ZeroTraceSobolev.toL2 u‖ ≤ C * ‖ZeroTraceSobolev.gradient u‖ := by
  obtain ⟨r, hr, hUV⟩ := hbounded.subset_ball_lt 0 (0 : Vec d)
  let V := Metric.ball (0 : Vec d) r
  have hV : IsOpenBoundedConvexDomain V := isOpenBoundedConvexDomain_ball 0 hr
  obtain ⟨C, hC, hbound⟩ :=
    h10GraphClosedSubmodule_exists_norm_value_le_mul_norm_gradient hV
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hu : (ZeroTraceSobolev.toL2 u, ZeroTraceSobolev.gradient u) ∈
      h10GraphClosedSubmodule U :=
    (ClosedSubmodule.mem_comap.mp u.2)
  refine h10GraphClosedSubmodule_norm_value_le_of_forall_h10 ?_ hu
  intro w
  let z := w.extendByZeroToOpenSuperset hU.measurableSet hV.isOpen hUV
  have hz := hbound _ ((Submodule.le_topologicalClosure _) (h10_pair_mem_h10GraphSubmodule z))
  change ‖z.toH1Function.toScalarL2‖ ≤ C * ‖z.toH1Function.gradToHilbertVectorL2‖ at hz
  have hval : ‖z.toH1Function.toScalarL2‖ = ‖w.toH1Function.toScalarL2‖ :=
    norm_toLp_indicator_restrict hU.measurableSet hUV rfl
      w.toH1Function.memL2 z.toH1Function.memL2
  have hgradFn : hilbertifyVecField z.toH1Function.grad =
      U.indicator (hilbertifyVecField w.toH1Function.grad) := by
    classical
    funext x
    by_cases hx : x ∈ U <;> simp [z, hilbertifyVecField, hx]
  have hgrad : ‖z.toH1Function.gradToHilbertVectorL2‖ =
      ‖w.toH1Function.gradToHilbertVectorL2‖ := by
    unfold H1Function.gradToHilbertVectorL2 toHilbertVectorL2OfVecField toHilbertVectorL2
    exact norm_toLp_indicator_restrict hU.measurableSet hUV hgradFn _ _
  rwa [hval, hgrad] at hz

end AZCondensed.Model
