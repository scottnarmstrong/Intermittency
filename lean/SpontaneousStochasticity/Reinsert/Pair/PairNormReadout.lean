module

public import SpontaneousStochasticity.Reinsert.Close.CenteredLoadVersion
import SpontaneousStochasticity.Reinsert.Close.Centering
import SpontaneousStochasticity.Reinsert.Close.HolderClosure
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Reading the two components of a local pair norm -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory
open scoped ENNReal

/-- The Hölder component of the two scaled load seminorms inherits their moment bound. -/
theorem reinsertion_load_holder_moment_of_scaled {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞}
    (m j : ℤ) (z : Vec d) (σ β : ℝ) (hσ : 0 < σ)
    (G g : Ω → Vec d → Vec d) (hgm : Measurable (Function.uncurry g)) :
    let U := openCube z ((3 : ℝ) ^ j)
    (∀ᵐ ω ∂μ, Set.EqOn (g ω) (G ω) U ∧ ContinuousOn (G ω) U) →
    let N := reinsertionScaledLoadSeminorm m j z σ β ∘ G
    MemLp N p μ →
    let L (ω : Ω) := ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ G ω)
    MemLp L p μ ∧ eLpNorm L p μ ≤ eLpNorm N p μ := by
  intro U he N hN L
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  have hLm : AEMeasurable L μ := by
    apply aemeasurable_const.mul
    apply reinsertion_load_holder_aemeasurable hU.isOpen (1 - β)
      (G := fun ω => HilbertVec.ofVec ∘ g ω) ((HilbertVec.ofVecL d).continuous.measurable.comp hgm)
    filter_upwards [he] with ω ⟨heq, hc⟩
    exact ⟨fun _ hx => congrArg HilbertVec.ofVec (heq hx),
      (HilbertVec.ofVecL d).continuous.comp_continuousOn hc⟩
  have hn := eLpNorm_mono_enorm_ae (p := p) (g := N) hLm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      simp only [enorm_eq_self, L, N, Function.comp_apply, reinsertionScaledLoadSeminorm,
        ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), mul_assoc]
      exact mul_le_mul_right (le_add_of_nonneg_right zero_le) _)
  exact ⟨memLp_iff.mpr (hn.trans_lt hN.eLpNorm_lt_top), hn⟩

/-- Continuous representatives with the same gradient have equal Hölder seminorms. -/
theorem reinsertion_same_gradient_holder {d : ℕ} {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hvol : (volume Q).toReal ≠ 0)
    (u v : H1Function Q) (hgrad : u.grad =ᵐ[volumeMeasureOn Q] v.grad)
    (hu : ContinuousOn u.toFun Q) (hv : ContinuousOn v.toFun Q) (α : ℝ) :
    Pairing.pairingHolderSeminormOn Q α u.toFun =
      Pairing.pairingHolderSeminormOn Q α v.toFun := by
  have h := reinsertion_holder_congr (reinsertion_centered_values_eqOn hQ u v hgrad hvol hu hv) α
  simpa only [Pairing.pairingHolderSeminormOn, sub_sub_sub_cancel_right] using h

end SpontaneousStochasticity.Reinsert
