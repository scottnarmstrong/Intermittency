module

public import SpontaneousStochasticity.Omit.LocalLoadRestriction
public import Algsuperdiff.Section4.Support.Dirichlet
public import SpontaneousStochasticity.Interfaces.Energy
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # Restriction of the loaded pairing to the interior window -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Pairing Interfaces.Energy Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- A strictly smaller concentric cube has closure in the larger cube. -/
theorem omission_closure_openCube_subset {d : ℕ} (z : Vec d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    closure (openCube z r) ⊆ openCube z R := by
  rw [Classical.closure_openCube_eq_supClosedBall z hr, Classical.openCube_eq_supBall z (hr.trans hrR)]
  exact Metric.closedBall_subset_ball (by linarith only [hrR])

/-- The homogeneous equation has zero normalized load on every window. -/
theorem omission_zero_load_holder {d : ℕ} (Q : Set (Vec d)) (α : ℝ) :
    pairingHolderSeminormOn Q α (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
  simp [pairingHolderSeminormOn]

/-- Restrict both equations and both Hölder loads from the larger
cube. The energy of the second factor can be estimated separately
on each patch in the interior window. -/
theorem omission_local_pair_window {d : ℕ} {I Q : Set (Vec d)} (hIo : IsOpen I) (hIQ : closure I ⊆ Q)
    {A B : CoeffField d} {u v : H1Function Q} {F G g h : Vec d → Vec d} {ν σ β M N : ℝ}
    (hσ : 0 < σ) (hβ : β ≤ 1) (m j : ℤ) (hm : m ≤ j)
    (hu : IsDivFormWeakSolutionOn A Q u F) (hv : IsDivFormWeakSolutionOn B Q v G)
    (hgu : u.grad =ᵐ[volume.restrict Q] g) (hgv : v.grad =ᵐ[volume.restrict Q] h)
    (hFc : ContinuousOn F (closure Q)) (hGc : ContinuousOn G (closure Q))
    (hFn : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
      pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal M)
    (hGn : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
      pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ G) ≤ ENNReal.ofReal N) :
    ∃ (uI vI : H1Function I),
      uI.grad =ᵐ[volume.restrict I] g ∧ vI.grad =ᵐ[volume.restrict I] h ∧
      IsDivFormWeakSolutionOn A I uI F ∧ IsDivFormWeakSolutionOn B I vI G ∧
      ∀ V ⊆ I, ContinuousOn F (closure V) ∧ ContinuousOn G (closure V) ∧
        pairingHolderSeminormOn (closure V) (1 - β) (HilbertVec.ofVec ∘ F) < ⊤ ∧
        pairingHolderSeminormOn (closure V) (1 - β) (HilbertVec.ofVec ∘ G) < ⊤ ∧
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
          pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal |M| ∧
        ENNReal.ofReal (blockNormalizedEnergy ν σ V h) +
          ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
            pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ G) ≤
          ENNReal.ofReal (blockNormalizedEnergy ν σ V h) + ENNReal.ofReal |N| := by
  have hIQ' : I ⊆ Q := subset_closure.trans hIQ
  have hμ := ae_mono (Measure.restrict_mono hIQ' (le_rfl : (volume : Measure (Vec d)) ≤ volume))
  refine ⟨u.restrict hIo hIQ', v.restrict hIo hIQ', hgu.filter_mono hμ, hgv.filter_mono hμ,
    isDivFormWeakSolutionOn_restrict hIo hIQ' hu, isDivFormWeakSolutionOn_restrict hIo hIQ' hv, ?_⟩
  intro V hVI
  have hVQ := (closure_mono hVI).trans hIQ
  obtain ⟨hFv, hFvC, hFvN⟩ := omission_local_load_restriction hVQ hβ hσ m j hm F hFc hFn
  obtain ⟨hGv, hGvC, hGvN⟩ := omission_local_load_restriction hVQ hβ hσ m j hm G hGc hGn
  exact ⟨hFv, hGv, hFvC, hGvC, hFvN.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)),
    add_le_add le_rfl (hGvN.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))⟩

end SpontaneousStochasticity.Omit
