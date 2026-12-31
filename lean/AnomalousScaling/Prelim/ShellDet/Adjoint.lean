module

public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
public import Homogenization.Sobolev.Foundations.CoerciveH1
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceDirichlet
import Homogenization.Sobolev.Foundations.CubePoisson.Solver

/-!
# Dirichlet duality for a forcing away from the observation region

This is the adjoint step in the proof of the one-shell decay estimate
(`05-preliminaries.tex:506–508`).
-/

public section

open Homogenization MeasureTheory

namespace AnomalousScaling.Prelim.ShellDet

/-- Solving with `-div η` gives a harmonic adjoint wherever `η` vanishes.
The Dirichlet pairing can then be evaluated against the original forcing. -/
theorem exists_dirichletShellAdjoint (d : ℕ) [NeZero d] {W V : Set (Vec d)}
    (hW : IsOpenBoundedConvexDomain W) (hne : W.Nonempty)
    (hV : IsOpen V) (hVW : V ⊆ W) {η : Vec d → Vec d}
    (hη : MemVectorL2 W η) (hηV : ∀ᵐ x ∂volume.restrict V, η x = 0) :
    ∃ v : H10Function W,
      WeakPoissonEquationOn V (v.toH1Function.restrict hV hVW) 0 ∧
      ‖v.toH1Function.gradToHilbertVectorL2‖ ≤ ‖toHilbertVectorL2OfVecField hη‖ ∧
      ∀ (u : H10Function W) (G : Vec d → Vec d),
        (∀ φ : H10Function W,
          ∫ x in W, vecDot (u.grad x) (φ.grad x) =
            -(∫ x in W, vecDot (G x) (φ.grad x))) →
        ∫ x in W, vecDot (η x) (u.grad x) =
          -(∫ x in W, vecDot (G x) (v.grad x)) := by
  obtain ⟨v, hv⟩ :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.exists_h10Function_integral_vecDot_grad_eq
      hW hne hη
  refine ⟨v, ?_, ?_, ?_⟩
  · intro φ hφ hc hφV
    let ψ := H10Function.ofContDiff hW.isOpen (hφ.of_le (by simp)) hc (hφV.trans hVW)
    have htest := hv ψ
    change (∫ x in W, vecDot (v.grad x) (euclideanGradient φ x)) =
      (∫ x in W, vecDot (η x) (euclideanGradient φ x)) at htest
    have hrestrict (F : Vec d → Vec d) :
        (∫ x in V, vecDot (F x) (euclideanGradient φ x)) =
          ∫ x in W, vecDot (F x) (euclideanGradient φ x) := by
      have hz : ∀ x ∉ V, vecDot (F x) (euclideanGradient φ x) = 0 := by
        intro x hx
        rw [euclideanGradient_eq_zero_of_notMem_tsupport (fun h => hx (hφV h)),
          vecDot_zero_right]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
          (fun x hx => hz x (fun hxV => hx (hVW hxV)))]
    change (∫ x in V, vecDot (v.grad x) (euclideanGradient φ x)) = _
    rw [hrestrict v.grad, htest, ← hrestrict η]
    apply integral_congr_ae
    filter_upwards [hηV] with x hx
    simp [hx, vecDot_zero_left]
  · let w := v.toH1Function
    have hself : w.gradientHilbertPairing w.grad_memVectorL2 =
        ‖w.gradToHilbertVectorL2‖ ^ 2 := real_inner_self_eq_norm_sq _
    apply nonneg_le_of_sq_le_mul_self (norm_nonneg _) (norm_nonneg _)
    calc
      _ = w.gradientHilbertPairing hη := by
        rw [← hself, H1Function.gradientHilbertPairing_eq_integral,
          H1Function.gradientHilbertPairing_eq_integral, hv v]
      _ ≤ _ := (le_abs_self _).trans (w.abs_gradientHilbertPairing_le hη)
  · intro u G hG
    rw [← hv u]
    simp_rw [vecDot_comm (v.grad _) (u.grad _)]
    exact hG v

end AnomalousScaling.Prelim.ShellDet
