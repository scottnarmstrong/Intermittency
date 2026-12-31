module

public import SpontaneousStochasticity.Omit.PotentialPatch
public import Algsuperdiff.Section4.Support.NormalizedL2
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.OscillationHolder

/-! # Preserving the weak gradient when local Hölder versions are patched -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato

/-- Patch local Hölder representatives of one weak gradient. Each is
translated by its potential offset, which preserves its seminorm.
The patched potential has the same value almost everywhere and exactly
the same gradient as its original Sobolev representative. -/
theorem exists_omission_patched_h1 {d : ℕ} {ι : Type*} [Countable ι]
    {W : Set (Vec d)} (u : H1Function W)
    (U : ι → Set (Vec d)) (hU : ∀ i, IsOpenBoundedConvexDomain (U i)) (hUW : ∀ i, U i ⊆ W)
    (v : ∀ i, H1Function (U i)) (he : ∀ i, (v i).grad =ᵐ[volumeMeasureOn (U i)] u.grad)
    {α : ℝ} (hα : 0 < α) (K : ι → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hh : ∀ i, HolderSeminormBoundOn (U i) α (K i) (v i).toFun) :
    ∃ w : H1Function W, w.toFun =ᵐ[volumeMeasureOn W] u.toFun ∧ w.grad = u.grad ∧
      ∀ i, HolderSeminormBoundOn (U i) α (K i) w.toFun := by
  classical
  have hoffset (i : ι) := exists_omission_potential_offset (hU i)
    (v i) (u.restrict (hU i).isOpen (hUW i)) (he i)
  choose b hb using hoffset
  let f (i : ι) (x : Vec d) := (v i).toFun x + b i
  have hfc (i : ι) : ContinuousOn (f i) (U i) :=
    (continuousOn_of_holderBound hα (hK i) (hh i)).add continuousOn_const
  obtain ⟨w, hw, hpoints⟩ := exists_omission_common_potential U
    (fun i => (hU i).isOpen) u.toFun f hfc hb
  have hw' : w =ᵐ[volumeMeasureOn W] u.toFun := hw.filter_mono (ae_mono Measure.restrict_le_self)
  have hwGrad : HasWeakGradientOn W w u.grad := by
    intro i φ hφ hc hs
    calc
      _ = ∫ x in W, u.toFun x * fderiv ℝ φ x (basisVec i) :=
        integral_congr_ae (hw'.mono fun _ hx => by rw [hx])
      _ = _ := u.hasWeakGradient i φ hφ hc hs
  let w₀ : H1Function W := ⟨w, u.grad, u.memL2.ae_eq hw'.symm, u.gradMemL2, hwGrad⟩
  refine ⟨w₀, hw', rfl, fun i x hx y hy => ?_⟩
  change ‖w x - w y‖ ≤ _
  rw [hpoints i hx, hpoints i hy]
  change ‖((v i).toFun x + b i) - ((v i).toFun y + b i)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact hh i x hx y hy

end SpontaneousStochasticity.Omit
