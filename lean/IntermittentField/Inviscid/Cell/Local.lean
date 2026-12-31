module

public import IntermittentField.Inviscid.PreA.NewtonHolder
public import SpontaneousStochasticity.Bilinear.InteriorLoad

import SpontaneousStochasticity.Perturb.SmoothLoad

/-!
# The local step: representatives, restriction to `3Q`, recentering

`sections/07-inviscid.tex:88`. Two facts used to feed `bilinear_cell_pairing` (SS (2.8)) with `u^ν`
and `v^ν_g`:

* an `H¹` function can be given any a.e. equal representative (its continuous one);
* the equation of `u` on `D` restricts to `3Q` and moves the skew field `δk = k_0 - k_n` to the load,
  `-∇·a_n∇u = ∇·(g + (u - c) ∇·δk)` (SS Lemma 4.10, `perturb_recenter_smooth_load`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support SpontaneousStochasticity SpontaneousStochasticity.Newton Set
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- An `H¹` function with any a.e. equal representative, and the same gradient. -/
theorem ivcell_h1_ae {W : Set (Vec d)} (u : H1Function W) {w : Vec d → ℝ}
    (hw : w =ᵐ[volume.restrict W] u.toFun) :
    ∃ u' : H1Function W, u'.toFun = w ∧ u'.grad = u.grad :=
  ⟨{ toFun := w
     grad := u.grad
     memL2 := u.memL2.ae_eq hw.symm
     gradMemL2 := u.gradMemL2
     hasWeakGradient := fun i φ hφ hc hs ↦ by
       rw [← u.hasWeakGradient i φ hφ hc hs]
       exact integral_congr_ae (by filter_upwards [hw] with x hx using by rw [hx]) }, rfl, rfl⟩

/-- Restriction of the equation to an open `V ⊆ W` and recentering of the skew part `h` of the
coefficient: `-∇·(A+h)∇u = ∇·g` in `W` gives `-∇·A∇u = ∇·(g + (u-c)∇·h)` in `V`. -/
theorem ivcell_local_solution {W V : Set (Vec d)} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVW : V ⊆ W) {A h : CoeffField d} (hh : ContDiff ℝ 1 h)
    (hskew : ∀ x, matTranspose (h x) = -h x) (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) (closure V))
    {g : Vec d → Vec d} (hg : MemVectorL2 V g) {u : H1Function W}
    (hu : IsDivFormWeakSolutionOn (fun x ↦ A x + h x) W u g) (c : ℝ) :
    IsDivFormWeakSolutionOn A V (u.restrict hV hVW) (fun x ↦ g x + (u.toFun x - c) • matFieldDiv h x) :=
  Perturb.perturb_recenter_smooth_load isOpen_univ hV hVc (subset_univ _) hh.contDiffOn
    (fun x _ ↦ hskew x) (fun i j ↦ Perturb.perturb_memLp_top_of_continuousOn_closure hV.measurableSet
      hVc (hA i j)) hg (isDivFormWeakSolutionOn_restrict hV hVW hu) (v := u.toFun) (by rfl) c

end IntermittentField
