module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Radial.WeakTranslation
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorDatum

/-! # Centering the affine-trace potentials without changing the slope -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization ZeroTraceNegativeNorm
open Algsuperdiff.Section4.Support Interfaces.Dirmean

/-- After recentering a cell, subtracting the affine offset leaves
the same affine slope and homogeneous weak equation. -/
theorem localBlock_recenterCellPotential {d : ℕ} (j : ℤ) (z : Vec d) (A : CoeffField d)
    (e : Vec d) (w : H1Function (openCube z ((3 : ℝ) ^ j)))
    (hw : isDirichletCellPotential (openCube z ((3 : ℝ) ^ j)) A e w) :
    let Q := originCube d j
    ∃ r : H1Function (openCubeSet Q), isDirichletCellPotential (openCubeSet Q)
      (fun x => A (x + z)) e r ∧
      (∀ x, r.toFun x = w.toFun (x + z) - vecDot e z) ∧
      ∀ x, r.grad x = w.grad (x + z) := by
  intro Q
  let hQ := openCube_eq_translateSet_originCube z j
  let c := vecDot e z
  let G := H1Function.ofContDiffOnIsOpenBoundedConvexDomain (isOpenBoundedConvexDomain_openCubeSet Q)
    (contDiff_const : ContDiff ℝ 1 fun _ : Vec d => c)
  have hc (x : Vec d) : G.toFun x = c := rfl
  have hcg (x : Vec d) : G.grad x = 0 := by
    funext i
    change (fderiv ℝ (fun _ : Vec d => c) x) (basisVec i) = 0
    rw [fderiv_fun_const]
    rfl
  let u := (w.castDomain hQ).untranslate z
  let r := u - G
  have hf (x : Vec d) : r.toFun x = w.toFun (x + z) - c := by
    simp only [r, u, H1Function.sub_toFun, H1Function.toFun_castDomain,
      H1Function.untranslate_toFun, hc]
  have hg (x : Vec d) : r.grad x = w.grad (x + z) := by
    simp only [r, u, H1Function.sub_grad, H1Function.grad_castDomain,
      H1Function.untranslate_grad, hcg, sub_zero]
  refine ⟨r, ⟨?_, ?_⟩, hf, hg⟩
  · obtain ⟨l, hl, hlg, η, hη, hηg⟩ := hw.1
    let l' := (l.castDomain hQ).untranslate z - G
    let η' := (η.castDomain hQ).untranslate z
    refine ⟨l', ?_, ?_, η', ?_, ?_⟩
    · intro x
      simp only [l', H1Function.sub_toFun, H1Function.toFun_castDomain,
        H1Function.untranslate_toFun, hc, hl, c, vecDot_add_right, add_sub_cancel_right]
    · intro x
      simp only [l', H1Function.sub_grad, H1Function.grad_castDomain,
        H1Function.untranslate_grad, hlg, hcg, sub_zero]
    · intro x
      rw [hf, hη]
      simp only [l', η', H1Function.sub_toFun, H1Function.toFun_castDomain,
        H1Function.untranslate_toFun, hc, H10Function.untranslate_toH1Function,
        H10Function.castDomain_toH1Function_toFun]
      ring
    · intro x
      rw [hg, hηg]
      simp only [l', η', H1Function.sub_grad, H1Function.grad_castDomain,
        H1Function.untranslate_grad, hcg, sub_zero, H10Function.untranslate_toH1Function,
        H10Function.castDomain_toH1Function_grad]
  · have hh := Radial.radial_untranslate_weak z j A w 0 hw.2
    intro t
    have hg' (x : Vec d) : r.grad x = u.grad x := by
      rw [hg]
      simp only [u, H1Function.untranslate_grad, H1Function.grad_castDomain]
    simpa only [hg', Pi.zero_apply] using hh t

end SpontaneousStochasticity.LocalBlock
