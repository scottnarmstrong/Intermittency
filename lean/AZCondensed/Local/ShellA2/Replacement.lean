module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import AZCondensed.Maximal.FunctionB.AffineSolution
import AZCondensed.Model.Series.Realization
import AZCondensed.Maximal.FunctionB.HarmonicCorrection
import AZCondensed.Frozen.eq_solution_iff
import Homogenization.Sobolev.H1.Algebra.H10Function

/-! Identification of the harmonic replacement with the fresh comparison's Poisson defect. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem fresh_neg_poisson_eq [NeZero d] {Q : Set (Vec d)}
    (hQ : IsOpen Q ∧ Bornology.IsBounded Q) (hOne : IsUniformlyElliptic Q (fun _ ↦ (1 : Mat d)))
    (G : VectorL2 Q) :
    -shellComparisonPoisson hQ G = solutionZeroTrace Q hQ (fun _ ↦ 1) hOne 0 G := by
  let r := shellComparisonPoisson hQ G
  apply (eq_solution_iff Q hQ _ hOne 0 G (-r)).2
  intro ψ
  have H := (shellComparisonPoisson_eq_iff hQ G r).1 rfl ψ
  let D := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r)
  let W := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ)
  have he : (∫ y in Q, vecDot (D y) (W y)) = ∫ y in Q, vecDot (G y) (W y) := by
    simp only [zero_add, show ∀ v : Vec d, matVecMul (1 : Mat d) v = v
      from fun v ↦ Matrix.one_mulVec v] at H
    rw [show (∫ y in Q, vecDot (D y) (W y)) = -∫ y in Q, vecDot ((-G) y) (W y) from H,
      ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg G] with y hy
    rw [hy, Pi.neg_apply, vecDot_neg_left, neg_neg]
  simp only [map_neg, zero_add]
  rw [← he, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_neg D] with y hy
  rw [hy, Pi.neg_apply, show ∀ v : Vec d, matVecMul (1 : Mat d) v = v
    from fun v ↦ Matrix.one_mulVec v, vecDot_neg_left]

/-- The Poisson realization of the fresh defect gives the chosen harmonic
replacement and its gradient on the comparison window. -/
theorem exists_fresh_harmonic_replacement (M : ABKModel d) (z x : Vec d) (m i : ℤ)
    (hx : x ∈ cube z (m - 2)) (ω : ℤ → ShellField d) (η : Vec d) :
    letI : NeZero d := neZero_of_model M
    let q := freshComparisonWindow z x m i
    let Q := cube q.1 q.2
    let u := (Maximal.harmonicCubeSobolev M z m ω η).restrict
      (Model.cube_isDomain q.1 q.2).1 (freshComparisonWindow_subset z x m i hx)
    let r := freshComparisonHarmonicDefect M z x m i hx ω η
    ∃ H : H1Function Q, IsWeaklyHarmonicOn Q H ∧
      H.toFun =ᵐ[volume.restrict Q] Maximal.localHarmonicReplacement q.1 q.2 u ∧
      H.toFun =ᵐ[volume.restrict Q] (fun y ↦ u y - ZeroTraceSobolev.toL2 r y) ∧
      H.grad =ᵐ[volume.restrict Q]
        (fun y ↦ harmonicCubeGrad M z m ω η y -
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y) := by
  let : NeZero d := neZero_of_model M
  intro q Q u r
  let hDom := Model.cube_isDomain q.1 q.2
  let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨hDom.1, hDom.2.1⟩
  let hOne := Maximal.cube_isUniformlyElliptic_identity q.1 q.2
  let G := fun y ↦ harmonicCubeGrad M z m ω η y
  have hG := (memVectorL2_harmonicCubeGrad M z m ω η).mono_measure
    (Measure.restrict_mono_set _ (freshComparisonWindow_subset z x m i hx))
  let G₀ := hG.toLp G
  have he : (DirichletMap.memVectorL2_coeff_mul hOne u.grad_memVectorL2).toLp
      (fun y ↦ matVecMul (1 : Mat d) (u.grad y)) = G₀ := by
    apply Lp.ext
    filter_upwards [(DirichletMap.memVectorL2_coeff_mul hOne u.grad_memVectorL2).coeFn_toLp,
      hG.coeFn_toLp] with y h₁ h₂
    exact h₁.trans ((Matrix.one_mulVec _).trans h₂.symm)
  obtain ⟨H, hH, _, hrep⟩ := Maximal.localHarmonicReplacement_spec q.1 q.2 u
  have hval : H.toFun =ᵐ[volume.restrict Q] fun y ↦ u y - ZeroTraceSobolev.toL2 r y := by
    unfold Maximal.localHarmonicReplacement at hrep
    dsimp only at hrep
    rw [he] at hrep
    have hs : solutionZeroTrace Q hQ (fun _ ↦ 1) hOne 0 G₀ = -r :=
      (fresh_neg_poisson_eq hQ hOne G₀).symm
    filter_upwards [hrep, Lp.coeFn_neg (ZeroTraceSobolev.toL2 r)] with y hy hneg
    change H y = u y + (vecDot 0 y +
      ZeroTraceSobolev.toL2 (solutionZeroTrace Q hQ (fun _ ↦ 1) hOne 0 G₀) y) at hy
    rw [hs, map_neg, hneg, Pi.neg_apply, vecDot_zero_left, zero_add, ← sub_eq_add_neg] at hy
    exact hy
  obtain ⟨w, hwL, hwG⟩ := Model.exists_h10Function_of_isOpen hQ.1 r
  have hv : w.toH1Function.toFun =ᵐ[volume.restrict Q] ZeroTraceSobolev.toL2 r := by
    rw [← hwL]
    exact w.toH1Function.coeFn_toScalarL2.symm
  have hg : w.grad =ᵐ[volume.restrict Q] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) := by
    rw [← hwG]
    filter_upwards [w.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 w.toH1Function.gradToHilbertVectorL2] with y h₁ h₂
    rw [h₂, h₁]
    rfl
  let U : H1Function Q := (show H1Function Q from u) - w.toH1Function
  have hU : H.toFun =ᵐ[volume.restrict Q] U.toFun := by
    rw [H1Function.sub_toFun]
    exact hval.trans (Filter.EventuallyEq.rfl.sub hv.symm)
  have hcoord (k : Fin d) : (fun y ↦ H.grad y k) =ᵐ[volume.restrict Q]
      (fun y ↦ U.grad y k) := by
    have hw : HasWeakPartialDerivOn Q k U.toFun (fun y ↦ H.grad y k) :=
      fun φ hφ hc hs ↦ (integral_congr_ae (hU.symm.mono fun y hy ↦ by rw [hy])).trans
        (H.hasWeakGradient k φ hφ hc hs)
    exact HasWeakPartialDerivOn.ae_eq hQ.1
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((H.gradMemL2 k).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((U.gradMemL2 k).locallyIntegrable (by norm_num)))
      hw (U.hasWeakGradient k)
  refine ⟨H, hH, hrep, hval, ?_⟩
  filter_upwards [ae_all_iff.2 hcoord, hg] with y h₁ h₂
  calc
    H.grad y = U.grad y := funext h₁
    _ = harmonicCubeGrad M z m ω η y - w.grad y :=
      congrFun (H1Function.sub_grad (show H1Function Q from u) w.toH1Function) y
    _ = _ := congrArg (harmonicCubeGrad M z m ω η y - ·) h₂

end AZCondensed.Local
