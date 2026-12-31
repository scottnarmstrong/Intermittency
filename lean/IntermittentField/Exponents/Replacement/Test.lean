module

public import AnomalousScaling.Exports.ABKInputsP3
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic

/-!
# Test functions of weak solutions

A weak solution of `-∇·a∇u = 0` in `D` is tested against `H¹₀(D)` functions given with their own weak
gradients. The functions of `H¹` whose values lie in `H¹₀` are tested through the a.e. uniqueness
of weak gradients (Lemma 8.3, `sections/08-exponents.tex:133–138`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

variable {d : ℕ}

/-- The weak gradient of an `H¹` function is locally integrable on the domain. -/
theorem exrepl_gradLocInt {D : Set (Vec d)} (u : H1Function D) (i : Fin d) :
    LocallyIntegrableOn (fun x ↦ u.grad x i) D volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict
    ((u.gradMemL2 i).locallyIntegrable (by norm_num))

/-- Two `H¹` functions with the same values have the same gradient almost everywhere. -/
theorem exrepl_grad_ae_eq {D : Set (Vec d)} (hD : IsOpen D) {u v : H1Function D}
    (h : u.toFun = v.toFun) : ∀ᵐ x ∂volume.restrict D, u.grad x = v.grad x := by
  have : ∀ᵐ x ∂volume.restrict D, ∀ i, u.grad x i = v.grad x i :=
    ae_all_iff.2 fun i ↦ HasWeakPartialDerivOn.ae_eq hD (exrepl_gradLocInt u i)
      (exrepl_gradLocInt v i) (u.hasWeakGradient i) (h ▸ v.hasWeakGradient i)
  exact this.mono fun x hx ↦ funext hx

/-- A weak solution is orthogonal to the gradients of the `H¹` functions whose values lie in `H¹₀`. -/
theorem exrepl_weak_test {D : Set (Vec d)} (hD : IsOpen D) {a : CoeffField d} {u : H1Function D}
    (hu : IsDivFormWeakSolutionOn a D u 0) (φ : H1Function D) (hφ : MemH10 D φ.toFun) :
    ∫ x in D, vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) = 0 := by
  obtain ⟨ψ, hψ⟩ := hφ
  have h := hu ψ
  have hae := exrepl_grad_ae_eq hD (u := ψ.toH1Function) (v := φ) hψ
  simp only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, integral_zero, neg_zero] at h
  rw [← h]
  exact integral_congr_ae (hae.mono fun x hx ↦ by simp only [vecDot, hx])

end IntermittentField
