module

public import SpontaneousStochasticity.Contain.Oscillation
public import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.CoarseGraining.ThetaEllipticity

/-!
# The discounted homogeneous equation

The discount transform of the unit-load killed solution has trace one.
Centering the stream leaves its weak equation unchanged.
-/

public section

namespace SpontaneousStochasticity.Contain

open DivergenceFormProcess.Form Homogenization Homogenization.Book.Ch02 MeasureTheory

variable {d : ℕ} {Q : Set (Vec d)}

private noncomputable def constantOneH1 (hQ : IsOpenBoundedConvexDomain Q) : H1Function Q :=
  H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    (contDiff_const : ContDiff ℝ 1 (fun _ : Vec d => (1 : ℝ)))

private theorem constantOneH1_apply (hQ : IsOpenBoundedConvexDomain Q) (x : Vec d) :
    (constantOneH1 hQ).toFun x = 1 := rfl

private theorem constantOneH1_grad (hQ : IsOpenBoundedConvexDomain Q) (x : Vec d) :
    (constantOneH1 hQ).grad x = 0 := by
  ext i
  simp only [constantOneH1, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
    H1Function.ofContDiffOnIsSobolevRegularDomain, fderiv_const_apply, zero_apply, Pi.zero_apply]

private theorem discountedEquation {a : CoeffField d} {lam : ℝ}
    (hQ : IsOpenBoundedConvexDomain Q) (u : H10Function Q)
    (hu : IsScalarForcedWeakSolution a Q
      (fun x => 1 - lam * u.toH1Function.toFun x) u.toH1Function) :
    let w := constantOneH1 hQ - lam • u.toH1Function
    IsScalarForcedWeakSolution a Q (fun x => -(lam * w.toFun x)) w := by
  dsimp only
  constructor
  · have hm := (constantOneH1 hQ - lam • u.toH1Function).memL2.const_smul (-lam)
    convert hm using 1
    funext x
    exact (neg_mul _ _).symm
  · intro phi
    simp only [H1Function.sub_grad, constantOneH1_grad, H1Function.smul_grad, zero_sub,
      ← neg_smul, matVecMul_smul, vecDot_smul_left, integral_const_mul, hu.2 phi,
      H1Function.sub_toFun, constantOneH1_apply, H1Function.smul_toFun]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring

private theorem centeredQuad {k : Mat d} (hk : matTranspose k = -k)
    (nu : ℝ) (p : Vec d) :
    vecDot (matVecMul (nu • (1 : Mat d) + k) p) p = nu * vecNormSq p := by
  have h := vecDot_matVecMul_transpose (A := k) p p
  rw [hk, neg_matVecMul, vecDot_neg_right, vecDot_comm p] at h
  have hh : vecDot (matVecMul k p) p = 0 := by linarith only [h]
  rw [add_matVecMul, matVecMul_smul_one, vecDot_add_left, vecDot_smul_left, hh, add_zero]
  rfl

/-- On either signed stream, the discounted transform has the homogeneous
equation with trace one and lies between zero and one. The centered
coefficient has the oscillation bound and the same diagonal energy. -/
theorem containment_discounted_equation [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {nu lam r : ℝ} (hnu : 0 < nu) (hlam : 0 < lam) (hr : 0 < r)
    (z : Vec d) (negative : Bool) :
    let Q := openCube z r
    let k := if negative then -anchoredStream hgamma j else anchoredStream hgamma j
    let a := fun x => nu • (1 : Mat d) + (k x - k z)
    let A := nu + (streamOscillation Q (anchoredStream hgamma j)).toReal
    ∀ (u : H10Function Q),
      IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
        (fun x => 1 - lam * u.toH1Function.toFun x) u.toH1Function →
      ∃ w : H1Function Q,
        (∀ x, w.toFun x = 1 - lam * u.toH1Function.toFun x) ∧
        (∃ v : H10Function Q, ∀ x, v.toH1Function.toFun x = w.toFun x - 1) ∧
        (∀ᵐ x ∂volume.restrict Q, 0 ≤ w.toFun x ∧ w.toFun x ≤ 1) ∧
        IsScalarForcedWeakSolution a Q (fun x => -(lam * w.toFun x)) w ∧
        (∀ x ∈ Q, matrixOperatorNorm (a x) ≤ A) ∧
        (∀ x p, vecDot (matVecMul (a x) p) p = nu * vecNormSq p) := by
  intro Q k a A u hu
  have hk (x : Vec d) : matTranspose (k x) = -k x := by
    cases negative
    · exact Viscous.anchoredStream_skew hgamma j x
    · change matTranspose (-anchoredStream hgamma j x) = -(-anchoredStream hgamma j x)
      rw [matTranspose, Matrix.transpose_neg, ← matTranspose, Viscous.anchoredStream_skew hgamma j x]
  have hQ : IsOpenBoundedConvexDomain Q := Trace.trace_openCube_domain z r
  let w := constantOneH1 hQ - lam • u.toH1Function
  have hw (x : Vec d) : w.toFun x = 1 - lam * u.toH1Function.toFun x := by
    simp only [w, H1Function.sub_toFun, constantOneH1_apply, H1Function.smul_toFun]
  have hwu := discountedEquation hQ u hu
  have hcoeff : (fun x => a x + k z) = fun x => nu • (1 : Mat d) + k x := by
    funext x
    change nu • (1 : Mat d) + (k x - k z) + k z = _
    rw [add_assoc, sub_add_cancel]
  have hcenter := Resolvent.killedWeak_add_skew_const (a := a) (hk z) (u := w)
    (f := fun x => -(lam * w.toFun x))
  rw [hcoeff] at hcenter
  refine ⟨w, hw, ⟨(-lam) • u, ?_⟩, ?_, hcenter.mp hwu, ?_, ?_⟩
  · intro x
    rw [hw]
    change (-lam) * u.toH1Function.toFun x = _
    ring
  · have hlo := Resolvent.killedWeak_nonneg hQ hnu hlam.le
      (Filter.Eventually.of_forall hk) u hu (Filter.Eventually.of_forall fun _ => zero_le_one)
    have hhi := Resolvent.killedWeak_abs_le hQ hnu hlam
      (Filter.Eventually.of_forall hk) u hu zero_le_one
      (Filter.Eventually.of_forall fun _ => by norm_num)
    filter_upwards [hlo, hhi] with x hx h'
    rw [hw]
    have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h') hlam.le
    rw [mul_one, mul_inv_cancel₀ hlam.ne'] at hmul
    exact ⟨sub_nonneg.mpr hmul, sub_le_self _ (mul_nonneg hlam.le hx)⟩
  · intro x hx
    have hs := matrixOperatorNorm_anchoredStream_sub_center_le hgamma j hr hx
    have hsigned : matrixOperatorNorm (k x - k z) ≤
        (streamOscillation Q (anchoredStream hgamma j)).toReal := by
      cases negative
      · exact hs
      · change matrixOperatorNorm (-anchoredStream hgamma j x - -anchoredStream hgamma j z) ≤ _
        have heq : -anchoredStream hgamma j x - -anchoredStream hgamma j z =
            -(anchoredStream hgamma j x - anchoredStream hgamma j z) := by abel
        rw [heq, matrixOperatorNorm, map_neg, norm_neg, ← matrixOperatorNorm]
        exact hs
    have htri := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
      (a x) (nu • (1 : Mat d))
    change matrixOperatorNorm (nu • (1 : Mat d) + (k x - k z)) ≤ _ at htri ⊢
    rw [add_sub_cancel_left, matrixOperatorNorm_smul_one_eq_of_nonneg hnu.le] at htri
    exact htri.trans (add_le_add_right hsigned nu)
  · intro x p
    have hskew : matTranspose (k x - k z) = -(k x - k z) := by
      rw [matTranspose, Matrix.transpose_sub, ← matTranspose, ← matTranspose, hk, hk, neg_sub_neg]
      abel
    exact centeredQuad hskew nu p

end SpontaneousStochasticity.Contain
