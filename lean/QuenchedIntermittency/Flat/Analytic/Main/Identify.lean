module

public import QuenchedIntermittency.Flat.Analytic.Main.Finite
public import AnomalousScaling.Frozen.Defs.solutionFun
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import QuenchedIntermittency.Flat.Analytic.Step3.Gauge
import SpontaneousStochasticity.Perturb.SkewDivergence
import IntermittentField.Inviscid.Measure.Total

/-! # The finite-viscosity Fredholm response is the Dirichlet solution

Proposition 9.2(b)(i), Step 5. The fixed-point identity writes the continuous
profile as the affine base solution plus a zero-trace correction. The skew
divergence identity then gives its weak equation for the perturbed coefficient.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- At positive viscosity the Fredholm response represents the canonical
Dirichlet solution, including for any coefficient agreeing with the perturbed
coefficient almost everywhere on the open cube. -/
theorem qiflatD_finite_solution
    {a b : CoeffField d} {ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a}
    (hb : IsUniformlyElliptic (cube (0 : Vec d) 0) b)
    {C θ : ℝ} {R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d}
    (hR : ∀ g, ∃ v, QIS1Rep a ha C θ g v ∧ ∀ x : qiholder_Dbar d, R g x = v x)
    (h : SkewC2 d)
    (hab : b =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ a x + (extendCube h.1.1 x : Mat d))
    (ξ : Vec d) {u z : qiLittleHolder d} (hz : z - qiflatA_T R h z = u)
    (hu : (fun x ↦ u (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) a ha ξ 0) :
    (fun x ↦ z (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) b hb ξ 0 := by
  let D := cube (0 : Vec d) 0
  have hd := cube_isDomain (0 : Vec d) 0
  have hD := (compare_cube_domain (0 : Vec d) 0).1
  obtain ⟨v, hv, v₀, hv₀⟩ := FirstOrder.osa_exists_solution hD hd ha ξ
  have hvae := hu.trans (FirstOrder.osa_toL2_solution hD hd ha ξ hv ⟨v₀, hv₀⟩)
  let g := qiflatA_mulDiv d h z
  obtain ⟨w, hw, hweq⟩ := qiflatS1_exists_h10 a ha g
  obtain ⟨r, hr, hRr⟩ := hR g
  have hclamp {x : Vec d} (hx : x ∈ D) :
      (qiflatS1_clamp x : Vec d) = x :=
    qiflatS1_clamp_of_mem (Metric.ball_subset_closedBall (IntermittentField.ivmeasA_cube_zero ▸ hx))
  let p := v + w.toH1Function
  have hpae : p.toFun =ᵐ[volume.restrict D] fun x ↦ z (qiflatS1_clamp x) := by
    filter_upwards [hvae, hw, hr.1, ae_restrict_mem hd.1.measurableSet] with x hxv hxw hxr hx
    have hpoint := hRr (qiflatS1_clamp x)
    rw [hclamp hx] at hpoint
    have he := congrArg (fun t : qiLittleHolder d ↦ t (qiflatS1_clamp x))
      (sub_eq_iff_eq_add.mp hz)
    change z (qiflatS1_clamp x) = u (qiflatS1_clamp x) + (R g) (qiflatS1_clamp x) at he
    rw [he, hxv, hpoint, hxr, ← hxw]
    rfl
  have hpbc : ∃ t : H10Function D,
      t.toH1Function.toFun =ᵐ[volume.restrict D] fun x ↦ p.toFun x - vecDot ξ x := by
    refine ⟨v₀ + w, ?_⟩
    filter_upwards [hv₀] with x hx
    change v₀.toFun x + w.toFun x = v.toFun x + w.toFun x - vecDot ξ x
    rw [hx, sub_add_eq_add_sub]
  obtain ⟨H, hH, hderiv⟩ := qiflatS3_exists_unit_skew h
  have hdom : (cubeDomain (originCube d 0)).carrier = D :=
    (cubeDomain_coe _).trans (cube_zero_eq 0).symm
  let K (i j : Fin d) : W1pFunction D ∞ :=
    { toFun := fun x ↦ H.toLInfSkewMatrixFieldOn.1.1 x i j
      grad := fun x m ↦ H.firstDeriv x (basisVec m) i j
      memLp := hdom ▸ H.toLInfSkewMatrixFieldOn.1.2 i j
      gradMemLp := fun m ↦ hdom ▸ H.firstDeriv_memLp m i j
      hasWeakGradient := fun m ↦ hdom ▸ H.hasWeakPartialDeriv_value m i j }
  have hskew : ∀ᵐ x ∂volume.restrict D, matTranspose (fun i j ↦ K i j x) =
      -(show Mat d from fun i j ↦ K i j x) := by
    filter_upwards [ae_restrict_mem hd.1.measurableSet] with x hx
    change x ∈ cube (0 : Vec d) 0 at hx
    have hc := Metric.ball_subset_closedBall (IntermittentField.ivmeasA_cube_zero ▸ hx)
    refine Matrix.ext fun i j ↦ ?_
    change H.toLInfSkewMatrixFieldOn.1.1 x j i = -H.toLInfSkewMatrixFieldOn.1.1 x i j
    simpa only [hH, extendCube, hc, dite_eq_left] using h.2.1 ⟨x, hc⟩ j i
  have hload : (fun x ↦ (0 : Vec d → Vec d) x + (p x - 0) •
      (fun j ↦ ∑ i, (K i j).grad x i)) =ᵐ[volume.restrict D] qiflatS1_field g := by
    filter_upwards [hpae, ae_restrict_mem hd.1.measurableSet] with x hx hxD
    have hbD : x ∈ Metric.ball (0 : Vec d) (1 / 2) := IntermittentField.ivmeasA_cube_zero ▸ hxD
    have hcl : qiflatS1_clamp x = ⟨x, Metric.ball_subset_closedBall hbD⟩ :=
      Subtype.ext (hclamp hxD)
    funext j
    change 0 + (p.toFun x - 0) * (∑ i, (K i j).grad x i) = g j (qiflatS1_clamp x)
    dsimp only [g]
    rw [zero_add, sub_zero, hx, qiflatA_mulDiv_apply, qiholder_littleMul_apply]
    apply congrArg (z (qiflatS1_clamp x) * ·)
    rw [hcl]
    change _ = qiflatA_divX h j ⟨x, Metric.ball_subset_closedBall hbD⟩
    rw [qiflatA_divX_apply, qiflatA_divFun]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun (hderiv x hbD i) i) j
  have hp : IsDivFormWeakSolutionOn (fun x ↦ a x + (show Mat d from fun i j ↦ K i j x)) D p 0 := by
    apply (SpontaneousStochasticity.Perturb.perturb_skew_divergence hd.1 hd.2.1 K hskew
      0 p a 0 ha.1 MemLp.zero').2
    intro φ
    have h1 := hv φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h1
    have haI (ψ : H1Function D) := LocalStability.integrable_vecDot_matVecMul ha.1
      ψ.grad_memVectorL2 φ.toH1Function.grad_memVectorL2
    have hs (x : Vec d) : vecDot (matVecMul (a x) (p.grad x)) (φ.toH1Function.grad x) =
        vecDot (matVecMul (a x) (v.grad x)) (φ.toH1Function.grad x) +
        vecDot (matVecMul (a x) (w.toH1Function.grad x)) (φ.toH1Function.grad x) := by
      change vecDot (matVecMul (a x) (v.grad x + w.toH1Function.grad x)) _ = _
      rw [matVecMul_add, vecDot_add_left]
    rw [show (∫ x in D, vecDot (matVecMul (a x) (p.grad x)) (φ.toH1Function.grad x)) = _
      from integral_congr_ae (.of_forall hs), integral_add (haI v) (haI w.toH1Function),
      h1, zero_add, hweq φ]
    exact congrArg Neg.neg (integral_congr_ae (hload.symm.mono fun x hx ↦
      congrArg (fun f ↦ vecDot f (φ.toH1Function.grad x)) hx))
  have hpb : IsDivFormWeakSolutionOn b D p 0 := by
    intro φ
    refine (integral_congr_ae ?_).trans (hp φ)
    filter_upwards [hab] with x hx
    have he : (extendCube h.1.1 x : Mat d) = (fun i j ↦ K i j x) :=
      (congrFun hH x).symm
    rw [hx, he]
  exact hpae.symm.trans (FirstOrder.osa_toL2_solution hD hd hb ξ hpb hpbc).symm

end QuenchedIntermittency.Flat
