module

public import QuenchedIntermittency.Flat.Analytic.Step3.Perturbation
public import QuenchedIntermittency.Flat.Analytic.Step1.Operator
public import QuenchedIntermittency.Flat.Analytic.Step1.Bridge
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import AnomalousScaling.Prelim.HomogDet.Transport
import SpontaneousStochasticity.Perturb.SkewDivergence
import IntermittentField.Inviscid.Measure.Total

/-! # The equation for the finite-viscosity fixed-point approximations

The zero-trace representative of `T_k(h) z` solves the equation with coefficient
`a + h` and load `(z - T_k(h) z) ∇·h`, by SS Lemma 4.10. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Frozen.Section24
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- On the open cube, the Sobolev representative of `T_R(h) z` solves the perturbed
equation with load `(z - T_R(h) z) ∇·h` whenever `R` represents the Step 1 solutions. -/
theorem qiflatS3_exists_perturbed_solution
    {a : CoeffField d} {ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a}
    {C θ : ℝ} {R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d}
    (hR : ∀ g, ∃ v, QIS1Rep a ha C θ g v ∧ ∀ x : qiholder_Dbar d, R g x = v x)
    (h : SkewC2 d) (H : UnitCubeSkewW2Infinity d)
    (hH : H.toLInfSkewMatrixFieldOn.1.1 = extendCube h.1.1)
    (hD : ∀ x (hx : x ∈ Metric.ball (0 : Vec d) (1 / 2)) (i : Fin d),
      H.firstDeriv x (basisVec i) = h.1.2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ i)
    (z : qiLittleHolder d) :
    ∃ w : H10Function (cube (0 : Vec d) 0),
      w.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        (fun x ↦ qiflatA_T R h z (qiflatS1_clamp x)) ∧
      IsDivFormWeakSolutionOn (fun x ↦ a x + (extendCube h.1.1 x : Mat d)) (cube (0 : Vec d) 0)
        w.toH1Function (qiflatS1_field (qiflatA_mulDiv d h (z - qiflatA_T R h z))) := by
  let D := cube (0 : Vec d) 0
  let g := qiflatA_mulDiv d h z
  let zR := qiflatA_T R h z
  let G := qiflatA_mulDiv d h (z - zR)
  obtain ⟨w, hw, hwEq⟩ := qiflatS1_exists_h10 a ha g
  obtain ⟨v, hv, hRv⟩ := hR g
  have hopen : IsOpen D := (cube_isDomain (0 : Vec d) 0).1
  have hbounded : Bornology.IsBounded D := (cube_isDomain (0 : Vec d) 0).2.1
  have hmem {x : Vec d} (hx : x ∈ D) : x ∈ qiholder_Dbar d :=
    Metric.ball_subset_closedBall (IntermittentField.ivmeasA_cube_zero ▸ hx)
  have he : w.toFun =ᵐ[volume.restrict D] fun x ↦ zR (qiflatS1_clamp x) := by
    refine hw.trans (hv.1.symm.trans ?_)
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hc : qiflatS1_clamp x = (⟨x, hmem hx⟩ : qiholder_Dbar d) :=
      Subtype.ext (qiflatS1_clamp_of_mem (hmem hx))
    have hzR : zR = R g := qiflatA_T_apply R h z
    rw [hc, hzR]
    exact (hRv ⟨x, hmem hx⟩).symm
  have hdom : (cubeDomain (originCube d 0)).carrier = D :=
    (cubeDomain_coe _).trans (cube_zero_eq 0).symm
  let K (i j : Fin d) : W1pFunction D ∞ :=
    { toFun := fun x ↦ extendCube h.1.1 x i j
      grad := fun x m ↦ H.firstDeriv x (basisVec m) i j
      memLp := by
        simpa only [hdom, MemLpOn, volumeMeasureOn, ← hH] using H.toLInfSkewMatrixFieldOn.1.2 i j
      gradMemLp := fun m ↦ by
        simpa only [hdom, MemLpOn, volumeMeasureOn] using H.firstDeriv_memLp m i j
      hasWeakGradient := fun m ↦ by
        simpa only [hdom, ← hH] using H.hasWeakPartialDeriv_value m i j }
  have hskew : ∀ᵐ x ∂volume.restrict D, matTranspose (fun i j ↦ K i j x) =
      -(show Mat d from fun i j ↦ K i j x) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hc := hmem hx
    refine Matrix.ext fun i j ↦ ?_
    change extendCube h.1.1 x j i = -extendCube h.1.1 x i j
    simpa only [extendCube, hc, dite_eq_left] using h.2.1 ⟨x, hc⟩ j i
  have hload : qiflatS1_field g =ᵐ[volume.restrict D]
      fun x ↦ qiflatS1_field G x + (w.toFun x - 0) • (fun j ↦ ∑ i, (K i j).grad x i) := by
    filter_upwards [he, ae_restrict_mem hopen.measurableSet] with x hwx hx
    have hc : qiflatS1_clamp x = (⟨x, hmem hx⟩ : qiholder_Dbar d) :=
      Subtype.ext (qiflatS1_clamp_of_mem (hmem hx))
    have hb : x ∈ Metric.ball (0 : Vec d) (1 / 2) := IntermittentField.ivmeasA_cube_zero ▸ hx
    funext j
    have hdiv : (∑ i, (K i j).grad x i) = qiflatA_div d h j (qiflatS1_clamp x) := by
      rw [hc]
      change _ = qiflatA_divX h j ⟨x, hmem hx⟩
      rw [qiflatA_divX_apply, qiflatA_divFun]
      exact Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun (hD x hb i) i) j
    change g j (qiflatS1_clamp x) =
      G j (qiflatS1_clamp x) + (w.toFun x - 0) * (∑ i, (K i j).grad x i)
    rw [hwx, hdiv, sub_zero]
    change (qiflatA_mulDiv d h z) j (qiflatS1_clamp x) =
      (qiflatA_mulDiv d h (z - zR)) j (qiflatS1_clamp x) + _
    simp only [qiflatA_mulDiv_apply, qiholder_littleMul_apply]
    change _ = (z (qiflatS1_clamp x) - zR (qiflatS1_clamp x)) * _ + _
    ring
  refine ⟨w, he, ?_⟩
  apply (SpontaneousStochasticity.Perturb.perturb_skew_divergence hopen hbounded K hskew 0
    w.toH1Function a (qiflatS1_field G) ha.1 (qiflatS1_memLp G)).2
  intro φ
  rw [← integral_congr_ae (hload.mono fun x hx ↦ congrArg (fun g ↦ vecDot g (φ.toH1Function.grad x)) hx)]
  exact hwEq φ

end QuenchedIntermittency.Flat
