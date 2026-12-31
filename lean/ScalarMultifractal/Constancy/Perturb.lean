module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import IntermittentField.Frozen.Defs.l2OnUnitCube
public import QuenchedIntermittency.Flat.Analytic.Setup.Operators
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_field
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Inviscid.Measure.Total
import QuenchedIntermittency.Flat.Analytic.Step1.Data
import QuenchedIntermittency.Flat.Analytic.Step1.Solution
import QuenchedIntermittency.Flat.Analytic.Step3.Perturbation
import SpontaneousStochasticity.Perturb.SkewDivergence

/-! # The solution for a perturbed drift as a solution of the reference equation (Lemma 10.4)

Source: `sections/10-typical.tex:78-84`. If `z` is the solution of the Dirichlet problem for the
coefficient `a + h`, with `h` skew, then `z` solves the problem for `a` with the same boundary data
and the load `z ∇·h`. Hence the gradient of `z` is an affine function of `z ∇·h`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open QuenchedIntermittency QuenchedIntermittency.Flat
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Frozen.Section24
open DivergenceFormProcess.Form
open scoped ENNReal

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

/-- The entries of a skew perturbation as Lipschitz functions on the cube, with the divergence
of its columns. -/
private theorem exists_entries (h : SkewC2 d) :
    ∃ K : Fin d → Fin d → W1pFunction (cube (0 : Vec d) 0) ∞, ∀ x ∈ cube (0 : Vec d) 0,
      (Matrix.of fun i j ↦ K i j x) = (extendCube h.1.1 x : Mat d) ∧
      (∀ i j, K j i x = -K i j x) ∧
      ∀ j, ∑ i, (K i j).grad x i = qiflatA_div d h j (qiflatS1_clamp x) := by
  obtain ⟨H, hH, hD⟩ := qiflatS3_exists_unit_skew h
  have hdom : (cubeDomain (originCube d 0)).carrier = cube (0 : Vec d) 0 :=
    (cubeDomain_coe _).trans (cube_zero_eq 0).symm
  refine ⟨fun i j ↦ ⟨fun x ↦ H.toLInfSkewMatrixFieldOn.1.1 x i j,
    fun x m ↦ H.firstDeriv x (basisVec m) i j, hdom ▸ H.toLInfSkewMatrixFieldOn.1.2 i j,
    fun m ↦ hdom ▸ H.firstDeriv_memLp m i j, fun m ↦ hdom ▸ H.hasWeakPartialDeriv_value m i j⟩, fun x hx ↦ ?_⟩
  have hb : x ∈ Metric.ball (0 : Vec d) (1 / 2) := ivmeasA_cube_zero ▸ hx
  have hc := Metric.ball_subset_closedBall hb
  refine ⟨congrFun hH x, fun i j ↦ ?_, fun j ↦ ?_⟩
  · change H.toLInfSkewMatrixFieldOn.1.1 x j i = -H.toLInfSkewMatrixFieldOn.1.1 x i j
    simpa only [hH, extendCube, hc, dite_eq_left] using h.2.1 ⟨x, hc⟩ j i
  · rw [show qiflatS1_clamp x = ⟨x, hc⟩ from Subtype.ext (qiflatS1_clamp_of_mem hc)]
    change _ = qiflatA_divX h j ⟨x, hc⟩
    rw [qiflatA_divX_apply, qiflatA_divFun]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun (hD x hb i) i) j

variable [NeZero d]

/-- **The perturbed solution solves the reference equation.** -/
theorem solutionZeroTrace_perturb {a b : CoeffField d}
    (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) (hb : IsUniformlyElliptic (cube (0 : Vec d) 0) b)
    (h : SkewC2 d) (hab : ∀ x ∈ cube (0 : Vec d) 0, b x = a x + (extendCube h.1.1 x : Mat d))
    (ξ : Vec d) {z : qiLittleHolder d}
    (hz : (fun x ↦ z (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) b hb ξ 0) :
    solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) b hb ξ 0 =
      solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) a ha ξ
        (l2OnUnitCube (qiflatS1_field (qiflatA_mulDiv d h z))) := by
  have hd := cube_isDomain (0 : Vec d) 0
  have hD := (compare_cube_domain (0 : Vec d) 0).1
  have hm := ae_restrict_mem (μ := volume) hd.1.measurableSet
  obtain ⟨K, hK⟩ := exists_entries h
  obtain ⟨u, -, hu, hg, hw⟩ := Weighted.exists_h1_of_isWeakSolution hD
    ((eq_solution_iff _ hd b hb ξ 0 _).1 rfl)
  have hw0 : IsDivFormWeakSolutionOn (fun x ↦ a x + (show Mat d from fun i j ↦ K i j x))
      (cube 0 0) u 0 := fun φ ↦ by
    refine (integral_congr_ae ?_).trans ((hw φ).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hm] with x hx
      rw [hab x hx, ← (hK x hx).1]
      rfl
    · filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) 0))] with x hx
      rw [hx]
  have hp := (SpontaneousStochasticity.Perturb.perturb_skew_divergence hd.1 hd.2.1 K
    (hm.mono fun x hx ↦ Matrix.ext fun i j ↦ (hK x hx).2.1 i j) 0 u a 0 ha.1 MemLp.zero').1 hw0
  have hload : l2OnUnitCube (qiflatS1_field (qiflatA_mulDiv d h z))
      =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ (0 : Vec d → Vec d) x + (u x - 0) • (fun j ↦ ∑ i, (K i j).grad x i) := by
    rw [l2OnUnitCube, dite_eq_left (qiflatS1_memLp _)]
    filter_upwards [(qiflatS1_memLp (qiflatA_mulDiv d h z)).coeFn_toLp, hu, hz, hm] with x h₁ h₂ h₃ hx
    rw [h₁]
    funext j
    change _ = 0 + (u.toFun x - 0) * _
    dsimp only
    rw [zero_add, sub_zero, (hK x hx).2.2 j, h₂]
    exact (qiholder_littleMul_apply _ _ _).trans (congrArg (· * _) h₃)
  refine (eq_solution_iff _ hd a ha ξ _ _).2 fun v ↦ ?_
  obtain ⟨ψ, -, hψ⟩ := ZeroTraceSobolev.exists_h10Function hD v
  have hψ' : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
      =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ψ.toH1Function.grad := by
    rw [← hψ]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  refine (integral_congr_ae ?_).trans ((hp ψ).trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hψ', hg] with x h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [hψ', hload] with x h₁ h₂
    rw [h₁, h₂]

end ScalarMultifractal.Constancy
