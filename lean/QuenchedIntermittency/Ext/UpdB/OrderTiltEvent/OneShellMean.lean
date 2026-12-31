module

public import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Prelim.Shell.Solution
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # The mean of a random one-shell solution

Section 11, Step 6c. The gradient of the Dirichlet solution on `U` with forcing `j ξ` is a
measurable function of the shell `j` with values in `L²(U)`. If the mean of a random shell `g` is a
shell field `f`, then the mean of the gradient with forcing `g ξ` is the gradient with forcing
`f ξ`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal Topology RealInnerProductSpace

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} {U : Set (Vec d)}

/-- The forcing `j ξ` is a continuous function of the shell `j` with values in `L²(U)`. -/
theorem continuous_oneShellForcing_shell (hU : Bornology.IsBounded U) (hUm : MeasurableSet U)
    (ξ : Vec d) : Continuous fun j : ShellField d ↦ oneShellForcing hU j ξ := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  let F (j : ShellField d) : C(Vec d, HilbertVec d) :=
    ⟨fun x ↦ HilbertVec.ofVec (matVecMul (j x) ξ),
      (HilbertVec.ofVecL d).continuous.comp (continuous_oneShellForcing j ξ)⟩
  have hF : Continuous F := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hc : Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
      ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
    exact (HilbertVec.ofVecL d).continuous.comp (hc.matrix_mulVec continuous_const)
  refine continuous_iff_continuousAt.2 fun j ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨c, hc⟩ : ∃ c : NNReal, c =
    measureUnivNNReal (volumeMeasureOn U) ^ ((2 : ℝ≥0∞).toReal)⁻¹ := ⟨_, rfl⟩
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hF.tendsto j))
    (closure U) hU.isCompact_closure
  have h' := (Metric.tendstoUniformlyOn_iff.1 h) (ε / (c + 1)) (by positivity)
  filter_upwards [h'] with i hi
  rw [dist_eq_norm]
  have hb : ∀ᵐ x ∂volume.restrict U,
      ‖(oneShellForcing hU i ξ - oneShellForcing hU j ξ : HilbertVectorL2 U) x‖ ≤ ε / (c + 1) := by
    filter_upwards [Lp.coeFn_sub (oneShellForcing hU i ξ) (oneShellForcing hU j ξ),
      coeFn_oneShellForcing hU i ξ, coeFn_oneShellForcing hU j ξ, ae_restrict_mem hUm]
      with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, h2, h3, ← dist_eq_norm, dist_comm]
    exact (hi x (subset_closure hx)).le
  refine (Lp.norm_le_of_ae_bound (by positivity) hb).trans_lt ?_
  rw [← NNReal.coe_rpow, ← hc, mul_div_assoc', div_lt_iff₀ (by positivity)]
  linarith only [hε]

/-- The gradient of the Dirichlet solution with forcing `j ξ` is a strongly measurable function of
the shell. -/
theorem stronglyMeasurable_oneShellGrad [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (ξ : Vec d) :
    StronglyMeasurable fun j : ShellField d ↦ oneShellGrad hU j ξ := by
  obtain ⟨T, -, hT⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
    (isUniformlyElliptic_one U)
  have h := T.continuous.comp (continuous_oneShellForcing_shell hU.2.1 hU.1.measurableSet ξ)
  refine (h.congr fun j ↦ ?_).stronglyMeasurable
  exact hT _

/-- **The mean of the solution is the solution of the mean.** -/
theorem integral_oneShellGrad_eq [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {g : Ω → ShellField d} (hg : Measurable g) (ξ : Vec d)
    (hG : MemLp (fun ω ↦ oneShellForcing hU.2.1 (g ω) ξ) 2 Q) {f : ShellField d}
    (hf : ∀ x i m, Integrable (fun ω ↦ g ω x i m) Q ∧ f x i m = ∫ ω, g ω x i m ∂Q) :
    ∫ ω, oneShellGrad hU (g ω) ξ ∂Q = oneShellGrad hU f ξ := by
  obtain ⟨T, -, hT⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
    (isUniformlyElliptic_one U)
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  let G (ω : Ω) : HilbertVectorL2 U := oneShellForcing hU.2.1 (g ω) ξ
  have hTg (j : ShellField d) : oneShellGrad hU j ξ = T (oneShellForcing hU.2.1 j ξ) := (hT _).symm
  simp only [hTg]
  rw [T.integral_comp_comm (hG.integrable one_le_two)]
  congr 1
  refine ext_inner_left ℝ fun h ↦ ?_
  let V (x : Vec d) (ω : Ω) : HilbertVec d := HilbertVec.ofVec (matVecMul (g ω x) ξ)
  have hV (ω : Ω) : (G ω : Vec d → HilbertVec d) =ᵐ[volume.restrict U] fun x ↦ V x ω :=
    coeFn_oneShellForcing hU.2.1 (g ω) ξ
  have hVm : Measurable (Function.uncurry V) := by
    have hc : Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
      ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
    exact ((HilbertVec.ofVecL d).continuous.comp (hc.matrix_mulVec continuous_const)).measurable.comp
      ((hg.comp measurable_snd).prodMk measurable_fst)
  have hm : AEStronglyMeasurable (Function.uncurry fun x ω ↦ ⟪h x, V x ω⟫)
      ((volume.restrict U).prod Q) :=
    (continuous_inner.measurable.comp (((Lp.stronglyMeasurable h).measurable.comp
      measurable_fst).prodMk hVm)).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun x ω ↦ ⟪h x, V x ω⟫) ((volume.restrict U).prod Q) := by
    refine (integrable_prod_iff' hm).2 ⟨.of_forall fun ω ↦ ?_, ?_⟩
    · exact (L2.integrable_inner h (G ω)).congr ((hV ω).mono fun x hx ↦ by
        change ⟪h x, G ω x⟫ = ⟪h x, V x ω⟫
        rw [hx])
    · refine ((integrable_const (‖h‖ ^ 2)).add (hG.integrable_norm_pow two_ne_zero)).mono'
        hm.norm.prod_swap.integral_prod_right' (.of_forall fun ω ↦ ?_)
      have hsq (F : HilbertVectorL2 U) : Integrable (fun x ↦ ‖F x‖ ^ 2) (volume.restrict U) ∧
          ∫ x in U, ‖F x‖ ^ 2 = ‖F‖ ^ 2 := by
        refine ⟨(Lp.memLp F).integrable_norm_pow two_ne_zero, ?_⟩
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Pi.add_apply,
        ← (hsq h).2, ← (hsq (G ω)).2, ← integral_add (hsq h).1 (hsq (G ω)).1]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((hsq h).1.add (hsq (G ω)).1) ((hV ω).mono fun x hx ↦ ?_)
      change ‖⟪h x, V x ω⟫‖ ≤ ‖h x‖ ^ 2 + ‖G ω x‖ ^ 2
      rw [hx]
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith only [sq_nonneg (‖h x‖ - ‖V x ω‖), sq_nonneg (‖h x‖), sq_nonneg (‖V x ω‖)]
  rw [← integral_inner (hG.integrable one_le_two)]
  calc ∫ ω, ⟪h, G ω⟫ ∂Q = ∫ ω, (∫ x in U, ⟪h x, V x ω⟫) ∂Q := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        change ⟪h, G ω⟫ = _
        rw [L2.inner_def]
        exact integral_congr_ae ((hV ω).mono fun x hx ↦ by simp only [hx])
    _ = ∫ x in U, ∫ ω, ⟪h x, V x ω⟫ ∂Q := (integral_integral_swap hint).symm
    _ = ∫ x in U, ⟪h x, HilbertVec.ofVec (matVecMul (f x) ξ)⟫ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have e (A : Mat d) : ⟪h x, HilbertVec.ofVec (matVecMul A ξ)⟫ =
            ∑ i, (h x).toVec i * ∑ m, A i m * ξ m := by
          rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec]
          rfl
        simp only [V, e]
        rw [integral_finsetSum _ fun i _ ↦ (integrable_finsetSum _ fun m _ ↦
          ((hf x i m).1.mul_const _)).const_mul _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ (hf x i m).1.mul_const _]
        simp only [integral_mul_const, (hf x i _).2]
    _ = ⟪h, oneShellForcing hU.2.1 f ξ⟫ := by
        rw [L2.inner_def]
        exact integral_congr_ae ((coeFn_oneShellForcing hU.2.1 f ξ).mono fun x hx ↦ by
          simp only [hx])

end QuenchedIntermittency.OrderTiltEvent
