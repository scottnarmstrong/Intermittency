module

public import AnomalousScaling.Fresh.Shell.Matrix
import QuenchedIntermittency.Separation.Direction.Dual
import QuenchedIntermittency.Separation.Direction.Fubini
import QuenchedIntermittency.Separation.Direction.Moments
import QuenchedIntermittency.Separation.Direction.Pairing
import AnomalousScaling.Fresh.Cov.CubeMoments

/-! # Expectations through the Dirichlet solution map (`08-separation.tex:46-50`)

If `f(x) = E[g_0(x) Z]` for a shell field `f` and `Z ∈ L²`, then `E[Ψ^g_{□_l}(y) Z] = Ψ^f_{□_l}(y)`
almost everywhere in `□_l` (everywhere, by continuity: `Continuity.lean`). The proof moves the
expectation through the pairing `⟪h, ∇F(□_l, 0, jξ; I)⟫ = ∫ (jξ)·T h` (self-adjointness of the
solution operator) and the pairing `⟪1_S e_i, ∇F⟫ = ∫_S Ψ_{i·}`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling AnomalousScaling.Fresh
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped RealInnerProductSpace

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Joint measurability of `(y, ω) ↦ g_ω(0)(y)_{km}`. -/
theorem qidir_measurable_shell_uncurry {Ω' : Type*} [MeasurableSpace Ω'] {g : Ω' → ℤ → ShellField d}
    (hg : Measurable g) (k m : Fin d) :
    Measurable (fun p : Vec d × Ω' ↦ (g p.2 0) p.1 k m) := by
  have hc : Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
  have h : Measurable fun p : Vec d × Ω' ↦ (g p.2 0, p.1) :=
    (((measurable_pi_apply 0).comp (hg.comp measurable_snd)).prodMk measurable_fst)
  exact ((measurable_pi_apply m).comp ((measurable_pi_apply k).comp (hc.measurable.comp h)))

omit [NeZero d] in
/-- A shell field is bounded on a bounded set, so its pairing with an integrable field is integrable. -/
theorem qidir_integrable_shell_mul {U : Set (Vec d)} (hUm : MeasurableSet U) (hU : Bornology.IsBounded U) (j : ShellField d)
    (k m : Fin d) {V : Vec d → ℝ} (hV : Integrable V (volume.restrict U)) :
    Integrable (fun x ↦ V x * j x k m) (volume.restrict U) := by
  have hc : Continuous fun x ↦ j x k m := by
    exact (continuous_apply m).comp ((continuous_apply k).comp j.1.1.continuous)
  obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  refine hV.mul_bdd hc.aestronglyMeasurable (c := C)
    (ae_restrict_of_forall_mem hUm fun x hx ↦ hC x (subset_closure hx))

/-- **Expectations commute with the Dirichlet solution map** (a.e. form, general bounded open `U`):
if `f(x)_{km} = E[g_0(x)_{km} Z]`, then `E[Ψ^g_U(y)_{im} Z] = Ψ^f_U(y)_{im}` for a.e. `y ∈ U`, provided
the entries of `Ψ^g_U(y)` have second moment at most `B₁` and are jointly measurable. -/
theorem qidir_expect_ae_gen (Mg : ABKModel d) {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {g : Ω' → ℤ → ShellField d} (hg : Measurable g) (hmap : P'.map g = Mg.P.toMeasure) (B1 : ℝ)
    (hbA : ∀ y ∈ U, ∀ i m : Fin d, MemLp (fun ω ↦ oneShellMatrix hU (g ω 0) y i m) 2 P' ∧
      (∫ ω, oneShellMatrix hU (g ω 0) y i m ^ 2 ∂P') ≤ B1)
    (hmA : ∀ i m : Fin d,
      Measurable (Function.uncurry fun (y : Vec d) (ω : Ω') ↦ oneShellMatrix hU (g ω 0) y i m))
    {Z : Ω' → ℝ} (hZm : Measurable Z) (hZ : MemLp Z 2 P') (f : ShellField d)
    (hf : ∀ x k m, f x k m = ∫ ω, (g ω 0) x k m * Z ω ∂P') (i m : Fin d) :
    (fun y ↦ ∫ ω, oneShellMatrix hU (g ω 0) y i m * Z ω ∂P') =ᵐ[volume.restrict U]
      fun y ↦ oneShellMatrix hU f y i m := by
  obtain ⟨T, -, hTs, hTj⟩ := qidir_exists_solutionOperator hU
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max (max 32 B1) (∫ ω, Z ω ^ 2 ∂P') := ⟨_, rfl⟩
  have hZB : (∫ ω, Z ω ^ 2 ∂P') ≤ B := hBdef ▸ le_max_right _ _
  have hBG : (32 : ℝ) ≤ B := hBdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hBA : B1 ≤ B := hBdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hUm : MeasurableSet U := hU.1.measurableSet
  have hUfin : volume U < ⊤ := hU.2.1.measure_lt_top
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUfin.ne
  have hbG : ∀ (x : Vec d) (k : Fin d), MemLp (fun ω ↦ (g ω 0) x k m) 2 P' ∧
      (∫ ω, ((g ω 0) x k m) ^ 2 ∂P') ≤ B := fun x k ↦
    ⟨(qidir_shell_sq Mg hg hmap x k m).1, (qidir_shell_sq Mg hg hmap x k m).2.trans hBG⟩
  have key : ∀ S : Set (Vec d), MeasurableSet S → S ⊆ U →
      ∫ y in S, (∫ ω, oneShellMatrix hU (g ω 0) y i m * Z ω ∂P') =
        ∫ y in S, oneShellMatrix hU f y i m := by
    intro S hS hSU
    obtain ⟨h, hh⟩ := qidir_exists_indicator_field hU hS hSU i
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.2 ((measure_mono hSU).trans_lt hUfin).ne
    have hE1 : ∫ ω, ⟪h, oneShellGrad hU (g ω 0) (Pi.single m 1)⟫ * Z ω ∂P' =
        ∫ y in S, (∫ ω, oneShellMatrix hU (g ω 0) y i m * Z ω ∂P') := by
      simp_rw [hh]
      have := (qidir_fubini (ν := volume.restrict S) (P := P')
        (F := fun y ω ↦ oneShellMatrix hU (g ω 0) y i m) (hmA i m) (B := B)
        ((ae_restrict_of_forall_mem hS fun y hy ↦ hbA y (hSU hy) i m).mono fun y hy ↦
          ⟨hy.1, hy.2.trans hBA⟩) hZm hZ hZB (v := fun _ ↦ 1) measurable_const
        (integrable_const 1)).2
      simpa using this
    have hE2 : ∫ ω, ⟪h, oneShellGrad hU (g ω 0) (Pi.single m 1)⟫ * Z ω ∂P' =
        ⟪h, oneShellGrad hU f (Pi.single m 1)⟫ := by
      simp_rw [qidir_inner_oneShellGrad hU T hTs hTj h _ m]
      have hVm : ∀ k : Fin d, Measurable fun x ↦ (T h x).toVec k := fun k ↦
        ((measurable_pi_apply k).comp
          (HilbertVec.continuousLinearEquivVec d).continuous.measurable).comp
          (Lp.stronglyMeasurable (T h)).measurable
      have hVi : ∀ k : Fin d, Integrable (fun x ↦ (T h x).toVec k) (volume.restrict U) := fun k ↦ by
        let L : HilbertVec d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
          (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
        exact (L.comp_memLp' (Lp.memLp (T h))).integrable one_le_two
      rw [qidir_fubini_sum (ν := volume.restrict U) (P := P') Finset.univ
        (F := fun k x ω ↦ (g ω 0) x k m) (v := fun k x ↦ (T h x).toVec k)
        (fun k ↦ qidir_measurable_shell_uncurry hg k m) (B := B)
        (fun k ↦ .of_forall fun x ↦ hbG x k) hZm hZ hZB hVm hVi
        (fun k ω ↦ qidir_integrable_shell_mul hUm hU.2.1 (g ω 0) k m (hVi k))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hf]
    rw [← hE1, hE2, hh f m]
  have hRint : Integrable (fun y ↦ ∫ ω, oneShellMatrix hU (g ω 0) y i m * Z ω ∂P') (volume.restrict U) := by
    refine (integrable_const B).mono' ?_ ?_
    · exact ((hmA i m).mul (hZm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem hUm fun y hy ↦ ?_
      rw [Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      have := AnomalousScaling.Fresh.abs_integral_mul_le_of_sq_le (hbA y hy i m).1 hZ
        ((hbA y hy i m).2.trans hBA) hZB
      simpa only [norm_mul, abs_mul, Real.norm_eq_abs] using this
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict U)
    (fun s _ _ ↦ hRint.integrableOn) (fun s _ _ ↦
      ((memLp_oneShellMatrix hU f i m).integrable one_le_two).integrableOn) fun s hs _ ↦ ?_
  rw [Measure.restrict_restrict hs]
  exact key (s ∩ U) (hs.inter hUm) Set.inter_subset_right

end QuenchedIntermittency.Separation
