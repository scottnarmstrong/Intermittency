module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_gaussianSpace

/-! # The Gaussian space of a centred Gaussian process (`08-separation.tex:42-46`)

For a process `g` the Gaussian space is the closed linear span in `L²(P)` of the values `g t`.  If
`g` is a centred Gaussian process, every element `Z` of that space is a centred Gaussian variable of
variance `‖Z‖²`, and any two elements are jointly Gaussian. -/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace QuenchedIntermittency.Separation

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : T → Ω → ℝ}

/-- The values of the process lie in its Gaussian space. -/
theorem qicm_toLp_mem_gaussianSpace {t : T} (ht : MemLp (g t) 2 P) :
    ht.toLp (g t) ∈ qicm_gaussianSpace g P :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, ht.coeFn_toLp⟩)

/-- A finite linear combination of functions of the Gaussian space lies in it. -/
theorem qicm_toLp_sum_mem_gaussianSpace {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 P) (h : ∀ i ∈ s, (hf i).toLp (f i) ∈ qicm_gaussianSpace g P)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) (e : ∀ ω, Y ω = ∑ i ∈ s, c i * f i ω) :
    hY.toLp Y ∈ qicm_gaussianSpace g P := by
  have : hY.toLp Y = ∑ i ∈ s, c i • (hf i).toLp (f i) := by
    refine Lp.ext (hY.coeFn_toLp.trans ?_)
    have h1 : ∀ᵐ ω ∂P, ∀ i ∈ s, (c i • (hf i).toLp (f i) : Lp ℝ 2 P) ω = c i * f i ω := by
      refine (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (c i) ((hf i).toLp (f i)), (hf i).coeFn_toLp] with ω a b
      rw [a, Pi.smul_apply, b, smul_eq_mul]
    filter_upwards [h1, Lp.coeFn_finsetSum s fun i ↦ c i • (hf i).toLp (f i)] with ω a b
    rw [e, b, Finset.sum_apply]
    exact (Finset.sum_congr rfl a).symm
  rw [this]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (h i hi)

private theorem qicm_charFun_of_mem_span (hg : IsGaussianProcess g P)
    (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0) {Z : Lp ℝ 2 P}
    (hZ : Z ∈ Submodule.span ℝ {Z : Lp ℝ 2 P | ∃ t, (Z : Ω → ℝ) =ᵐ[P] g t}) (u : ℝ) :
    ∫ ω, cexp ((u * Z ω : ℝ) * I) ∂P = cexp (-(u ^ 2 * ‖Z‖ ^ 2 / 2 : ℝ)) := by
  have := hg.isProbabilityMeasure
  have hrep : ∃ c : T →₀ ℝ, (Z : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ t ∈ c.support, c t * g t ω := by
    suffices ∃ c : T →₀ ℝ, (Z : Ω → ℝ) =ᵐ[P] fun ω ↦ c.sum fun t a ↦ a * g t ω from this
    induction hZ using Submodule.span_induction with
    | mem Y hY =>
        obtain ⟨t, ht⟩ := hY
        exact ⟨Finsupp.single t 1, ht.trans (.of_forall fun ω ↦ by simp)⟩
    | zero => exact ⟨0, (Lp.coeFn_zero ℝ 2 P).trans (.of_forall fun ω ↦ by simp)⟩
    | add Y₁ Y₂ _ _ h₁ h₂ =>
        classical
        obtain ⟨c₁, h₁⟩ := h₁
        obtain ⟨c₂, h₂⟩ := h₂
        refine ⟨c₁ + c₂, (Lp.coeFn_add Y₁ Y₂).trans ?_⟩
        filter_upwards [h₁, h₂] with ω e₁ e₂
        rw [Pi.add_apply, e₁, e₂, Finsupp.sum_add_index' (by simp) (by intros; ring)]
    | smul a Y _ h =>
        obtain ⟨c, h⟩ := h
        refine ⟨a • c, (Lp.coeFn_smul a Y).trans ?_⟩
        filter_upwards [h] with ω e
        rw [Pi.smul_apply, e, Finsupp.sum_smul_index (by simp), smul_eq_mul, Finsupp.mul_sum]
        simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := hrep
  let L : (c.support → ℝ) →L[ℝ] ℝ := ∑ t : c.support, c t • ContinuousLinearMap.proj t
  have hL : (fun ω ↦ L (c.support.restrict (g · ω))) =
      fun ω ↦ ∑ t ∈ c.support, c t * g t ω := by
    funext ω
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
    exact Finset.sum_coe_sort c.support fun t ↦ c t * g t ω
  have hG : HasGaussianLaw (Z : Ω → ℝ) P :=
    (((hg.hasGaussianLaw c.support).map L).congr (Y := (Z : Ω → ℝ))
      (by rw [Function.comp_def, hL]; exact hc.symm))
  have h0 : ∫ ω, Z ω ∂P = 0 := by
    rw [integral_congr_ae hc, integral_finsetSum]
    · exact Finset.sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hg0, mul_zero]
    · exact fun t _ ↦ ((hg.hasGaussianLaw_eval t).integrable).const_mul _
  have hvar : Var[(Z : Ω → ℝ); P] = ‖Z‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (Lp.aestronglyMeasurable Z).aemeasurable h0,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [pow_two])
  have h1 : ∫ ω, cexp ((u * Z ω : ℝ) * I) ∂P = charFun (P.map Z) u := by
    rw [charFun_apply_real, integral_map (Lp.aestronglyMeasurable Z).aemeasurable (by fun_prop)]
    simp
  rw [h1, hG.map_eq_gaussianReal, h0, hvar, charFun_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1
  push_cast
  ring

/-- Every element of the Gaussian space is a centred Gaussian variable of variance `‖Z‖²`. -/
theorem qicm_hasLaw_of_mem_gaussianSpace (hg : IsGaussianProcess g P)
    (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0) {Z : Lp ℝ 2 P} (hZ : Z ∈ qicm_gaussianSpace g P) :
    HasLaw (Z : Ω → ℝ) (gaussianReal 0 (‖Z‖₊ ^ 2)) P := by
  have := hg.isProbabilityMeasure
  have hm : ∀ Y : Lp ℝ 2 P, AEMeasurable (Y : Ω → ℝ) P :=
    fun Y ↦ (Lp.aestronglyMeasurable Y).aemeasurable
  have hint : ∀ (u : ℝ) (Y : Lp ℝ 2 P), Integrable (fun ω ↦ cexp ((u * Y ω : ℝ) * I)) P := by
    intro u Y
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦ by rw [norm_exp_ofReal_mul_I])
    exact (Complex.continuous_exp.comp (by fun_prop : Continuous fun a : ℝ ↦ ((u * a : ℝ) : ℂ) * I)
      ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)
  have hcont : ∀ u : ℝ, Continuous fun Y : Lp ℝ 2 P ↦ ∫ ω, cexp ((u * Y ω : ℝ) * I) ∂P := by
    intro u
    refine (LipschitzWith.of_dist_le_mul (K := ‖u‖₊) fun Y Y' ↦ ?_).continuous
    have hpt : ∀ a b : ℝ, ‖cexp ((u * a : ℝ) * I) - cexp ((u * b : ℝ) * I)‖ ≤ ‖u‖ * ‖a - b‖ := by
      intro a b
      have e : cexp ((u * a : ℝ) * I) - cexp ((u * b : ℝ) * I)
          = cexp ((u * b : ℝ) * I) * (cexp (I * (u * (a - b) : ℝ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← norm_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have hL1 : ∫ ω, ‖(Y - Y' : Lp ℝ 2 P) ω‖ ∂P ≤ ‖Y - Y'‖ := by
      rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _), Lp.norm_def,
        ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    rw [dist_eq_norm, dist_eq_norm, coe_nnnorm, ← integral_sub (hint u Y) (hint u Y')]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL1 (norm_nonneg u))
    rw [← integral_const_mul]
    refine integral_mono_ae ((hint u Y).sub (hint u Y')).norm
      (((Lp.memLp (Y - Y')).integrable (by norm_num)).norm.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub Y Y'] with ω hω
    rw [hω]
    exact hpt _ _
  have hclosed : IsClosed {Y : Lp ℝ 2 P | ∀ u : ℝ,
      ∫ ω, cexp ((u * Y ω : ℝ) * I) ∂P = cexp (-(u ^ 2 * ‖Y‖ ^ 2 / 2 : ℝ))} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_eq (hcont u) (by fun_prop)
  have hchar := closure_minimal (fun Y hY u ↦ qicm_charFun_of_mem_span hg hg0 hY u) hclosed
    (show Z ∈ closure _ from hZ)
  refine ⟨hm Z, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have h1 : charFun (P.map Z) u = ∫ ω, cexp ((u * Z ω : ℝ) * I) ∂P := by
    rw [charFun_apply_real, integral_map (hm Z) (by fun_prop)]
    simp
  rw [h1, hchar u, charFun_gaussianReal]
  congr 1
  simp only [NNReal.coe_pow, coe_nnnorm]
  push_cast
  ring

/-- Two elements of the Gaussian space are jointly Gaussian. -/
theorem qicm_hasGaussianLaw_prod (hg : IsGaussianProcess g P) (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0)
    {Z W : Lp ℝ 2 P} (hZ : Z ∈ qicm_gaussianSpace g P) (hW : W ∈ qicm_gaussianSpace g P) :
    HasGaussianLaw (fun ω ↦ (Z ω, W ω)) P := by
  have hm : AEMeasurable (fun ω ↦ (Z ω, W ω)) P :=
    (Lp.aestronglyMeasurable Z).aemeasurable.prodMk (Lp.aestronglyMeasurable W).aemeasurable
  refine { aemeasurable := hm, isGaussian_map := isGaussian_of_map_eq_gaussianReal fun L ↦ ?_ }
  set Y : Lp ℝ 2 P := L (1, 0) • Z + L (0, 1) • W with hY
  have hYm : Y ∈ qicm_gaussianSpace g P :=
    add_mem (Submodule.smul_mem _ _ hZ) (Submodule.smul_mem _ _ hW)
  refine ⟨0, ‖Y‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hm,
    ← (qicm_hasLaw_of_mem_gaussianSpace hg hg0 hYm).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [Lp.coeFn_add (L (1, 0) • Z) (L (0, 1) • W), Lp.coeFn_smul (L (1, 0)) Z,
    Lp.coeFn_smul (L (0, 1)) W] with ω h1 h2 h3
  have hsplit : (Z ω, W ω) = Z ω • ((1, 0) : ℝ × ℝ) + W ω • ((0, 1) : ℝ × ℝ) := by
    simp
  rw [Function.comp_apply, hsplit, map_add, map_smul, map_smul, hY, h1, Pi.add_apply, h2, h3]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end QuenchedIntermittency.Separation
