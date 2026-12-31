module

public import SpontaneousStochasticity.Killedgraph.Generator
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The Laplace transform of an orbit bounded by `c` is bounded by `c/λ`

For a strongly continuous contraction semigroup `S` on `L²(μ)` and a datum `f` with
`|S t f| ≤ c` a.e. for every `t`, the resolvent `S.resolvent λ f = ∫_{Ioi 0} e^{-λ t} S t f dt`
satisfies `|S.resolvent λ f| ≤ c/λ` a.e. (SS10:514). The set `{g ∈ L² | |g| ≤ c a.e.}` is closed
and convex, and `λ e^{-λ t} dt` is a probability measure on `(0, ∞)`. -/

public section

open MeasureTheory MarkovProcess.Semigroup Set Filter
open scoped NNReal ENNReal Topology

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem linf_convex (c : ℝ) :
    Convex ℝ {g : Lp ℝ 2 μ | ∀ᵐ x ∂μ, |g x| ≤ c} := by
  intro g hg h hh a b ha hb hab
  filter_upwards [hg, hh, Lp.coeFn_add (a • g) (b • h), Lp.coeFn_smul a g, Lp.coeFn_smul b h]
    with x h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc |a * g x + b * h x| ≤ |a * g x| + |b * h x| := abs_add_le _ _
    _ = a * |g x| + b * |h x| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * c + b * c := by gcongr
    _ = c := by rw [← add_mul, hab, one_mul]

private theorem linf_closed (c : ℝ) :
    IsClosed {g : Lp ℝ 2 μ | ∀ᵐ x ∂μ, |g x| ≤ c} := by
  refine isSeqClosed_iff_isClosed.1 fun g₁ g hg hlim ↦ ?_
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 fun n ↦ hg (ns n)] with x hx hb
  exact le_of_tendsto ((continuous_abs.tendsto _).comp hx) (Eventually.of_forall hb)

/-- The Laplace integral of an orbit bounded by `c` is bounded by `c/λ`. -/
theorem lrlinf_laplace_bound (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 μ))
    (lam : PositiveShift) (f : Lp ℝ 2 μ) {c : ℝ} (hc : ∀ t, ∀ᵐ x ∂μ, |S t f x| ≤ c) :
    ∀ᵐ x ∂μ, |S.resolvent lam f x| ≤ (lam : ℝ)⁻¹ * c := by
  have hl : (0 : ℝ) < lam := lam.2
  set ν : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
    (fun t ↦ ENNReal.ofReal ((lam : ℝ) * Real.exp (-(lam : ℝ) * t))) with hν
  have hint : ∫ t in Ioi (0 : ℝ), (lam : ℝ) * Real.exp (-(lam : ℝ) * t) = 1 := by
    rw [integral_const_mul, StronglyContinuousContractionSemigroup.integral_exp_neg_mul_Ioi_zero hl, mul_inv_cancel₀ hl.ne']
  have hmeas : Measurable fun t : ℝ ↦ ENNReal.ofReal ((lam : ℝ) * Real.exp (-(lam : ℝ) * t)) := by
    fun_prop
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal, hint, ENNReal.ofReal_one]
    · exact (exp_neg_integrableOn_Ioi 0 hl).const_mul _
    · exact Eventually.of_forall fun t ↦ by positivity
  have hcont : Continuous fun t : ℝ ↦ S (Real.toNNReal t) f := S.continuous_operator_toNNReal f
  have hmem : ∀ᵐ t ∂ν, S (Real.toNNReal t) f ∈ {g : Lp ℝ 2 μ | ∀ᵐ x ∂μ, |g x| ≤ c} :=
    Eventually.of_forall fun t ↦ hc _
  have hI : Integrable (fun t : ℝ ↦ S (Real.toNNReal t) f) ν :=
    Integrable.of_bound hcont.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun t ↦ S.norm_apply_le _ f)
  have key := (linf_convex c).integral_mem (linf_closed c) hmem hI
  have hres : S.resolvent lam f = (lam : ℝ)⁻¹ • ∫ t, S (Real.toNNReal t) f ∂ν := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), S.resolvent_apply, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [S.laplaceIntegrand_apply, ENNReal.toReal_ofReal (by positivity), smul_smul, ← mul_assoc,
      inv_mul_cancel₀ hl.ne', one_mul]
  rw [hres]
  filter_upwards [key, Lp.coeFn_smul (lam : ℝ)⁻¹ (∫ t, S (Real.toNNReal t) f ∂ν)] with x h1 h2
  rw [h2, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hl)]
  gcongr

end

end LagrangianIntermittency.InviscidRes
