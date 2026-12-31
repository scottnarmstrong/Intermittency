module

public import IntermittentField.Zero.Transfer.Moments
public import IntermittentField.Zero.Transfer.Core
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Transfer of the conditional `L²` clause (09:6)

For bounded continuous `g`, the clause `E_u (E_ω g(Z(u, ω)) - c)² → 0` of the statements (the conditional
expectation given `u`) transfers from `Z` to `Z₀` when `g (Z) - g (Z₀) → 0` in `L¹` (Jensen's inequality for
the conditional expectation).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

/-- One step of the Jensen argument, for a product probability space. -/
private lemma condL2_step {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (ν : Measure A)
    (P : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure P] (f f₀ : A × B → ℝ)
    (K c : ℝ) (hf : AEStronglyMeasurable f (ν.prod P))
    (hf₀ : AEStronglyMeasurable f₀ (ν.prod P)) (hK : ∀ p, |f p| ≤ K) (hK₀ : ∀ p, |f₀ p| ≤ K) :
    ∫ u, (∫ ω, f₀ (u, ω) ∂P - c) ^ 2 ∂ν ≤ 2 * ∫ u, (∫ ω, f (u, ω) ∂P - c) ^ 2 ∂ν +
      2 * ∫ p, (f p - f₀ p) ^ 2 ∂ν.prod P := by
  have hfi : Integrable f (ν.prod P) :=
    Integrable.of_bound hf K (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hK p)
  have hfi₀ : Integrable f₀ (ν.prod P) :=
    Integrable.of_bound hf₀ K (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hK₀ p)
  have hh : Integrable (fun p ↦ (f p - f₀ p) ^ 2) (ν.prod P) := by
    refine Integrable.of_bound ((hf.sub hf₀).pow 2) ((2 * K) ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have : |f p - f₀ p| ≤ 2 * K := (abs_sub _ _).trans (by linarith [hK p, hK₀ p])
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsq : ∀ F : A × B → ℝ, Integrable F (ν.prod P) → (∀ p, |F p| ≤ K) →
      Integrable (fun u ↦ (∫ ω, F (u, ω) ∂P - c) ^ 2) ν := by
    intro F hF hFK
    refine Integrable.of_bound ((hF.integral_prod_left.aestronglyMeasurable.sub
      aestronglyMeasurable_const).pow 2) ((K + |c|) ^ 2) (ae_of_all _ fun u ↦ ?_)
    have h1 : |∫ ω, F (u, ω) ∂P| ≤ K := by
      have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ F (u, ω)) (C := K)
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hFK (u, ω))
      simpa [Real.norm_eq_abs] using this
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hint1 := hsq f hfi hK
  have hint2 := hsq f₀ hfi₀ hK₀
  have hint3 : Integrable (fun u ↦ ∫ ω, (f (u, ω) - f₀ (u, ω)) ^ 2 ∂P) ν := hh.integral_prod_left
  rw [integral_prod _ hh]
  calc ∫ u, (∫ ω, f₀ (u, ω) ∂P - c) ^ 2 ∂ν
      ≤ ∫ u, (2 * (∫ ω, f (u, ω) ∂P - c) ^ 2 + 2 * ∫ ω, (f (u, ω) - f₀ (u, ω)) ^ 2 ∂P) ∂ν := by
        refine integral_mono_ae hint2 ((hint1.const_mul 2).add (hint3.const_mul 2)) ?_
        filter_upwards [hfi.prod_right_ae, hfi₀.prod_right_ae, hh.prod_right_ae] with u h1 h2 h3
        have hJ : (∫ ω, (f (u, ω) - f₀ (u, ω)) ∂P) ^ 2 ≤ ∫ ω, (f (u, ω) - f₀ (u, ω)) ^ 2 ∂P :=
          (Even.convexOn_pow (𝕜 := ℝ) (n := 2) ⟨1, rfl⟩).map_integral_le
            (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
            (h1.sub h2) h3
        rw [integral_sub h1 h2] at hJ
        nlinarith [sq_nonneg (∫ ω, f₀ (u, ω) ∂P - ∫ ω, f (u, ω) ∂P - (∫ ω, f (u, ω) ∂P - c))]
    _ = _ := by
        rw [integral_add (hint1.const_mul 2) (hint3.const_mul 2), integral_const_mul,
          integral_const_mul]

/-- **The conditional `L²` clause transfers** (09:6, "so do its conditional expectations (Jensen)"):
if `Z N - Z₀ N → 0` in probability on the product `ν N ⊗ P N`, `Z N` is tight and the
`u`-conditional `L²` deviation of `g (Z N)` from `c` tends to `0`, then so does that of `g (Z₀ N)`. -/
theorem zlim_condL2_of_moment_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A B : ℕ → Type*} [∀ N, MeasurableSpace (A N)] [∀ N, MeasurableSpace (B N)]
    (ν : ∀ N, Measure (A N)) (P : ∀ N, Measure (B N))
    [∀ N, IsProbabilityMeasure (ν N)] [∀ N, IsProbabilityMeasure (P N)]
    (Z Z₀ : ∀ N, A N × B N → E)
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) ((ν N).prod (P N)))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) ((ν N).prod (P N)))
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ ((ν N).prod (P N)) {p | ε ≤ ‖Z N p - Z₀ N p‖}) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
      ((ν N).prod (P N)) {p | R < ‖Z N p‖} ≤ ENNReal.ofReal ε)
    (g : E →ᵇ ℝ) (c : ℝ)
    (h : Tendsto (fun N ↦ ∫ u, (∫ ω, g (Z N (u, ω)) ∂P N - c) ^ 2 ∂ν N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ u, (∫ ω, g (Z₀ N (u, ω)) ∂P N - c) ^ 2 ∂ν N) atTop (𝓝 0) := by
  have hD := zlim_lintegral_sub_tendsto_zero_bcf (fun N ↦ (ν N).prod (P N)) Z Z₀ hZ hZ₀ hprob
    htight g
  have hD' : Tendsto (fun N ↦ ∫ p, ‖g (Z N p) - g (Z₀ N p)‖ ∂(ν N).prod (P N)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N ↦ (∫⁻ p, ‖g (Z N p) - g (Z₀ N p)‖ₑ ∂(ν N).prod (P N)).toReal) atTop
        (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD
      rw [ENNReal.toReal_zero] at h
      exact h
    refine h0.congr' ?_
    filter_upwards [hZ, hZ₀] with N hZN hZ₀N
    have hm : AEStronglyMeasurable (fun p ↦ g (Z N p) - g (Z₀ N p)) ((ν N).prod (P N)) :=
      ((g.continuous.measurable.comp_aemeasurable hZN).sub
        (g.continuous.measurable.comp_aemeasurable hZ₀N)).aestronglyMeasurable
    exact (integral_norm_eq_lintegral_enorm hm).symm
  have hH : Tendsto (fun N ↦ ∫ p, (g (Z N p) - g (Z₀ N p)) ^ 2 ∂(ν N).prod (P N)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N ↦ 2 * ‖g‖ * ∫ p, ‖g (Z N p) - g (Z₀ N p)‖ ∂(ν N).prod (P N))
        atTop (𝓝 0) := by simpa using hD'.const_mul (2 * ‖g‖)
    refine squeeze_zero' (Eventually.of_forall fun N ↦ integral_nonneg fun p ↦ sq_nonneg _)
      ?_ h2
    filter_upwards [hZ, hZ₀] with N hZN hZ₀N
    have hm : AEStronglyMeasurable (fun p ↦ g (Z N p) - g (Z₀ N p)) ((ν N).prod (P N)) :=
      ((g.continuous.measurable.comp_aemeasurable hZN).sub
        (g.continuous.measurable.comp_aemeasurable hZ₀N)).aestronglyMeasurable
    have hbd : ∀ p, |g (Z N p) - g (Z₀ N p)| ≤ 2 * ‖g‖ := fun p ↦ by
      have h1 := g.norm_coe_le_norm (Z N p)
      have h2 := g.norm_coe_le_norm (Z₀ N p)
      rw [Real.norm_eq_abs] at h1 h2
      linarith [abs_sub (g (Z N p)) (g (Z₀ N p))]
    have hi : Integrable (fun p ↦ ‖g (Z N p) - g (Z₀ N p)‖) ((ν N).prod (P N)) :=
      (Integrable.of_bound hm (2 * ‖g‖) (ae_of_all _ fun p ↦ by simpa using hbd p)).norm
    have hi2 : Integrable (fun p ↦ (g (Z N p) - g (Z₀ N p)) ^ 2) ((ν N).prod (P N)) := by
      refine Integrable.of_bound (hm.pow 2) ((2 * ‖g‖) ^ 2) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd p) 2
    rw [← integral_const_mul]
    refine integral_mono hi2 (hi.const_mul _) fun p ↦ ?_
    simp only [Real.norm_eq_abs]
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hbd p) (abs_nonneg _)
  have hmeas : ∀ᶠ N in atTop, AEStronglyMeasurable (fun p ↦ g (Z N p)) ((ν N).prod (P N)) ∧
      AEStronglyMeasurable (fun p ↦ g (Z₀ N p)) ((ν N).prod (P N)) := by
    filter_upwards [hZ, hZ₀] with N hZN hZ₀N
    exact ⟨(g.continuous.measurable.comp_aemeasurable hZN).aestronglyMeasurable,
      (g.continuous.measurable.comp_aemeasurable hZ₀N).aestronglyMeasurable⟩
  have hbound : ∀ᶠ N in atTop,
      ∫ u, (∫ ω, g (Z₀ N (u, ω)) ∂P N - c) ^ 2 ∂ν N ≤
        2 * ∫ u, (∫ ω, g (Z N (u, ω)) ∂P N - c) ^ 2 ∂ν N +
        2 * ∫ p, (g (Z N p) - g (Z₀ N p)) ^ 2 ∂(ν N).prod (P N) := by
    filter_upwards [hmeas] with N hN
    exact condL2_step (ν N) (P N) (fun p ↦ g (Z N p)) (fun p ↦ g (Z₀ N p)) ‖g‖ c hN.1 hN.2
      (fun p ↦ by simpa using g.norm_coe_le_norm (Z N p))
      (fun p ↦ by simpa using g.norm_coe_le_norm (Z₀ N p))
  have hlim : Tendsto (fun N ↦ 2 * ∫ u, (∫ ω, g (Z N (u, ω)) ∂P N - c) ^ 2 ∂ν N +
      2 * ∫ p, (g (Z N p) - g (Z₀ N p)) ^ 2 ∂(ν N).prod (P N)) atTop (𝓝 0) := by
    simpa using (h.const_mul 2).add (hH.const_mul 2)
  exact squeeze_zero' (Eventually.of_forall fun N ↦ integral_nonneg fun u ↦ sq_nonneg _)
    hbound hlim

end IntermittentField
