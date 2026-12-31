module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weak limits with a uniform `L²`-type bound

Let `μ N` be probability measures on a topological space `X` converging weakly (in the test-function form
of L3: `∫⁻ f ∂μ N → ∫⁻ f ∂ν` for every bounded continuous `f : X →ᵇ ℝ≥0`, along a filter `l`) to a
probability measure `ν`. If a continuous `F ≥ 0` has `∫⁻ ofReal F ∂μ N ≤ C` eventually, then so does `ν`
(`lintegral_ofReal_le_of_weak`), and every continuous `H` with `H² ≤ c F` is `ν`-integrable with
`∫ H ∂μ N → ∫ H ∂ν` (`tendsto_integral_of_sq_le`): uniform integrability by truncation.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Laws

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {β : Type*} {l : Filter β} {μ : β → Measure X} {ν : Measure X}

/-- Test-function form of weak convergence ⇒ convergence of integrals of bounded continuous real functions. -/
theorem tendsto_integral_bcf [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (h : ∀ f : X →ᵇ ℝ≥0, Tendsto (fun N ↦ ∫⁻ x, f x ∂μ N) l (𝓝 (∫⁻ x, f x ∂ν))) (f : X →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, f x ∂μ N) l (𝓝 (∫ x, f x ∂ν)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto (μs := fun N ↦ ⟨μ N, inferInstance⟩)
    (μ := ⟨ν, inferInstance⟩)).1
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.2 h) f

/-- The truncation `max (-K) (min z K)` of a real number. -/
private theorem trunc_err (z K : ℝ) (hK : 0 < K) : |z - max (-K) (min z K)| ≤ z ^ 2 / K := by
  rw [le_div_iff₀ hK]
  rcases le_total z K with h1 | h1
  · rcases le_total (-K) z with h2 | h2
    · simp [h1, h2]; positivity
    · have : max (-K) (min z K) = -K := by rw [min_eq_left h1]; exact max_eq_left h2
      rw [this, abs_of_nonpos (by linarith)]; nlinarith
  · have : max (-K) (min z K) = K := by
      rw [min_eq_right h1]; exact max_eq_right (by linarith)
    rw [this, abs_of_nonneg (by linarith)]; nlinarith

private theorem integrable_of_lintegral_lt_top {F : X → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (ρ : Measure X) (h : ∫⁻ x, ENNReal.ofReal (F x) ∂ρ < ⊤) : Integrable F ρ :=
  ⟨hF.measurable.aestronglyMeasurable, by
    refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) h
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hF0 x)]⟩

/-- **Fatou for weak limits.** If `μ N → ν` weakly and `∫⁻ ofReal F ∂μ N ≤ C` eventually for a continuous
`F ≥ 0`, then `∫⁻ ofReal F ∂ν ≤ C`. -/
theorem lintegral_ofReal_le_of_weak [l.NeBot] [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (h : ∀ f : X →ᵇ ℝ≥0, Tendsto (fun N ↦ ∫⁻ x, f x ∂μ N) l (𝓝 (∫⁻ x, f x ∂ν)))
    {F : X → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) {C : ℝ≥0}
    (hC : ∀ᶠ N in l, ∫⁻ x, ENNReal.ofReal (F x) ∂μ N ≤ C) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂ν ≤ C := by
  have hK : ∀ K : ℕ, ∫⁻ x, ENNReal.ofReal (min (F x) K) ∂ν ≤ C := by
    intro K
    have hcont : Continuous fun x ↦ min (F x) (K : ℝ) := hF.min continuous_const
    let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ min (F x) (K : ℝ)) hcont K
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hF0 x) K.cast_nonneg)]; exact min_le_right _ _)
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ le_min (hF0 x) K.cast_nonneg
    have key : ∀ ρ : Measure X, IsProbabilityMeasure ρ →
        ∫⁻ x, ENNReal.ofReal (min (F x) K) ∂ρ = ENNReal.ofReal (∫ x, g x ∂ρ) := by
      intro ρ hρ
      rw [ofReal_integral_eq_lintegral_ofReal (g.integrable ρ) (Eventually.of_forall hg0)]; rfl
    rw [key ν inferInstance]
    have hle : ∫ x, g x ∂ν ≤ C := by
      refine le_of_tendsto (tendsto_integral_bcf h g) ?_
      filter_upwards [hC] with N hN
      have : ENNReal.ofReal (∫ x, g x ∂μ N) ≤ ENNReal.ofReal (C : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ← key (μ N) inferInstance]
        exact le_trans (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) hN
      exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).1 this
    calc ENNReal.ofReal (∫ x, g x ∂ν) ≤ ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_le_ofReal hle
      _ = C := ENNReal.ofReal_coe_nnreal
  have hmono : Monotone fun (K : ℕ) x ↦ ENNReal.ofReal (min (F x) K) := fun K K' hKK' x ↦
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hKK'))
  have hsup : ∀ x, ENNReal.ofReal (F x) = ⨆ K : ℕ, ENNReal.ofReal (min (F x) K) := fun x ↦ by
    refine le_antisymm ?_ (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨K, hK'⟩ := exists_nat_ge (F x)
    exact le_iSup_of_le K (by rw [min_eq_left hK'])
  simp_rw [hsup]
  rw [lintegral_iSup (fun K ↦ (hF.min continuous_const).measurable.ennreal_ofReal) hmono]
  exact iSup_le hK

/-- **Weak limits and uniform `L²` bounds.** If `μ N → ν` weakly, `∫⁻ ofReal F ∂μ N ≤ C` eventually, and
`H` is continuous with `H² ≤ c F`, then `H` is `ν`-integrable and `∫ H ∂μ N → ∫ H ∂ν`. -/
theorem tendsto_integral_of_sq_le [l.NeBot] [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (h : ∀ f : X →ᵇ ℝ≥0, Tendsto (fun N ↦ ∫⁻ x, f x ∂μ N) l (𝓝 (∫⁻ x, f x ∂ν)))
    {F : X → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) {C : ℝ≥0}
    (hC : ∀ᶠ N in l, ∫⁻ x, ENNReal.ofReal (F x) ∂μ N ≤ C)
    {H : X → ℝ} (hH : Continuous H) {c : ℝ} (hc : 0 ≤ c) (hHF : ∀ x, H x ^ 2 ≤ c * F x) :
    Integrable H ν ∧ Tendsto (fun N ↦ ∫ x, H x ∂μ N) l (𝓝 (∫ x, H x ∂ν)) := by
  have hν := lintegral_ofReal_le_of_weak h hF hF0 hC
  -- integrability and the `L²` tail estimate under any probability measure with `∫⁻ ofReal F ≤ C`
  have hint : ∀ ρ : Measure X, IsProbabilityMeasure ρ → ∫⁻ x, ENNReal.ofReal (F x) ∂ρ ≤ C →
      Integrable F ρ ∧ Integrable H ρ ∧ ∫ x, F x ∂ρ ≤ C := by
    intro ρ hρ hρC
    have hFi := integrable_of_lintegral_lt_top hF hF0 ρ (lt_of_le_of_lt hρC ENNReal.coe_lt_top)
    refine ⟨hFi, ?_, ?_⟩
    · refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hFi.const_mul c)) hH.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      show |H x| ≤ 1 + c * F x
      nlinarith [hHF x, sq_abs (H x), abs_nonneg (H x), sq_nonneg (|H x| - 1)]
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hF.measurable.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])
  have hνH := hint ν inferInstance hν
  refine ⟨hνH.2.1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := 4 * c * C / ε + 1 with hKdef
  have hK : 0 < K := by positivity
  have hcK : c * C / K ≤ ε / 4 := by
    rw [div_le_iff₀ hK, hKdef]
    have : 4 * c * C / ε * ε = 4 * c * C := by field_simp
    nlinarith [mul_nonneg hc C.coe_nonneg, hε]
  have hHKc : Continuous fun x ↦ max (-K) (min (H x) K) :=
    continuous_const.max (hH.min continuous_const)
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hHKc K (fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)
  -- the truncation error under a probability measure with `∫⁻ ofReal F ≤ C`
  have herr : ∀ ρ : Measure X, IsProbabilityMeasure ρ → ∫⁻ x, ENNReal.ofReal (F x) ∂ρ ≤ C →
      dist (∫ x, H x ∂ρ) (∫ x, g x ∂ρ) ≤ ε / 4 := by
    intro ρ hρ hρC
    obtain ⟨hFi, hHi, hFC⟩ := hint ρ hρ hρC
    rw [Real.dist_eq, ← integral_sub hHi (g.integrable ρ), ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le ((hFi.const_mul (c / K))) (Eventually.of_forall fun x ↦ ?_))
      ?_
    · have := trunc_err (H x) K hK
      calc ‖H x - g x‖ ≤ H x ^ 2 / K := this
        _ ≤ c / K * F x := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hHF x) hK.le
    · rw [integral_const_mul, ← mul_div_right_comm]
      exact le_trans (by gcongr) hcK
  filter_upwards [hC, Metric.tendsto_nhds.1 (tendsto_integral_bcf h g) (ε / 2) (by positivity)] with N hN hN'
  have h1 := herr (μ N) inferInstance hN
  have h2 := herr ν inferInstance hν
  calc dist (∫ x, H x ∂μ N) (∫ x, H x ∂ν)
      ≤ dist (∫ x, H x ∂μ N) (∫ x, g x ∂μ N) + dist (∫ x, g x ∂μ N) (∫ x, g x ∂ν)
        + dist (∫ x, g x ∂ν) (∫ x, H x ∂ν) := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (∫ x, g x ∂ν)]; linarith

end LagrangianIntermittency.Laws
