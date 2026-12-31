module

public import IntermittentField.Limits.Convergence.CompactSupport

/-! # Convergence of polynomially growing functionals

`04-propagation.tex:184` ("uniform integrability, and the expectations converge"): weak convergence
plus a bounded moment of order `q + 1` gives eventual integrability, integrability of the limit and
convergence of the expectations of continuous `g` with `|g| ≤ C (1 + ‖x‖^q)`. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff BoundedContinuousFunction

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A function dominated by `K (1 + ‖x‖^p)` is integrable against a measure with a bounded
`p`-th moment. -/
theorem cvlaw_integrable_of_moment {ρ : Measure E} [IsFiniteMeasure ρ] {g : E → ℝ} {p K C : ℝ}
    (hg : AEStronglyMeasurable g ρ) (hK : ∀ x, |g x| ≤ K * (1 + ‖x‖ ^ p))
    (hC : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂ρ ≤ ENNReal.ofReal C) : Integrable g ρ := by
  refine ⟨hg, ?_⟩
  have hb : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal K * (1 + ENNReal.ofReal (‖x‖ ^ p)) := fun x ↦ by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul' (by positivity), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hK x)
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top _ _),
      lt_of_le_of_lt hC ENNReal.ofReal_lt_top⟩)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The moment bound passes to a weak limit: if `∫ g dμ N → ∫ g dν` for bounded continuous `g`
and `∫⁻ ‖x‖^p dμ N ≤ C` eventually, then `∫⁻ ‖x‖^p dν ≤ C`. -/
theorem cvlaw_moment_le_of_weak (μ : ℕ → Measure E) (ν : Measure E)
    [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)))
    {p C : ℝ} (hp : 0 < p) (hC0 : 0 ≤ C) (hC : ∀ᶠ N in atTop,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ N ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂ν ≤ ENNReal.ofReal C := by
  have hcont : Continuous fun x : E ↦ ‖x‖ ^ p := continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
  have hψ : ∀ n : ℕ, ∃ ψ : E →ᵇ ℝ, ∀ x, ψ x = min (‖x‖ ^ p) n := fun n ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ min (‖x‖ ^ p) n)
      (hcont.min continuous_const) n fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) n.cast_nonneg)]
        exact min_le_right _ _, fun _ ↦ rfl⟩
  choose ψ hψ using hψ
  have hle : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ p) n) ∂ν ≤ ENNReal.ofReal C := fun n ↦ by
    have hnn : ∀ ρ : Measure E, 0 ≤ᵐ[ρ] fun x ↦ ψ n x := fun ρ ↦
      Eventually.of_forall fun x ↦ by show (0 : ℝ) ≤ ψ n x; rw [hψ]; exact le_min (by positivity) n.cast_nonneg
    have hlim := hweak (ψ n)
    have hbd : ∀ᶠ N in atTop, ∫ x, ψ n x ∂μ N ≤ C := by
      filter_upwards [hC] with N hN
      rw [integral_eq_lintegral_of_nonneg_ae (hnn _) (ψ n).continuous.aestronglyMeasurable]
      have h1 : ∫⁻ x, ENNReal.ofReal (ψ n x) ∂μ N ≤ ENNReal.ofReal C :=
        le_trans (lintegral_mono fun x ↦ by
          rw [hψ]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)) hN
      calc _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = C := ENNReal.toReal_ofReal hC0
    have h2 : ∫ x, ψ n x ∂ν ≤ C := le_of_tendsto hlim hbd
    have e : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ p) n) ∂ν = ENNReal.ofReal (∫ x, ψ n x ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((ψ n).integrable ν) (hnn ν)]; simp only [hψ]
    rw [e]; exact ENNReal.ofReal_le_ofReal h2
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (μ := ν)
    (fun n ↦ (ENNReal.measurable_ofReal.comp (hcont.measurable.min measurable_const)).aemeasurable)
    (Eventually.of_forall fun x m n hmn ↦ ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.2 hmn)))
    (Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖ ^ p⌉₊)
      fun n hn ↦ by
        show ENNReal.ofReal (min _ _) = _
        rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))])) hle

section Cutoff

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous radial cutoff: `1` on `‖x‖ ≤ R`, `0` on `‖x‖ ≥ R + 1`. -/
private def cvlawCut (R : ℝ) (x : E) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))

private lemma cvlawCut_continuous (R : ℝ) : Continuous (cvlawCut (E := E) R) := by
  unfold cvlawCut; fun_prop

private lemma cvlawCut_nonneg (R : ℝ) (x : E) : 0 ≤ cvlawCut R x := le_max_left _ _

private lemma cvlawCut_le_one (R : ℝ) (x : E) : cvlawCut R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma cvlawCut_eq_one {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : cvlawCut R x = 1 := by
  unfold cvlawCut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The pointwise tail bound behind the uniform integrability. -/
private lemma cvlaw_tail_pointwise {g : E → ℝ} {Cg q R : ℝ} (hq : 0 ≤ q) (hR : 1 ≤ R)
    (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) (x : E) :
    |g x - g x * cvlawCut R x| ≤ 2 * |Cg| / R * ‖x‖ ^ (q + 1) := by
  by_cases hx : ‖x‖ ≤ R
  · rw [cvlawCut_eq_one hx]; simp only [mul_one, sub_self, abs_zero]; positivity
  · have hx' : R < ‖x‖ := not_le.1 hx
    have hx0 : 0 < ‖x‖ := by linarith
    have h1 : 1 ≤ ‖x‖ ^ q := Real.one_le_rpow (by linarith) hq
    have h2 : ‖x‖ ^ (q + 1) = ‖x‖ ^ q * ‖x‖ := by rw [Real.rpow_add_one hx0.ne']
    calc |g x - g x * cvlawCut R x| = |g x| * (1 - cvlawCut R x) := by
          rw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (cvlawCut_le_one R x))]
      _ ≤ |g x| * 1 := mul_le_mul_of_nonneg_left (by linarith [cvlawCut_nonneg R x]) (abs_nonneg _)
      _ ≤ |Cg| * (1 + ‖x‖ ^ q) := by
          rw [mul_one]
          exact (hgq x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ ≤ 2 * |Cg| * ‖x‖ ^ q := by nlinarith [abs_nonneg Cg]
      _ = 2 * |Cg| / R * (‖x‖ ^ q * R) := by field_simp
      _ ≤ 2 * |Cg| / R * ‖x‖ ^ (q + 1) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx'.le (by positivity))
            (by positivity)

end Cutoff

omit [MeasurableSpace E] [BorelSpace E] in
/-- `g` times the cutoff is a bounded continuous function. -/
private lemma cvlaw_exists_trunc {g : E → ℝ} (hg : Continuous g) (R : ℝ) :
    ∃ G : E →ᵇ ℝ, ∀ x, G x = g x * cvlawCut R x := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ g x * cvlawCut R x)
    (hg.mul (cvlawCut_continuous R)) (max B 0) fun x ↦ ?_, fun _ ↦ rfl⟩
  by_cases hx : ‖x‖ ≤ R + 1
  · rw [norm_mul, Real.norm_eq_abs (cvlawCut R x), abs_of_nonneg (cvlawCut_nonneg R x)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (cvlawCut_le_one R x)).trans
      ((hB x (by simpa using hx)).trans (le_max_left _ _))
  · have : cvlawCut R x = 0 := by
      unfold cvlawCut
      rw [min_eq_right (by linarith [not_le.1 hx]), max_eq_left (by linarith [not_le.1 hx])]
    simp [this]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cvlaw_rpow_le_one_add {q : ℝ} (hq : 0 ≤ q) (x : E) :
    ‖x‖ ^ q ≤ 1 + ‖x‖ ^ (q + 1) := by
  by_cases hx : ‖x‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg _) hx hq).trans (by have := Real.rpow_nonneg (norm_nonneg x) (q + 1); linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le (not_le.1 hx).le (by linarith : q ≤ q + 1)).trans
      (by linarith)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integrability and the uniform tail estimate: for a probability measure with `∫⁻ ‖x‖^{q+1} ≤ C`,
the truncation of `g` at radius `R` is `2|Cg| C / R`-close to `g` in the mean. -/
private lemma cvlaw_tail_integral {ρ : Measure E} [IsProbabilityMeasure ρ] {g : E → ℝ}
    (hg : Continuous g) {Cg q R C : ℝ} (hq : 0 ≤ q) (hR : 1 ≤ R) (hC0 : 0 ≤ C)
    (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q))
    (hC : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (q + 1)) ∂ρ ≤ ENNReal.ofReal C)
    (G : E →ᵇ ℝ) (hG : ∀ x, G x = g x * cvlawCut R x) :
    Integrable g ρ ∧ |∫ x, g x ∂ρ - ∫ x, G x ∂ρ| ≤ 2 * |Cg| / R * C := by
  have hgi : Integrable g ρ := by
    refine cvlaw_integrable_of_moment (K := 2 * |Cg|) hg.aestronglyMeasurable (fun x ↦ ?_) hC
    calc |g x| ≤ Cg * (1 + ‖x‖ ^ q) := hgq x
      _ ≤ |Cg| * (1 + ‖x‖ ^ q) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ 2 * |Cg| * (1 + ‖x‖ ^ (q + 1)) := by
          nlinarith [cvlaw_rpow_le_one_add hq x, abs_nonneg Cg,
            Real.rpow_nonneg (norm_nonneg x) (q + 1)]
  refine ⟨hgi, ?_⟩
  rw [← integral_sub hgi (G.integrable ρ)]
  have hmeas : AEStronglyMeasurable (fun x ↦ g x - G x) ρ :=
    (hg.sub G.continuous).aestronglyMeasurable
  refine (norm_integral_le_integral_norm (fun x ↦ g x - G x)).trans ?_
  rw [integral_norm_eq_lintegral_enorm hmeas]
  have ha : 0 ≤ 2 * |Cg| / R := by positivity
  have h1 : ∫⁻ x, ‖g x - G x‖ₑ ∂ρ ≤ ENNReal.ofReal (2 * |Cg| / R * C) := by
    calc ∫⁻ x, ‖g x - G x‖ₑ ∂ρ
        ≤ ∫⁻ x, ENNReal.ofReal (2 * |Cg| / R) * ENNReal.ofReal (‖x‖ ^ (q + 1)) ∂ρ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul ha, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hG, Real.norm_eq_abs]
          exact cvlaw_tail_pointwise hq hR hgq x
      _ = ENNReal.ofReal (2 * |Cg| / R) * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (q + 1)) ∂ρ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * |Cg| / R) * ENNReal.ofReal C := mul_le_mul_right hC _
      _ = _ := (ENNReal.ofReal_mul ha).symm
  calc _ ≤ (ENNReal.ofReal (2 * |Cg| / R * C)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = _ := ENNReal.toReal_ofReal (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Polynomial growth of any real order `q` gives growth of order `max q 0`: a continuous `g`
with `|g| ≤ C (1 + ‖x‖^q)` satisfies `|g| ≤ C' (1 + ‖x‖^(max q 0))`. -/
theorem cvlaw_polyGrowth_nonneg_exponent {g : E → ℝ} (hg : Continuous g) {Cg q : ℝ}
    (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) :
    ∃ Cg' : ℝ, ∀ x, |g x| ≤ Cg' * (1 + ‖x‖ ^ (max q 0)) := by
  rcases le_or_gt 0 q with hq | hq
  · exact ⟨Cg, by rwa [max_eq_left hq]⟩
  · obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max (2 * |Cg|) (max B 0), fun x ↦ ?_⟩
    rw [max_eq_right hq.le, Real.rpow_zero]
    have hM : max (2 * |Cg|) (max B 0) * (1 + 1) ≥ max (2 * |Cg|) (max B 0) := by
      nlinarith [le_max_right (2 * |Cg|) (max B 0), abs_nonneg Cg, le_max_right B 0]
    refine le_trans ?_ hM
    by_cases hx : ‖x‖ ≤ 1
    · exact (Real.norm_eq_abs _ ▸ hB x (by simpa using hx)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 : ‖x‖ ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 hx).le hq.le
      have h2 : 0 ≤ ‖x‖ ^ q := Real.rpow_nonneg (norm_nonneg x) q
      calc |g x| ≤ Cg * (1 + ‖x‖ ^ q) := hgq x
        _ ≤ |Cg| * 2 := by nlinarith [le_abs_self Cg, abs_nonneg Cg]
        _ ≤ max (2 * |Cg|) (max B 0) := by
          rw [mul_comm]; exact le_max_left _ _

private theorem cvlaw_polyGrowth_aux (μ : ℕ → Measure E) (ν : Measure E)
    [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)))
    {g : E → ℝ} (hg : Continuous g) {Cg q C : ℝ} (hq : 0 ≤ q) (hC0 : 0 ≤ C)
    (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q))
    (hC : ∀ᶠ N in atTop, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (q + 1)) ∂μ N ≤ ENNReal.ofReal C) :
    (∀ᶠ N in atTop, Integrable g (μ N)) ∧ Integrable g ν ∧
      Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hν := cvlaw_moment_le_of_weak μ ν hweak (by linarith : 0 < q + 1) hC0 hC
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨G, hG⟩ := cvlaw_exists_trunc hg 1
    filter_upwards [hC] with N hN
    exact (cvlaw_tail_integral hg hq le_rfl hC0 hgq hN G hG).1
  · obtain ⟨G, hG⟩ := cvlaw_exists_trunc hg 1
    exact (cvlaw_tail_integral hg hq le_rfl hC0 hgq hν G hG).1
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set T := 2 * |Cg| * C with hT
    have hT0 : 0 ≤ T := by positivity
    set R := 4 * T / ε + 1 with hR
    have hR1 : 1 ≤ R := by have : 0 ≤ 4 * T / ε := by positivity
                           linarith
    have hTR : 2 * |Cg| / R * C < ε / 4 := by
      have : 2 * |Cg| / R * C = T / R := by rw [hT]; ring
      rw [this, div_lt_iff₀ (by linarith)]
      have : 4 * T / ε * ε = 4 * T := by field_simp
      rw [hR]; nlinarith
    obtain ⟨G, hG⟩ := cvlaw_exists_trunc hg R
    have hGl := Metric.tendsto_nhds.1 (hweak G) (ε / 2) (by positivity)
    have hν' := (cvlaw_tail_integral hg hq hR1 hC0 hgq hν G hG).2
    filter_upwards [hC, hGl] with N hN hGN
    have hμ' := (cvlaw_tail_integral hg hq hR1 hC0 hgq hN G hG).2
    rw [Real.dist_eq] at hGN ⊢
    calc |∫ x, g x ∂μ N - ∫ x, g x ∂ν|
        = |(∫ x, g x ∂μ N - ∫ x, G x ∂μ N) + (∫ x, G x ∂μ N - ∫ x, G x ∂ν)
            - (∫ x, g x ∂ν - ∫ x, G x ∂ν)| := by ring_nf
      _ ≤ |∫ x, g x ∂μ N - ∫ x, G x ∂μ N| + |∫ x, G x ∂μ N - ∫ x, G x ∂ν|
            + |∫ x, g x ∂ν - ∫ x, G x ∂ν| := by
          refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ < ε := by linarith

/-- **Convergence of polynomially growing functionals from weak convergence.** If
`∫ g dμ N → ∫ g dν` for bounded continuous `g` and the moment of order `max q 0 + 1` is eventually
bounded, then a continuous `g` with `|g| ≤ Cg (1 + ‖x‖^q)` is eventually integrable against `μ N`,
integrable against `ν`, and `∫ g dμ N → ∫ g dν`. -/
theorem cvlaw_polyGrowth_of_weak (μ : ℕ → Measure E) (ν : Measure E)
    [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)))
    (g : E → ℝ) (hg : Continuous g) (Cg q : ℝ) (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (max q 0 + 1)) ∂μ N ≤ ENNReal.ofReal C) :
    (∀ᶠ N in atTop, Integrable g (μ N)) ∧ Integrable g ν ∧
      Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  obtain ⟨C, hC⟩ := hmom
  obtain ⟨Cg', hgq'⟩ := cvlaw_polyGrowth_nonneg_exponent hg hgq
  refine cvlaw_polyGrowth_aux μ ν hweak hg (le_max_right q 0) (le_max_right C 0) hgq' ?_
  filter_upwards [hC] with N hN
  exact hN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- **Convergence of polynomially growing functionals** (04:184; B3). Let `μ N`, `ν` be probability
measures with `∫ f dμ N → ∫ f dν` for every `f ∈ C_c^∞` and a bounded moment of order `max q 0 + 1`
(eventually). Then a continuous `g` with `|g| ≤ Cg (1 + ‖x‖^q)` is eventually integrable against
`μ N`, integrable against `ν`, and `∫ g dμ N → ∫ g dν`. -/
theorem cvlaw_polyGrowth (μ : ℕ → Measure E) (ν : Measure E)
    [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (hf : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ x, f x ∂μ N) atTop (𝓝 (∫ x, f x ∂ν)))
    (g : E → ℝ) (hg : Continuous g) (Cg q : ℝ) (hgq : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (max q 0 + 1)) ∂μ N ≤ ENNReal.ofReal C) :
    (∀ᶠ N in atTop, Integrable g (μ N)) ∧ Integrable g ν ∧
      Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  obtain ⟨C, hC⟩ := hmom
  exact cvlaw_polyGrowth_of_weak μ ν
    (cvlaw_of_compactSupport_of_tight μ ν
      (cvlaw_isTight_of_moment (p := max q 0 + 1) (by positivity) C hC) hf)
    g hg Cg q hgq ⟨C, hC⟩

end IntermittentField
