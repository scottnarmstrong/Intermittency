module

public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Ext.Statements.GeneratorTaylor
import IntermittentField.Propagation.Semigroup.Law
import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Semigroup.Regularity
import IntermittentField.Propagation.Semigroup.SmallTime
import IntermittentField.Propagation.Step.StatHyp
import MatrixChaos.Angular.SmallTime.Expansion
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.exists_isSlBrownian

/-!
# Lemma 7.5 with the printed rate `u²`

`sections/04-propagation.tex`, Lemma `l.prop.semigroup`, third bound of (e.prop.semigroup):
`sup |𝒫_u f - f - u 𝓛f| ≤ C_T u² ‖f‖_*` for `u ∈ [0, T]`. The bound of order `u^{3/2}` (`pgsemi_sub_generator_le`) is
an input. With `R_u = 𝒫_u f - f - u 𝓛f`, the semigroup law gives `R_{2u} = 𝒫_u R_u + R_u + u (𝒫_u 𝓛f - 𝓛f)`, and
`|𝒫_u 𝓛f - 𝓛f| ≤ C u ‖f‖_*` by the first-order expansion of `𝓛f` (`generator_taylor`). Halving the time `n` times and
letting `n → ∞` removes the term of order `u^{3/2}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField.Statements

variable {d N r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Mat d}

/-- The integrand of `𝒫_u f` is integrable for bounded continuous `f`. -/
private theorem integrable_semigroup (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (u : ℝ≥0)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ V, |f V| ≤ B)
    (V : Fin N → Fin r → Mat d) :
    Integrable (fun ω : Fin N → Ω ↦ f (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i)))
      (Measure.pi fun _ ↦ P) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm : Measurable (fun (ω : Fin N → Ω) i ↦ MatrixChaos.brownianSL hG u (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ (MatrixChaos.brownianSL hG u).measurable.comp (measurable_pi_apply i)
  exact Integrable.of_bound ((pgsemi_test_measurable hf).comp
    (pgsemi_measurable_displacement V hm)).aestronglyMeasurable B
    (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hB _))

/-- `𝒫_u` is a contraction for the supremum norm. -/
private theorem semigroup_abs_le (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (u : ℝ≥0)
    {f : (Fin N → Fin r → Mat d) → ℝ} {B : ℝ} (hB : ∀ V, |f V| ≤ B) (V : Fin N → Fin r → Mat d) :
    |pgsemiP hG u f V| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Fin N ↦ P))
    (f := fun ω ↦ f (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i)))
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hB _))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one, pgsemiP] using h

/-- `|𝒫_u 𝓛f - 𝓛f| ≤ C u ‖f‖_*` for `u ≤ 1`. -/
private theorem semigroup_generator_sub_le (hd : 2 ≤ d)
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N r : ℕ}, N ≤ 2 → ∀ u : ℝ≥0, u ≤ 1 →
      ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ → ∀ V,
        |pgsemiP hG u (pgsemiL f) V - pgsemiL f V| ≤ C * (pgsemiNorm f).toReal * u := by
  obtain ⟨C₂, hC₂, H₂⟩ := MatrixChaos.integral_frobNorm_brownianSL_sub_one_rpow_le hd hG 2 le_rfl
  obtain ⟨C₁, hC₁, H₁⟩ := generator_taylor d
  obtain ⟨CL, -, HL⟩ := pgsemi_generator_le d
  refine ⟨C₁ * (4 * C₂), by positivity, fun {N r} hN u hu {f} hf hn V ↦ ?_⟩
  obtain ⟨Λ, hΛ⟩ := H₁ hN hf hn V
  let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
  let A (ω : Ω) : Mat d := MatrixChaos.brownianSL hG u ω - 1
  let K (ω : Fin N → Ω) := ∑ i, MatrixChaos.frobNorm (A (ω i))
  let H (ω : Fin N → Ω) : Fin N → Fin r → Mat d := fun i j ↦ V i j * A (ω i)
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : MeasurableSub₂ (Mat d) := inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have ha : Measurable A := (MatrixChaos.brownianSL hG u).measurable.sub measurable_const
  have hnorm : Measurable (MatrixChaos.frobNorm (d := d)) := by
    simpa only [Real.rpow_one] using
      (MatrixChaos.continuous_frobNorm_rpow (q := 1) zero_le_one).measurable
  have hx := H₂ u hu
  norm_num only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hx
  obtain ⟨hK, hK'⟩ := pgsemi_pi_moment (N := N) hN (hnorm.comp ha)
    (fun _ ↦ MatrixChaos.frobNorm_nonneg _) 1 hx.1 hx.2
  have hentry (ω : Fin N → Ω) (i : Fin N) : MatrixChaos.frobNorm (A (ω i)) ≤ K ω :=
    Finset.single_le_sum (f := fun i ↦ MatrixChaos.frobNorm (A (ω i)))
      (fun _ _ ↦ MatrixChaos.frobNorm_nonneg _) (Finset.mem_univ i)
  have hg := integrable_semigroup hG u (pgsemiL_continuous hf) (HL hN hn) V
  obtain ⟨hl, hl0⟩ := pgsemi_integral_linear hd hG u V Λ
  have hVH (ω : Fin N → Ω) : V + H ω =
      fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i) := by
    funext i j
    change V i j + V i j * (MatrixChaos.brownianSL hG u (ω i) - 1) = _
    rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
  let e (ω : Fin N → Ω) :=
    pgsemiL f (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i)) - pgsemiL f V - Λ (H ω)
  have hgc : Integrable (fun ω : Fin N → Ω ↦
      pgsemiL f (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i)) - pgsemiL f V) μ :=
    hg.sub (integrable_const _)
  have he : Integrable e μ := hgc.sub hl
  have hI : ∫ ω, e ω ∂μ = pgsemiP hG u (pgsemiL f) V - pgsemiL f V := by
    have h1 : ∫ ω, e ω ∂μ = (∫ ω : Fin N → Ω,
        (pgsemiL f (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i)) - pgsemiL f V) ∂μ) -
          ∫ ω, Λ (H ω) ∂μ := integral_sub hgc hl
    rw [h1, hl0, sub_zero, integral_sub hg (integrable_const _), integral_const, probReal_univ,
      one_smul]
    rfl
  have hb (ω : Fin N → Ω) : |e ω| ≤ C₁ * (pgsemiNorm f).toReal * K ω ^ 2 := by
    have h := hΛ (fun i ↦ A (ω i)) (K ω)
      (Finset.sum_nonneg fun _ _ ↦ MatrixChaos.frobNorm_nonneg _) (hentry ω)
    change |pgsemiL f (V + H ω) - pgsemiL f V - Λ (H ω)| ≤ _ at h
    rwa [hVH] at h
  have hb0 : 0 ≤ C₁ * (pgsemiNorm f).toReal := mul_nonneg hC₁ ENNReal.toReal_nonneg
  rw [← hI]
  refine abs_integral_le_integral_abs.trans ((integral_mono he.abs (hK.const_mul _) hb).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hK' hb0).trans_eq ?_
  ring

/-- The doubling identity `R_{2u} = 𝒫_u R_u + R_u + u (𝒫_u 𝓛f - 𝓛f)`. -/
private theorem remainder_double (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    (u : ℝ≥0) {f : (Fin N → Fin r → Mat d) → ℝ} (hf : Continuous f) (hP : Continuous (pgsemiP hG u f))
    (hL : Continuous (pgsemiL f)) {B B' : ℝ} (hB : ∀ V, |f V| ≤ B) (hB' : ∀ V, |pgsemiL f V| ≤ B')
    (V : Fin N → Fin r → Mat d) :
    pgsemiP hG (u + u) f V - f V - ((u + u : ℝ≥0) : ℝ) * pgsemiL f V =
      pgsemiP hG u (fun W ↦ pgsemiP hG u f W - f W - (u : ℝ) * pgsemiL f W) V +
        (pgsemiP hG u f V - f V - (u : ℝ) * pgsemiL f V) +
          (u : ℝ) * (pgsemiP hG u (pgsemiL f) V - pgsemiL f V) := by
  have h1 := integrable_semigroup hG u hP (semigroup_abs_le hG u hB) V
  have h2 := integrable_semigroup hG u hf hB V
  have h3 := (integrable_semigroup hG u hL hB' V).const_mul (u : ℝ)
  have h4 : pgsemiP hG u (fun W ↦ pgsemiP hG u f W - f W - (u : ℝ) * pgsemiL f W) V =
      pgsemiP hG u (pgsemiP hG u f) V - pgsemiP hG u f V - (u : ℝ) * pgsemiP hG u (pgsemiL f) V := by
    unfold pgsemiP at h1 ⊢
    rw [← integral_const_mul, ← integral_sub h1 h2]
    exact integral_sub (h1.sub h2) h3
  rw [h4, pgsemi_add hd hG u u (pgsemi_test_measurable hf) hB]
  push_cast
  ring

/-- The rate `u²` for `u ≤ 1` and one Brownian driver. -/
private theorem small_time_sq (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N r : ℕ}, N ≤ 2 → ∀ u : ℝ≥0, u ≤ 1 →
      ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ → ∀ V,
        |pgsemiP hG u f V - f V - (u : ℝ) * pgsemiL f V| ≤
          C * (pgsemiNorm f).toReal * (u : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, H₀⟩ := pgsemi_sub_generator_le d hd 1
  obtain ⟨C₂, hC₂, H₂⟩ := semigroup_generator_sub_le hd hG
  obtain ⟨CP, -, HP⟩ := pgsemi_contDiff_norm_le d hd 1
  obtain ⟨CL, -, HL⟩ := pgsemi_generator_le d
  refine ⟨C₂ / 2, by positivity, fun {N r} hN u hu {f} hf hn V ↦ ?_⟩
  set b := (pgsemiNorm f).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  set ρ : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have key (n : ℕ) : ∀ u : ℝ≥0, u ≤ 1 → ∀ V, |pgsemiP hG u f V - f V - (u : ℝ) * pgsemiL f V| ≤
      C₀ * b * (u : ℝ) ^ ((3 : ℝ) / 2) * ρ ^ n + C₂ / 2 * b * (u : ℝ) ^ 2 := by
    induction n with
    | zero =>
      intro u hu V
      have h := H₀ hN hG u hu hf hn V
      have : 0 ≤ C₂ / 2 * b * (u : ℝ) ^ 2 := by positivity
      rw [pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro u hu V
      set v : ℝ≥0 := u / 2 with hv
      have hvv : v + v = u := add_halves u
      have hvu : (v : ℝ) = u / 2 := by rw [hv]; simp
      have hv1 : v ≤ 1 := by
        rw [← NNReal.coe_le_coe] at hu ⊢
        rw [hvu]
        have := u.coe_nonneg
        push_cast at hu ⊢
        linarith
      have hd2 := remainder_double hd hG v hf.continuous (HP hN hG v hv1 hf hn).1.continuous
        (pgsemiL_continuous hf) (pgsemi_abs_le_norm hn) (HL hN hn) V
      rw [hvv] at hd2
      rw [hd2]
      have h1 := semigroup_abs_le hG v (ih v hv1) V
      have h2 := ih v hv1 V
      have h3 := mul_le_mul_of_nonneg_left (H₂ hN v hv1 hf hn V) v.coe_nonneg
      rw [← abs_of_nonneg v.coe_nonneg, ← abs_mul, abs_of_nonneg v.coe_nonneg] at h3
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
        h3).trans (le_of_eq ?_))
      have e : (v : ℝ) ^ ((3 : ℝ) / 2) = (u : ℝ) ^ ((3 : ℝ) / 2) * (ρ / 2) := by
        have e1 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = ρ / 2 := by
          rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.rpow_add_one (by norm_num), hρ]
          ring
        rw [hvu, div_eq_mul_one_div, Real.mul_rpow u.coe_nonneg (by norm_num), e1]
      rw [e, hvu, pow_succ]
      ring
  have hlim : Tendsto (fun n : ℕ ↦ C₀ * b * (u : ℝ) ^ ((3 : ℝ) / 2) * ρ ^ n +
      C₂ / 2 * b * (u : ℝ) ^ 2) atTop (𝓝 (C₂ / 2 * b * (u : ℝ) ^ 2)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul
      (C₀ * b * (u : ℝ) ^ ((3 : ℝ) / 2))).add_const (C₂ / 2 * b * (u : ℝ) ^ 2)
  exact ge_of_tendsto' hlim fun n ↦ key n u hu V

/-- **Lemma 7.5 of *The intermittent field* (`l.prop.semigroup`), the third bound of (e.prop.semigroup), with the
printed rate `u²`.** For every `T` there is `C = C(d, T)` such that `|𝒫_u f - f - u 𝓛f| ≤ C u² ‖f‖_*` everywhere, for
all `u ∈ [0, T]`, all `f ∈ C⁴` with `‖f‖_* < ∞`, at most two copies `N ≤ 2`, all tuple sizes `r` and every realization
of the Brownian motion on `SL(d)`. -/
theorem semigroup_sub_generator_sq_le (d : ℕ) (hd : 2 ≤ d) (T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
        (u : ℝ≥0), u ≤ T →
          ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ → ∀ V,
            |pgsemiP hG u f V - f V - (u : ℝ) * pgsemiL f V| ≤
              C * (pgsemiNorm f).toReal * (u : ℝ) ^ 2 := by
  obtain ⟨Ω₀, m₀, P₀, G₀, hp₀, hG₀⟩ :=
    MatrixChaos.exists_isSlBrownian hd (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  let := m₀
  let := hp₀
  obtain ⟨C₀, hC₀, H₀⟩ := small_time_sq hd hG₀
  obtain ⟨C₁, hC₁, H₁⟩ := pgsemi_sub_generator_le d hd T
  refine ⟨C₀ + C₁, by positivity, ?_⟩
  intro N r hN Ω mΩ P hP G hG u hu f hf hn V
  have hb : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  by_cases hs : u ≤ 1
  · rw [pgsemi_driver_eq hG hG₀ u hf.continuous V]
    refine (H₀ hN u hs hf hn V).trans ?_
    gcongr
    linarith
  · refine (H₁ hN hG u hu hf hn V).trans ?_
    have h1 : 1 ≤ (u : ℝ) := NNReal.coe_le_coe.2 (le_of_not_ge hs)
    have h2 : (u : ℝ) ^ ((3 : ℝ) / 2) ≤ (u : ℝ) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    gcongr
    linarith

end IntermittentField.Statements
