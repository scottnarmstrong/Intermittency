module

public import MatrixChaos.Noise.CLT.Step
public import MatrixChaos.Noise.CLT.Compare
public import MatrixChaos.Noise.CLT.EnergyLimit
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Noise.Kernel.Density

/-! # The characteristic function of `⟨Φ, E_t⟩`, `Φ ∈ C_c`

`sections/10-pf-noise.tex:50–58` (Step 4 of the proof of Theorem 4.6): for `Φ` continuous with
compact support and bounded `𝓕_{s₀}`-measurable `ζ`, `E[ζ e^{iρ_t⁻¹⟨Φ,E_t⟩}] → E[ζ e^{-V_∞/2}]`,
`V_∞ = (c/d) ∫ tr(Φᵗ Φ Π) dν`. The limit is taken in the order `t → ∞`, `s → ∞`, `L → ∞`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Complex
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem exists_admissible_exponent (hd : 2 ≤ d) (hγ : (d : ℝ) ≤ β ^ 2)
    (hγ' : β ^ 2 < d * (d + 2) / 2) :
    ∃ p : ℝ, 2 < p ∧ p ≤ 3 ∧ energyExponent d (1 / 2) β * (p / 2) < 2 * d := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 0 < β ^ 2 := by linarith
  have hd2 : (0 : ℝ) < d + 2 := by linarith
  set q := d * (d + 2) / β ^ 2 with hq
  have hq2 : 2 < q := by rw [hq, lt_div_iff₀ hβ]; linarith
  have hqβ : β ^ 2 * q = d * (d + 2) := by rw [hq]; exact mul_div_cancel₀ _ hβ.ne'
  refine ⟨min 3 ((2 + q) / 2), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
  have hpq : min 3 ((2 + q) / 2) < q := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h1 : β ^ 2 * min 3 ((2 + q) / 2) < d * (d + 2) := by
    rw [← hqβ]; exact mul_lt_mul_of_pos_left hpq hβ
  unfold energyExponent tensorB
  have e : 4 * (2 * (1 / 2) / ((d : ℝ) + 2)) * β ^ 2 * (min 3 ((2 + q) / 2) / 2) =
      2 * (β ^ 2 * min 3 ((2 + q) / 2)) / (d + 2) := by field_simp; ring
  rw [e, div_lt_iff₀ hd2]; nlinarith

/-- The characteristic function of `ρ_t⁻¹ ⟨Φ, E_t⟩` against `𝓕_{s₀}`-measurable `ζ`. -/
theorem tendsto_integral_mul_exp_funPairing (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hrad : IsRadial φ) (hγ : (d : ℝ) ≤ β ^ 2) (hγ' : β ^ 2 < d * (d + 2) / 2)
    (hE' : IsJointVersion hX β E') {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) (hΦc : Continuous Φ) (hΦs : HasCompactSupport Φ) {R F : ℝ}
    (hΦ : IsAdm R F Φ) (hR : 0 ≤ R) {s0 : ℝ≥0} {ζ : Ω → ℂ}
    (hζm : StronglyMeasurable[augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) s0] ζ) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, ζ ω *
        cexp (((noiseRho d (β ^ 2) t)⁻¹ * funPairing Φ (E' t ω) : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, ζ ω * (Real.exp (-(noiseConst d (β ^ 2) k₀ / d *
        ∫ x, frob ((Φ x)ᵀ * Φ x) (dens ω x) ∂ν ω) / 2) : ℂ) ∂P)) := by
  obtain ⟨p, hp2, hp3, hsub⟩ := exists_admissible_exponent hd hγ hγ'
  obtain ⟨κ, hκ, K, hK, hstep⟩ := approx_step hX hd hk hrad hγ hE' hp2 hp3 hsub hΦ hR hζm hζ
  choose! M hM0 hMb using hstep
  have hc : 0 ≤ noiseConst d (β ^ 2) k₀ / d :=
    div_nonneg (noiseConst_pos_of_satisfiesK2 (by omega) hk hγ).le (Nat.cast_nonneg _)
  have hζm' : AEStronglyMeasurable ζ P :=
    (hζm.mono ((augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))).le s0)).aestronglyMeasurable
  have hb := Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R)
  set c := noiseConst d (β ^ 2) k₀ / d with hcdef
  set E1 : ℝ → ℝ := fun L => F ^ 2 * (2 * d / L * (2 * R + 3) ^ d) with hE1
  have hE10 (L : ℝ) (hL : 0 < L) : 0 ≤ E1 L := by simp only [hE1]; positivity
  refine tendsto_of_approx (a := fun L n => ∫ ω, ζ ω * (Real.exp (-(c * ∑ a ∈
      cubeIndexBox d R (((L : ℝ) + 2) * Real.exp (-n)), ∫ x in innerCube (Real.exp (-n)) ((L : ℝ) + 2) a,
      frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P)
    (b := fun n => ∫ ω, ζ ω * (Real.exp (-(c * ∫ x in Metric.ball 0 R,
      frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P)
    (δ := fun L => c * E1 ((L : ℝ) + 2) / 2 + Real.sqrt (K * E1 ((L : ℝ) + 2)))
    (K := fun L n => 2 * (M ((L : ℝ) + 2) * Real.exp (-κ * n)))
    (N := fun L => max ⌈Real.log ((L : ℝ) + 2)⌉₊ (max ⌈(s0 : ℝ)⌉₊ 1)) ?_ ?_ ?_ ?_ ?_
  · intro L n hn ε hε
    have hL : (2 : ℝ) ≤ (L : ℝ) + 2 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have h1 : Real.log ((L : ℝ) + 2) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
    have h2 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have h3 : s0 ≤ (n : ℝ≥0) := by
      have : ⌈(s0 : ℝ)⌉₊ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      rw [← NNReal.coe_le_coe]
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    filter_upwards [hMb _ hL n h1 h2 h3 ε hε] with t ht
    have : 0 ≤ c * E1 ((L : ℝ) + 2) / 2 := by
      have := hE10 _ (by linarith : (0 : ℝ) < (L : ℝ) + 2); positivity
    linarith
  · intro L n hn
    have hL : (2 : ℝ) ≤ (L : ℝ) + 2 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have h1 : Real.log ((L : ℝ) + 2) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
    exact (norm_integral_mul_exp_cubes_sub_le hX hd hk hE' hΦ hR hc hL h1 hζm' hζ).trans
      (by simp only [hE1]; have := Real.sqrt_nonneg (K * (F ^ 2 * (2 * d / ((L : ℝ) + 2) *
        (2 * R + 3) ^ d))); linarith)
  · refine tendsto_integral_mul_exp_neg hζm' hζ (fun n => ?_) (fun n => .of_forall fun ω => ?_) ?_
    · exact ((integral_integral_frob_energyDensity hX hd hk hE' hΦ.1 hΦ.2.1 hb (n : ℝ≥0)).1.const_mul
        c).aestronglyMeasurable
    · exact mul_nonneg hc (integral_nonneg fun x => frob_gram_energyDensity_nonneg _ _ _ _)
    · filter_upwards [ae_tendsto_integral_frob_energyDensity hd hk hE' hν hΦc hΦs hΦ.2.1 hΦ.2.2]
        with ω h using h.const_mul c
  · intro L
    have := (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_neg_of_pos hκ)))
    simpa using ((this.const_mul (M ((L : ℝ) + 2))).const_mul 2)
  · have h0 : Tendsto (fun L : ℕ => E1 ((L : ℝ) + 2)) atTop (𝓝 0) := by
      have : Tendsto (fun L : ℕ => 2 * (d : ℝ) / ((L : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [hE1] using (((this.mul_const ((2 * R + 3) ^ d)).const_mul (F ^ 2)))
    have h1 : Tendsto (fun L : ℕ => K * E1 ((L : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using h0.const_mul K
    simpa using ((h0.const_mul c).div_const 2).add ((Real.continuous_sqrt.tendsto 0).comp h1)

end MatrixChaos.Noise
