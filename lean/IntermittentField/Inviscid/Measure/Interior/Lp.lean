module

public import IntermittentField.Inviscid.Measure.Assembly.Polar
public import IntermittentField.Inviscid.Balance.LpLim.Main
import IntermittentField.Inviscid.PreA.EnergyMoments

/-!
# `L^p(ℙ)` convergence of the polarized interior energies (Step 1 of Theorem 3.1(d), 07:252-256)

`ivmeasC_lp_scalar`: for `χ ∈ C_c^∞(D)`, `∫ χ dq^ν_ξ = σ̄_0(ν)⁻¹ ∫_D χ ν|∇u^ν_0[ξ]|²` tends to `σ₀⁻¹ 𝓘_ξ(χ)` in
`L^p(ℙ)` as `ν ↓ 0` (`ivbal_limit` for the energy, the moment bound `ivpre_R_moments` for the factor
`σ̄_0(ν)⁻¹ - σ₀⁻¹`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `∫ χ dq^ν_ξ = σ̄_0(ν)⁻¹ ∫_D χ ν |∇u^ν_0[ξ]|²`. -/
theorem ivmeasC_integral_q (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    (χ : Vec d → ℝ) : ∫ x, χ x ∂ivmeasB_q M ν ω ξ = (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ *
      ∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x) := by
  rw [ivmeasB_integral_q, ← ivmeasA_cube_zero, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [ivmeasB_f, div_eq_inv_mul]
  ring

/-- **Step 1, `L^p` part**: `∫ χ dq^ν_ξ → σ₀⁻¹ 𝓘_ξ(χ)` in `L^p(ℙ)` as `ν ↓ 0`, for every `p > 0`. -/
theorem ivmeasC_lp_scalar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 → ∀ (ξ : Vec d) (χ : Vec d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ cube (0 : Vec d) 0 →
        ∀ p : ℝ, 0 < p →
          Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
            |(∫ x, χ x ∂ivmeasB_q M ν ω ξ) - σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ| ^ p ∂M.P.toMeasure)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hL⟩ := ivbal_limit d hd cstar hcstar
  obtain ⟨γ₂, h₂, hMom⟩ := ivpre_R_moments d cstar hcstar.1
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle M hM hrot s₀ hs σ₀ hσ ξ χ hχ hc hsup p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨B, hB'⟩ := hc.exists_bound_of_continuous hχ.continuous
  have hB : ∀ x, |χ x| ≤ B := fun x ↦ by simpa using hB' x
  obtain ⟨K, hKt, hK⟩ := hMom γ hγ hle.2 (2 * p)
  have hσt : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) := by rw [hσ]; exact hs 0
  have hσ0 : σ₀.1 ≠ 0 := σ₀.2.ne'
  set S : ℝ := σ₀.1 + 1 with hS
  set c : ℝ := B * S * vecNormSq ξ with hc'
  have hsig : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 ≤ S :=
    hσt.eventually (eventually_le_nhds (by rw [hS]; linarith))
  set r : {v : ℝ // 0 < v} → ℝ≥0∞ := fun ν ↦
    ENNReal.ofReal |(sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ - σ₀.1⁻¹| ^ p with hr
  have hrt : Tendsto r (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h0 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        |(sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ - σ₀.1⁻¹|) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
      simpa using ((hσt.inv₀ hσ0).sub_const σ₀.1⁻¹).abs
    have h1 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ENNReal.ofReal
        |(sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ - σ₀.1⁻¹|) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    have := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1
    simpa [hr, Function.comp_def, ENNReal.zero_rpow_of_pos hp] using this
  have hBd : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ 2 ^ p * (ENNReal.ofReal σ₀.1⁻¹ ^ p *
      ∫⁻ ω, ENNReal.ofReal |(∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
        ivbalI M.gamma σ₀ ω ξ χ| ^ p ∂M.P.toMeasure + r ν * (ENNReal.ofReal c ^ p * K)))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h1 := hL γ hγ hle.1 M hM hrot s₀ hs σ₀ hσ ξ χ hχ hc hsup p hp
    have h2 := ENNReal.Tendsto.const_mul h1 (a := ENNReal.ofReal σ₀.1⁻¹ ^ p) (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
    have h3 := ENNReal.Tendsto.mul_const hrt (b := ENNReal.ofReal c ^ p * K) (Or.inr (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hKt.ne))
    have := ENNReal.Tendsto.const_mul (h2.add h3) (a := 2 ^ p) (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBd (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hsig] with ν hν
  set g : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ r ν * (ENNReal.ofReal c * ENNReal.ofReal (ivpre_R M ν ω) ^ 2) ^ p
  have hgm : Measurable g := (measurable_const.mul ((measurable_const.mul
    ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M ν)).pow_const 2)).pow_const p))
  have hpt : ∀ ω, ENNReal.ofReal |(∫ x, χ x ∂ivmeasB_q M ν ω ξ) - σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ| ^ p ≤
      2 ^ p * (ENNReal.ofReal σ₀.1⁻¹ ^ p * ENNReal.ofReal |(∫ x in cube (0 : Vec d) 0,
        χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) - ivbalI M.gamma σ₀ ω ξ χ| ^ p + g ω) := by
    intro ω
    set E := ∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x) with hE
    set I := ivbalI M.gamma σ₀ ω ξ χ
    have e : (∫ x, χ x ∂ivmeasB_q M ν ω ξ) - σ₀.1⁻¹ * I =
        σ₀.1⁻¹ * (E - I) + ((sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ - σ₀.1⁻¹) * E := by
      rw [ivmeasC_integral_q]; ring
    rw [e]
    refine (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))) hp.le).trans ?_
    refine (ivbal_rpow_add_le _ _ hp).trans (mul_le_mul' le_rfl ?_)
    refine add_le_add (le_of_eq ?_) ?_
    · rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        abs_of_pos (inv_pos.2 σ₀.2)]
    · rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ivbal_energy_ofReal M ν ω ξ hB hν) hp.le)
  calc _ ≤ ∫⁻ ω, 2 ^ p * (ENNReal.ofReal σ₀.1⁻¹ ^ p * ENNReal.ofReal |(∫ x in cube (0 : Vec d) 0,
        χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) - ivbalI M.gamma σ₀ ω ξ χ| ^ p + g ω) ∂M.P.toMeasure :=
        lintegral_mono hpt
    _ = 2 ^ p * (ENNReal.ofReal σ₀.1⁻¹ ^ p * ∫⁻ ω, ENNReal.ofReal |(∫ x in cube (0 : Vec d) 0,
        χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) - ivbalI M.gamma σ₀ ω ξ χ| ^ p ∂M.P.toMeasure +
        ∫⁻ ω, g ω ∂M.P.toMeasure) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)),
          lintegral_add_right' _ hgm.aemeasurable,
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
    _ ≤ _ := by
        gcongr
        simp only [g]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
        exact mul_le_mul' le_rfl (ivbal_g_moment M ν c hp.le (hK M hM hrot ν))

end IntermittentField
