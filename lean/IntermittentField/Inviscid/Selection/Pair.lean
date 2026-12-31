module

public import IntermittentField.Inviscid.Selection.L1
public import IntermittentField.Inviscid.Selection.Linf
import IntermittentField.Inviscid.Cell.RegConst

/-!
# (e.A.pair) at `m = 0` (07:101–104, Step 4)

`E‖u^ν - u^μ‖_{L^∞(D)} ≤ C|e| η^{κ₀}` for `0 < μ ≤ ν ≤ σ̄_0(0)`, `η = ν/σ̄_0(0)`: the interpolation inequality
with `ϑ = α` and `r = η^{κ₁/(d+α)}`, the `L¹` bound (e.inv.L1) and the Hölder moments of Lemma 7.1(ii).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The exponents of the interpolation step: with `r = η^{κ/(d+α)}`, both `r^{-d} η^κ` and `r^α` are `η^{κα/(d+α)}`. -/
private theorem ivselA_pair_exp {η κ α : ℝ} (hη : 0 < η) (hα : 0 < α) (n : ℕ) (hn : (0 : ℝ) < n) :
    ((η ^ (κ / (n + α))) ^ n)⁻¹ * η ^ κ = η ^ (κ * α / (n + α)) ∧
      (η ^ (κ / (n + α))) ^ α = η ^ (κ * α / (n + α)) := by
  have hna : (0 : ℝ) < n + α := by linarith
  refine ⟨?_, by rw [← Real.rpow_mul hη.le]; congr 1; ring⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, ← Real.rpow_neg (by positivity), ← Real.rpow_add hη]
  congr 1
  field_simp
  ring

/-- Pointwise bound for the increment, in `[0, ∞]`. -/
private theorem ivselA_pair_pointwise (e : Vec d) (ω : ℤ → ShellField d) (μ ν : {v : ℝ // 0 < v})
    (hμν : μ.1 ≤ ν.1) {α r CH Kν Kμ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hCH : 0 ≤ CH)
    (hKν : 0 ≤ Kν) (hKμ : 0 ≤ Kμ)
    (h₁ : ∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
      v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        (fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω ν.1) x) ∧
      ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        |v x - v y| ≤ CH * Kν * vecNorm e * euclideanDist x y ^ α)
    (h₂ : ∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
      v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        (fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω μ.1) x) ∧
      ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        |v x - v y| ≤ CH * Kμ * vecNorm e * euclideanDist x y ^ α) :
    ivselA_linf (ivderiv_w e ω ν.1 - ivderiv_w e ω μ.1) ≤
      ENNReal.ofReal (2 ^ d * d * (r ^ d)⁻¹) * (∫⁻ t in Ioc 0 ν.1, ENNReal.ofReal (ivderiv_L1 e ω t)) +
        ENNReal.ofReal (2 ^ d * d * r ^ α * CH * vecNorm e) * (ENNReal.ofReal Kν + ENNReal.ofReal Kμ) := by
  obtain ⟨v₁, hc₁, ha₁, hH₁⟩ := h₁
  obtain ⟨v₂, hc₂, ha₂, hH₂⟩ := h₂
  have hn := vecNorm_nonneg e
  refine (ivselA_linf_le e ω μ.2 hμν hα hα1 hr hr1 (by positivity) (by positivity) hc₁ hc₂ ha₁ ha₂ hH₁ hH₂).trans ?_
  have hℓ : 0 ≤ ∫ τ in μ.1..ν.1, ivderiv_L1 e ω τ :=
    intervalIntegral.integral_nonneg hμν fun t _ ↦ ivderiv_L1_nonneg e ω t
  have hc₁ : 0 ≤ (2 : ℝ) ^ d * d * (r ^ d)⁻¹ := by positivity
  have hc₂ : 0 ≤ (2 : ℝ) ^ d * d * r ^ α * CH * vecNorm e := by positivity
  have key : ENNReal.ofReal (2 ^ d * d * ((r ^ d)⁻¹ * (∫ τ in μ.1..ν.1, ivderiv_L1 e ω τ) +
      r ^ α * (CH * Kν * vecNorm e + CH * Kμ * vecNorm e))) =
      ENNReal.ofReal (2 ^ d * d * (r ^ d)⁻¹) * ENNReal.ofReal (∫ τ in μ.1..ν.1, ivderiv_L1 e ω τ) +
        ENNReal.ofReal (2 ^ d * d * r ^ α * CH * vecNorm e) * (ENNReal.ofReal Kν + ENNReal.ofReal Kμ) := by
    rw [show 2 ^ d * d * ((r ^ d)⁻¹ * (∫ τ in μ.1..ν.1, ivderiv_L1 e ω τ) +
      r ^ α * (CH * Kν * vecNorm e + CH * Kμ * vecNorm e)) = 2 ^ d * d * (r ^ d)⁻¹ *
        (∫ τ in μ.1..ν.1, ivderiv_L1 e ω τ) + 2 ^ d * d * r ^ α * CH * vecNorm e * (Kν + Kμ) by ring,
      ENNReal.ofReal_add (mul_nonneg hc₁ hℓ) (mul_nonneg hc₂ (add_nonneg hKν hKμ)),
      ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂, ENNReal.ofReal_add hKν hKμ]
  rw [key]
  gcongr
  exact ivselA_ofReal_integral_le e ω μ.2 hμν

/-- (e.A.pair) at `m = 0`: `E‖u^ν_0[ξ] - u^μ_0[ξ]‖_{L^∞(□_0)} ≤ C|ξ| (ν/σ̄_0(0))^{κ₀}` for `μ ≤ ν ≤ σ̄_0(0)`, for the
rotation-invariant shell models, with `C, κ₀` independent of the model (07:101–104). -/
theorem ivselA_pair (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ κ₀ C : ℝ, (0 < κ₀ ∧ κ₀ < 1) ∧ 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) →
      let u : {v : ℝ // 0 < v} → Vec d → (ℤ → ShellField d) → Vec d → ℝ := fun ν ξ ω ↦
        TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0
      ∀ (ξ : Vec d) (μ ν : {v : ℝ // 0 < v}), μ.1 ≤ ν.1 → ν.1 ≤ s₀ →
        ∫⁻ ω, eLpNorm (fun x ↦ u ν ξ ω x - u μ ξ ω x) ⊤ (volume.restrict (cube 0 0)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * vecNorm ξ * (ν.1 / s₀) ^ κ₀) := by
  obtain ⟨CH, hCH, CtH, hCtH, hHM⟩ := ivselA_holder_moment d hd cstar hc
  obtain ⟨Ct1, hCt1, hL1⟩ := ivselA_L1 d hd cstar hc
  obtain ⟨Creg, hCreg, hreg⟩ := ivcell_exists_regConst d cstar hc (max Ct1 CtH)
  obtain ⟨κ₁, γ1, hκ₁, hγ1, hL1γ⟩ := hL1 Creg ((le_max_left _ _).trans hCreg) hreg
  obtain ⟨γ2, hγ2, -, hHMγ⟩ := hHM Creg ((le_max_right _ _).trans hCreg)
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hα, B, hB, hmom⟩ := hHMγ γ hγ (hle.trans (min_le_right _ _))
  obtain ⟨CL, hCL, hL1M⟩ := hL1γ γ hγ (hle.trans (min_le_left _ _))
  set α := ivpre_alpha Creg γ with hαdef
  have hα0 : 0 < α := by linarith [hα.1]
  have hα1 : α < 1 := hα.2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set κ₀ := min (κ₁ * α / (d + α)) (1 / 2) with hκ₀
  have hκ₀' : κ₀ ≤ κ₁ * α / (d + α) := min_le_left _ _
  have hκ₀0 : 0 < κ₀ := lt_min (by positivity) (by norm_num)
  set Bt : ℝ := (B ^ (1 / 8 : ℝ)).toReal with hBt
  have hBt0 : 0 ≤ Bt := ENNReal.toReal_nonneg
  refine ⟨κ₀, 2 ^ d * d * (CL + 2 * CH * Bt) + 1, ⟨hκ₀0, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    by positivity, fun M hM hrot s₀ hs₀ ξ μ ν hμν hνs ↦ ?_⟩
  beta_reduce
  have hs₀0 : 0 < s₀ := ν.2.trans_le hνs
  set η := ν.1 / s₀ with hη
  have hη0 : 0 < η := div_pos ν.2 hs₀0
  have hη1 : η ≤ 1 := (div_le_one hs₀0).2 hνs
  set r := η ^ (κ₁ / (d + α)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hη0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hη0.le hη1 (by positivity)
  obtain ⟨Kν, Khν, hKνm, -, hKν1, -, hKν8, -, hKνae⟩ := hmom M hM hrot ν
  obtain ⟨Kμ, Khμ, hKμm, -, hKμ1, -, hKμ8, -, hKμae⟩ := hmom M hM hrot μ
  obtain ⟨-, hL1b⟩ := hL1M M hM hrot s₀ hs₀ ν hνs ξ
  have hEK : ∀ K : (ℤ → ShellField d) → ℝ, Measurable K →
      ∫⁻ ω, ENNReal.ofReal (K ω) ^ (8 : ℝ) ∂M.P.toMeasure ≤ B →
      ∫⁻ ω, ENNReal.ofReal (K ω) ∂M.P.toMeasure ≤ ENNReal.ofReal Bt := fun K hK h8 ↦ by
    refine (ivselA_lintegral_le_rpow (ENNReal.measurable_ofReal.comp hK).aemeasurable (p := 8) (by norm_num)).trans ?_
    rw [hBt, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB.ne)]
    exact ENNReal.rpow_le_rpow h8 (by norm_num)
  have hnξ := vecNorm_nonneg ξ
  have hcH := hCH.le
  have hexp := ivselA_pair_exp (κ := κ₁) hη0 hα0 d (by exact_mod_cast (by omega : 0 < d))
  set c₁ : ℝ := 2 ^ d * d * (r ^ d)⁻¹ with hc₁
  set c₂ : ℝ := 2 ^ d * d * r ^ α * CH * vecNorm ξ with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hKm' : Measurable fun ω ↦ ENNReal.ofReal (Kν ω) + ENNReal.ofReal (Kμ ω) :=
    (ENNReal.measurable_ofReal.comp hKνm).add (ENNReal.measurable_ofReal.comp hKμm)
  have hKm : Measurable fun ω ↦ ENNReal.ofReal c₂ * (ENNReal.ofReal (Kν ω) + ENNReal.ofReal (Kμ ω)) :=
    measurable_const.mul hKm'
  calc ∫⁻ ω, eLpNorm (fun x ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 x -
        TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField μ.1 0 ω)
        (coeffField_isUniformlyElliptic μ.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 x) ⊤
        (volume.restrict (cube 0 0)) ∂M.P.toMeasure
      = ∫⁻ ω, ivselA_linf (ivderiv_w ξ ω ν.1 - ivderiv_w ξ ω μ.1) ∂M.P.toMeasure :=
        lintegral_congr fun ω ↦ ivselA_eLpNorm_diff ξ ω ν μ
    _ ≤ ∫⁻ ω, (ENNReal.ofReal c₂ * (ENNReal.ofReal (Kν ω) + ENNReal.ofReal (Kμ ω)) +
        ENNReal.ofReal c₁ * ∫⁻ t in Ioc 0 ν.1, ENNReal.ofReal (ivderiv_L1 ξ ω t)) ∂M.P.toMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hKνae, hKμae] with ω h1 h2
        have := ivselA_pair_pointwise ξ ω μ ν hμν hα0 hα1.le hr0 hr1 hcH (zero_le_one.trans (hKν1 ω))
          (zero_le_one.trans (hKμ1 ω)) (h1 ξ).1 (h2 ξ).1
        rwa [add_comm] at this
    _ = (∫⁻ ω, ENNReal.ofReal c₂ * (ENNReal.ofReal (Kν ω) + ENNReal.ofReal (Kμ ω)) ∂M.P.toMeasure) +
        ENNReal.ofReal c₁ * ∫⁻ ω, (∫⁻ t in Ioc 0 ν.1, ENNReal.ofReal (ivderiv_L1 ξ ω t)) ∂M.P.toMeasure := by
        rw [lintegral_add_left hKm, lintegral_const_mul' (ENNReal.ofReal c₁) _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c₂ * (ENNReal.ofReal Bt + ENNReal.ofReal Bt) +
        ENNReal.ofReal c₁ * ENNReal.ofReal (CL * vecNorm ξ * η ^ κ₁) := by
        gcongr
        · rw [lintegral_const_mul (ENNReal.ofReal c₂) hKm', lintegral_add_left (f := fun ω ↦ ENNReal.ofReal (Kν ω)) (ENNReal.measurable_ofReal.comp hKνm)]
          gcongr
          · exact hEK Kν hKνm hKν8
          · exact hEK Kμ hKμm hKμ8
    _ = ENNReal.ofReal (c₂ * (Bt + Bt) + c₁ * (CL * vecNorm ξ * η ^ κ₁)) := by
        rw [← ENNReal.ofReal_add hBt0 hBt0, ← ENNReal.ofReal_mul hc₂0, ← ENNReal.ofReal_mul hc₁0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : c₁ * η ^ κ₁ = 2 ^ d * d * η ^ (κ₁ * α / (d + α)) := by
          rw [hc₁, mul_assoc, hexp.1]
        have e2 : c₂ = 2 ^ d * d * η ^ (κ₁ * α / (d + α)) * CH * vecNorm ξ := by
          rw [hc₂, hexp.2]
        have hp : η ^ (κ₁ * α / (d + α)) ≤ η ^ κ₀ := Real.rpow_le_rpow_of_exponent_ge hη0 hη1 hκ₀'
        have hp0 : 0 ≤ η ^ (κ₁ * α / (d + α)) := by positivity
        have hq0 : 0 ≤ η ^ κ₀ := by positivity
        calc c₂ * (Bt + Bt) + c₁ * (CL * vecNorm ξ * η ^ κ₁)
            = 2 ^ d * d * (CL + 2 * CH * Bt) * vecNorm ξ * η ^ (κ₁ * α / (d + α)) := by
              rw [e2, show c₁ * (CL * vecNorm ξ * η ^ κ₁) = CL * vecNorm ξ * (c₁ * η ^ κ₁) by ring, e1]
              ring
          _ ≤ (2 ^ d * d * (CL + 2 * CH * Bt) + 1) * vecNorm ξ * η ^ κ₀ := by
              have h2 : 0 ≤ (2 : ℝ) ^ d * d * (CL + 2 * CH * Bt) := by positivity
              nlinarith [mul_nonneg h2 (mul_nonneg hnξ hq0), mul_nonneg hnξ hq0,
                mul_le_mul_of_nonneg_left hp (mul_nonneg h2 hnξ)]

end IntermittentField
