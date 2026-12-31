module

public import IntermittentField.Inviscid.Limit.Scale
public import IntermittentField.Inviscid.Selection.Osc
public import IntermittentField.Inviscid.Selection.Pair
import IntermittentField.Inviscid.Limit.Sup
import IntermittentField.Inviscid.Bridge.Diffusivity

/-!
# (e.A.pair) and (e.A.osc) at every `m` (07:111, Step 6)

By `ivscale_solution` (the `L^∞` norm on `□_m` is `3^m` times that on `□_0` of the dilated sample at the viscosity
`3^{-γm}ν`), the invariance of the law under `T_m`, and `ν/σ̄_m(0) = 3^{-γm}ν/σ̄_0(0)` (`ivscale_eta`), the bounds of
`ivselA_pair` and `ivselA_osc` at `m = 0` give the bounds at every `m`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- Positivity of the limits `s₀ m`, and the ratio identity `ν / s₀ m = ν' / s₀ 0`, `ν' = 3^{-γm}ν`. -/
private theorem ivlim_s0_facts (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ3 : ℝ, 0 < γ3 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ3 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      (∀ m, 0 < s₀ m) ∧ ∀ (m : ℤ) (ν : {v : ℝ // 0 < v}),
        ν.1 / s₀ m = (ivscale_viscosity γ m ν).1 / s₀ 0 := by
  obtain ⟨γ3, hγ3, hbd⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  refine ⟨γ3, hγ3, fun γ hγ hle M hM s₀ hs ↦ ⟨fun m ↦ ?_, fun m ν ↦ ?_⟩⟩
  · obtain ⟨s', hs', -⟩ := hbd γ hγ hle M hM
    have := ivlim_neBot
    exact (tendsto_nhds_unique (hs m) (hs' m).2.1).symm ▸ (hs' m).1
  · simpa using ivscale_eta M hM hc s₀ hs 0 m ν

/-- (e.A.pair) at every `m`. -/
theorem ivlim_pair_all (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ κ₀ C : ℝ, (0 < κ₀ ∧ κ₀ < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ (m : ℤ) (ξ : Vec d) (μ ν : {v : ℝ // 0 < v}), μ.1 ≤ ν.1 → ν.1 ≤ s₀ m →
        ∫⁻ ω, eLpNorm (fun x ↦ ivlim_sol m ξ ω ν x - ivlim_sol m ξ ω μ x) ⊤ (volume.restrict (cube 0 m))
          ∂M.P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ m * vecNorm ξ * (ν.1 / s₀ m) ^ κ₀) := by
  obtain ⟨γ1, hγ1, hpair⟩ := ivselA_pair d hd cstar hc
  obtain ⟨γ2, hγ2, hs0⟩ := ivlim_s0_facts d hd cstar hc
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hle ↦ ?_⟩
  obtain ⟨κ₀, C, hκ, hC, hb⟩ := hpair γ hγ (hle.trans (min_le_left _ _))
  refine ⟨κ₀, C, hκ, fun M hM hrot s₀ hs m ξ μ ν hμν hνs ↦ ?_⟩
  obtain ⟨hpos, hratio⟩ := hs0 γ hγ (hle.trans (min_le_right _ _)) M hM s₀ hs
  have hP := ivbridge_shellLaw M hM hc
  have hprop := ivbridge_regEvent_properties M hM hc
  have hM' := hM
  obtain ⟨rfl, -, -⟩ := hM'
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hprop.1).2 hprop.2.1
  set ν' := ivscale_viscosity M.gamma m ν with hν'
  set μ' := ivscale_viscosity M.gamma m μ with hμ'
  have hp3 : 0 ≤ (3 : ℝ) ^ (-M.gamma * (m : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hμν' : μ'.1 ≤ ν'.1 := mul_le_mul_of_nonneg_left hμν hp3
  have hνs' : ν'.1 ≤ s₀ 0 := by
    have h1 := hratio m ν
    have h2 : ν.1 / s₀ m ≤ 1 := (div_le_one (hpos m)).2 hνs
    rw [h1] at h2
    exact (div_le_one (hpos 0)).1 h2
  have hb' := hb M hM hrot (s₀ 0) (hs 0) ξ μ' ν' hμν' hνs'
  have hmeas : Measurable fun ω : ℤ → ShellField d ↦ eLpNorm (fun y ↦ ivlim_sol 0 ξ ω ν' y - ivlim_sol 0 ξ ω μ' y)
      ⊤ (volume.restrict (cube (0 : Vec d) 0)) := by
    have e : (fun ω : ℤ → ShellField d ↦ eLpNorm (fun y ↦ ivlim_sol 0 ξ ω ν' y - ivlim_sol 0 ξ ω μ' y)
        ⊤ (volume.restrict (cube (0 : Vec d) 0))) = fun ω ↦
        ivselA_linf (ivderiv_w ξ ω ν'.1 - ivderiv_w ξ ω μ'.1) :=
      funext fun ω ↦ ivselA_eLpNorm_diff ξ ω ν' μ'
    rw [e]
    exact ivlim_measurable_diff ξ ν' μ'
  calc ∫⁻ ω, eLpNorm (fun x ↦ ivlim_sol m ξ ω ν x - ivlim_sol m ξ ω μ x) ⊤ (volume.restrict (cube 0 m))
        ∂M.P.toMeasure
      ≤ ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ m) * eLpNorm (fun y ↦ ivlim_sol 0 ξ (Shell.dilate M.gamma m ω) ν' y -
          ivlim_sol 0 ξ (Shell.dilate M.gamma m ω) μ' y) ⊤ (volume.restrict (cube 0 0)) ∂M.P.toMeasure :=
        lintegral_mono_ae (hae.mono fun ω hω ↦ ivlim_diff_scale_le M hγ hω m ξ ν μ)
    _ = ENNReal.ofReal ((3 : ℝ) ^ m) * ∫⁻ ω, eLpNorm (fun y ↦ ivlim_sol 0 ξ ω ν' y - ivlim_sol 0 ξ ω μ' y) ⊤
          (volume.restrict (cube 0 0)) ∂M.P.toMeasure := by
        have h := (Shell.measurePreserving_dilate hP m).lintegral_comp hmeas
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact congrArg _ h
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ m) * ENNReal.ofReal (C * vecNorm ξ * (ν'.1 / s₀ 0) ^ κ₀) := by
        exact mul_le_mul_right hb' _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) m), ← hratio m ν]
        congr 1
        ring

/-- (e.A.osc) at every `m`. -/
theorem ivlim_osc_all (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ κ' C : ℝ, (0 < κ' ∧ κ' < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m → ∀ p : ℝ, 1 ≤ p →
        (∫⁻ ω, ivlim_osc m ξ ω ν.1 ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m * vecNorm ξ * (ν.1 / s₀ m) ^ (κ' / p)) := by
  obtain ⟨γ1, hγ1, hosc⟩ := ivselA_osc d hd cstar hc
  obtain ⟨γ2, hγ2, hs0⟩ := ivlim_s0_facts d hd cstar hc
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hle ↦ ?_⟩
  obtain ⟨κ', C, hκ, hC, hb⟩ := hosc γ hγ (hle.trans (min_le_left _ _))
  refine ⟨κ', C, hκ, fun M hM hrot s₀ hs m ξ ν hνs p hp ↦ ?_⟩
  obtain ⟨hpos, hratio⟩ := hs0 γ hγ (hle.trans (min_le_right _ _)) M hM s₀ hs
  have hP := ivbridge_shellLaw M hM hc
  have hprop := ivbridge_regEvent_properties M hM hc
  have hM' := hM
  obtain ⟨rfl, -, -⟩ := hM'
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hprop.1).2 hprop.2.1
  set ν' := ivscale_viscosity M.gamma m ν with hν'
  have hp0 : 0 ≤ p := by linarith
  have hip : 0 ≤ 1 / p := by positivity
  have hp3 : 0 ≤ (3 : ℝ) ^ (-M.gamma * (m : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hνs' : ν'.1 ≤ s₀ 0 := by
    have h1 := hratio m ν
    have h2 : ν.1 / s₀ m ≤ 1 := (div_le_one (hpos m)).2 hνs
    rw [h1] at h2
    exact (div_le_one (hpos 0)).1 h2
  have hb' := hb M hM hrot (s₀ 0) (hs 0) ξ ν' hνs' p hp
  have hmeas : Measurable fun ω : ℤ → ShellField d ↦ ivlim_osc 0 ξ ω ν'.1 ^ p :=
    (ivlim_measurable_osc ξ ν'.1).pow_const p
  have h3 : ENNReal.ofReal ((3 : ℝ) ^ m) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (∫⁻ ω, ivlim_osc m ξ ω ν.1 ^ p ∂M.P.toMeasure) ^ (1 / p)
      ≤ (∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ m) * ivlim_osc 0 ξ (Shell.dilate M.gamma m ω) ν'.1) ^ p
          ∂M.P.toMeasure) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hae.mono fun ω hω ↦ ?_)) hip
        exact ENNReal.rpow_le_rpow (ivlim_osc_scale_le M hγ hω m ξ ν.1) hp0
    _ = (ENNReal.ofReal ((3 : ℝ) ^ m) ^ p * ∫⁻ ω, ivlim_osc 0 ξ ω ν'.1 ^ p ∂M.P.toMeasure) ^ (1 / p) := by
        congr 1
        have h := (Shell.measurePreserving_dilate hP m).lintegral_comp hmeas
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 h3)]
        exact congrArg _ h
    _ = ENNReal.ofReal ((3 : ℝ) ^ m) * (∫⁻ ω, ivlim_osc 0 ξ ω ν'.1 ^ p ∂M.P.toMeasure) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ m) * ENNReal.ofReal (C * vecNorm ξ * (ν'.1 / s₀ 0) ^ (κ' / p)) := by
        exact mul_le_mul_right hb' _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) m), ← hratio m ν]
        congr 1
        ring

end IntermittentField
