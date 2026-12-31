module

public import IntermittentField.Signed.Rate.Path
import IntermittentField.Inviscid.Balance.Event.Prob
import IntermittentField.Inviscid.Balance.LpLim.Moment
import IntermittentField.Inviscid.Balance.LpLim.Small
import IntermittentField.Inviscid.Negative.Path.Finite
import IntermittentField.Inviscid.PreA.EnergyMoments

/-!
# Step 2 of the proof of (e.A.signed): Hölder in `ℙ`

`sections/07-inviscid.tex:168-172`. Hölder's inequality in `ℙ` with exponents `1/(1-θ)` and `1/θ`:
`∫ f^{(1-θ)p} g^{θp} ≤ (∫ f^p)^{1-θ} (∫ g^p)^θ` (`ivbal_holder`); the `p`-th moment of
`ρ_ν + ρ_μ = K^{1/2}R + K'^{1/2}R'` is bounded uniformly (`sgrate_root_moment`, from `ivcoarse_moments` and
`ivpre_R_moments`), and that of `Δ` follows from the one of each `‖u^ν_0[e_k] - u^μ_0[e_k]‖_{L^∞}`
(`sgrate_diff_moment`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The `p`-th moment of the majorant `κ f^{1-θ} g^θ` by Hölder, from those of `f` and `g`. -/
theorem sgrate_majorant_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    {κ B D : ℝ≥0∞} (hκ : κ ≠ ⊤) (hB : ∫⁻ ω, f ω ^ p ∂P ≤ B) (hD : ∫⁻ ω, g ω ^ p ∂P ≤ D) :
    ∫⁻ ω, (κ * f ω ^ (1 - θ) * g ω ^ θ) ^ p ∂P ≤ κ ^ p * (B ^ (1 - θ) * D ^ θ) := by
  have e : ∀ ω, (κ * f ω ^ (1 - θ) * g ω ^ θ) ^ p =
      κ ^ p * (f ω ^ ((1 - θ) * p) * g ω ^ (θ * p)) := fun ω ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc]
  simp only [e]
  rw [lintegral_const_mul' _ _ ?_]
  · gcongr
    have h := ivbal_holder (P := P) (hf.pow_const p) (hg.pow_const p) hθ0 hθ1
    simp only [← ENNReal.rpow_mul, mul_comm p] at h
    refine h.trans ?_
    gcongr
  · exact ENNReal.rpow_ne_top_of_nonneg hp.le hκ

variable {d : ℕ}

/-- `p`-th moment of `Δ` from the ones of its summands. -/
theorem sgrate_diff_moment [NeZero d] (P : Measure (ℤ → ShellField d)) (ν μ : {v : ℝ // 0 < v}) {p : ℝ}
    (hp : 1 ≤ p) {D : ℝ≥0∞} (h : ∀ k, ∫⁻ ω, ivbalDiff ν μ ω (Pi.single k 1) ^ p ∂P ≤ D) :
    ∫⁻ ω, sgrate_diff ν μ ω ^ p ∂P ≤ (d : ℝ≥0∞) ^ p * D := by
  have hm k : Measurable fun ω ↦ ivbalDiff ν μ ω (Pi.single k 1) ^ p :=
    (ivbal_measurable_diff ν μ (Pi.single k 1 : Vec d)).pow_const p
  calc ∫⁻ ω, sgrate_diff ν μ ω ^ p ∂P
      ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ (p - 1) * ∑ k, ivbalDiff ν μ ω (Pi.single k 1) ^ p ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d))
          (fun k ↦ ivbalDiff ν μ ω (Pi.single k 1)) hp
        simpa [sgrate_diff] using this
    _ = (d : ℝ≥0∞) ^ (p - 1) * ∑ k, ∫⁻ ω, ivbalDiff ν μ ω (Pi.single k 1) ^ p ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_finsetSum _ fun k _ ↦ hm k]
    _ ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ _k : Fin d, D := by gcongr with k; exact h k
    _ = (d : ℝ≥0∞) ^ p * D := by
        have e : (d : ℝ≥0∞) ^ (p - 1) * d = (d : ℝ≥0∞) ^ p := by
          conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, e]

/-- `K^{1/2} R ≤ K + R²`. -/
theorem sgrate_root_le [NeZero d] (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (ivbalRoot M a ν ω) ≤ ivcoarse_K M a ν ω + ENNReal.ofReal (ivpre_R M ν ω) ^ 2 := by
  have hR := ivpre_one_le_R M ν ω
  have hk := Real.sq_sqrt (ENNReal.toReal_nonneg (a := ivcoarse_K M a ν ω))
  have h1 : ivbalRoot M a ν ω ≤ (ivcoarse_K M a ν ω).toReal + ivpre_R M ν ω ^ 2 := by
    unfold ivbalRoot
    nlinarith [sq_nonneg (Real.sqrt (ivcoarse_K M a ν ω).toReal - ivpre_R M ν ω),
      Real.sqrt_nonneg (ivcoarse_K M a ν ω).toReal, ENNReal.toReal_nonneg (a := ivcoarse_K M a ν ω)]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (sq_nonneg _), ENNReal.ofReal_pow (by linarith)]
  exact add_le_add ENNReal.ofReal_toReal_le le_rfl

/-- **Moments of `ρ_ν + ρ_μ`**, uniform in `ν`, `μ` and the shell model. -/
theorem sgrate_root_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ a : ℝ, γ < a → ∀ p : ℝ, 1 ≤ p →
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ν μ : {v : ℝ // 0 < v},
        ∫⁻ ω, ENNReal.ofReal (ivbalRoot M a ν ω + ivbalRoot M a μ ω) ^ p ∂M.P.toMeasure ≤ B := by
  obtain ⟨γ₁, h₁, hK⟩ := ivcoarse_moments d hd cstar hc
  obtain ⟨γ₂, h₂, hR⟩ := ivpre_R_moments d cstar hc
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle a hγa p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨CK, hCK⟩ := hK γ hγ (hle.trans (min_le_left _ _)) a hγa p hp
  obtain ⟨BR, hBR, hR'⟩ := hR γ hγ (hle.trans (min_le_right _ _)) (2 * p)
  -- one viscosity: `∫ (K + R²)^p ≤ 2^p (C + B)`
  have hY (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
      (ν : {v : ℝ // 0 < v}) : ∫⁻ ω, (ivcoarse_K M a ν ω + ENNReal.ofReal (ivpre_R M ν ω) ^ 2) ^ p
        ∂M.P.toMeasure ≤ 2 ^ p * (ENNReal.ofReal CK + BR) := by
    have hm : Measurable fun ω ↦ ivcoarse_K M a ν ω ^ p := (ivneg_measurable_K M a ν).pow_const p
    calc _ ≤ ∫⁻ ω, 2 ^ p * (ivcoarse_K M a ν ω ^ p + ENNReal.ofReal (ivpre_R M ν ω) ^ (2 * p))
          ∂M.P.toMeasure := by
          refine lintegral_mono fun ω ↦ (ivbal_rpow_add_le _ _ hp0).trans (le_of_eq ?_)
          congr 2
          rw [ENNReal.rpow_mul, ENNReal.rpow_two]
      _ = 2 ^ p * (∫⁻ ω, ivcoarse_K M a ν ω ^ p ∂M.P.toMeasure +
            ∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (2 * p) ∂M.P.toMeasure) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)),
            lintegral_add_left hm]
      _ ≤ _ := by
          gcongr
          · exact hCK M hM hrot ν
          · exact hR' M hM hrot ν
  have h2p : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)
  have hCm : (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal CK + BR) ≠ ⊤ :=
    ENNReal.mul_ne_top h2p (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hBR.ne⟩)
  refine ⟨2 ^ p * (2 ^ p * (ENNReal.ofReal CK + BR) + 2 ^ p * (ENNReal.ofReal CK + BR)),
    ENNReal.mul_ne_top h2p (ENNReal.add_ne_top.2 ⟨hCm, hCm⟩), fun M hM hrot ν μ ↦ ?_⟩
  have hmY (ν : {v : ℝ // 0 < v}) : Measurable fun ω ↦
      (ivcoarse_K M a ν ω + ENNReal.ofReal (ivpre_R M ν ω) ^ 2) ^ p :=
    ((ivneg_measurable_K M a ν).add ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M ν)).pow_const 2)).pow_const p
  calc _ ≤ ∫⁻ ω, 2 ^ p * ((ivcoarse_K M a ν ω + ENNReal.ofReal (ivpre_R M ν ω) ^ 2) ^ p +
        (ivcoarse_K M a μ ω + ENNReal.ofReal (ivpre_R M μ ω) ^ 2) ^ p) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow ?_ hp0.le).trans (ivbal_rpow_add_le _ _ hp0)
        rw [ENNReal.ofReal_add (ivbalRoot_nonneg M a ν ω) (ivbalRoot_nonneg M a μ ω)]
        exact add_le_add (sgrate_root_le M a ν ω) (sgrate_root_le M a μ ω)
    _ = 2 ^ p * (∫⁻ ω, (ivcoarse_K M a ν ω + ENNReal.ofReal (ivpre_R M ν ω) ^ 2) ^ p ∂M.P.toMeasure +
        ∫⁻ ω, (ivcoarse_K M a μ ω + ENNReal.ofReal (ivpre_R M μ ω) ^ 2) ^ p ∂M.P.toMeasure) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)),
          lintegral_add_left (hmY ν)]
    _ ≤ _ := by gcongr <;> exact hY M hM hrot _

end IntermittentField
