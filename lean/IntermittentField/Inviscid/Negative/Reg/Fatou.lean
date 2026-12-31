module

public import IntermittentField.Inviscid.Negative.Path.Finite
public import IntermittentField.Inviscid.PreA.EnergyMoments

/-!
# Fatou in `ω`: a subsequence of viscosities with bounded `K^{1/2} R`

`sections/07-inviscid.tex:134-148, 173-182`. For every sequence `ν_k` the quantities
`K_{a,ν_k} + R_{ν_k}²` have first moments bounded uniformly in `k` (`ivcoarse_moments`,
`ivpre_R_moments`), so by Fatou's lemma their `liminf` is finite almost surely: along a subsequence
(depending on `ω`) `K_{a,ν} < ∞` and `K_{a,ν}^{1/2} R_ν ≤ c`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- **Fatou in `ω`**: for `γ ≤ γA` and `a > γ`, for every sequence of viscosities, almost surely a
subsequence has `K_{a,ν} < ∞` and `K_{a,ν}^{1/2} R_ν ≤ c`. -/
theorem ivreg_ae_subsequence (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ a : ℝ, γ < a →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ν : ℕ → {v : ℝ // 0 < v}, ∀ᵐ ω ∂M.P.toMeasure, ∃ (φ : ℕ → ℕ) (c : ℝ), StrictMono φ ∧
        ∀ k, ivcoarse_K M a (ν (φ k)) ω ≠ ⊤ ∧
          Real.sqrt (ivcoarse_K M a (ν (φ k)) ω).toReal * ivpre_R M (ν (φ k)) ω ≤ c := by
  obtain ⟨γ₁, h₁, hK⟩ := ivcoarse_moments d hd cstar hc
  obtain ⟨γ₂, h₂, hR⟩ := ivpre_R_moments d cstar hc
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle a hγa M hM hrot ν ↦ ?_⟩
  obtain ⟨CK, hCK⟩ := hK γ hγ (hle.trans (min_le_left _ _)) a hγa 1 le_rfl
  obtain ⟨B, hBt, hB⟩ := hR γ hγ (hle.trans (min_le_right _ _)) 2
  set Y : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
    ivcoarse_K M a (ν k) ω + ENNReal.ofReal (ivpre_R M (ν k) ω) ^ 2 with hY
  have hYm k : Measurable (Y k) :=
    (ivneg_measurable_K M a (ν k)).add
      ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M (ν k))).pow_const 2)
  have hYb k : ∫⁻ ω, Y k ω ∂M.P.toMeasure ≤ ENNReal.ofReal CK + B := by
    rw [hY, lintegral_add_left (ivneg_measurable_K M a (ν k))]
    refine add_le_add ?_ ?_
    · simpa using hCK M hM hrot (ν k)
    · simpa [ENNReal.rpow_two] using hB M hM hrot (ν k)
  have hlt : ∫⁻ ω, liminf (fun k ↦ Y k ω) atTop ∂M.P.toMeasure < ⊤ :=
    (lintegral_liminf_le hYm).trans_lt ((liminf_le_of_frequently_le'
      (Frequently.of_forall hYb)).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hBt⟩))
  filter_upwards [ae_lt_top' (Measurable.liminf hYm).aemeasurable hlt.ne] with ω hω
  obtain ⟨φ, hφ, hφY⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hω.ne one_ne_zero))
  refine ⟨φ, (liminf (fun k ↦ Y k ω) atTop + 1).toReal, hφ, fun k ↦ ?_⟩
  have hlt' := hφY k
  have htop : liminf (fun k ↦ Y k ω) atTop + 1 ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨hω, ENNReal.one_lt_top⟩).ne
  have hKtop : ivcoarse_K M a (ν (φ k)) ω ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt le_self_add (hlt'.trans (lt_top_iff_ne_top.2 htop)))
  refine ⟨hKtop, ?_⟩
  have hR0 := ivpre_one_le_R M (ν (φ k)) ω
  have h3 := (ENNReal.toReal_strict_mono htop hlt').le
  rw [hY, ENNReal.toReal_add hKtop (by simp), ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith)] at h3
  have hs := Real.sq_sqrt (ENNReal.toReal_nonneg (a := ivcoarse_K M a (ν (φ k)) ω))
  nlinarith [sq_nonneg (Real.sqrt (ivcoarse_K M a (ν (φ k)) ω).toReal - ivpre_R M (ν (φ k)) ω),
    Real.sqrt_nonneg (ivcoarse_K M a (ν (φ k)) ω).toReal]

end IntermittentField
