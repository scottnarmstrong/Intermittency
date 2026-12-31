module

public import IntermittentField.Inviscid.PreA.Moments
public import IntermittentField.Inviscid.PreA.EMoment

/-! # The moment bounds (e.inv.pre.moments) of Lemma 7.1 including `E_ν^16`

`ivpre_moments` with the extra summand `∫ E_ν^16`, for `γ` below the threshold of ABK (5.8). -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- (e.inv.pre.moments) with the sixteenth moment of the localized adjoint error. -/
theorem ivpre_moments_E (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) (C1 : ℝ) (hC1 : 2 ≤ C1)
    (kC : ℕ) (hk : 11 ≤ kC) :
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ Creg * Real.sqrt γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ivpre_alpha Creg γ ∈ Set.Ico (3 / 4 : ℝ) 1 ∧ ∀ q : ℝ, ∃ (B : ℝ≥0∞) (C : ℝ),
          B < ⊤ ∧ 0 < C ∧ ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar), IsRotationInvariant M →
            ∀ ν : {v : ℝ // 0 < v},
              let hP := ivbridge_shellLaw M hM hc
              let α := ivpre_alpha Creg γ
              let X := ivpre_X M hP ν C1 α kC
              let X' := ivpre_X' M hP ν C1 kC
              ((∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ q ∂M.P.toMeasure) +
                (∫⁻ ω, ivpre_E M ν ω ^ (16 : ℝ) ∂M.P.toMeasure) +
                (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (1 - α) * (X ω : ℝ))) ∂M.P.toMeasure) +
                (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (d : ℝ) * (X' ω : ℝ))) ∂M.P.toMeasure) ≤ B) ∧
              ∀ j : ℕ, M.P.toMeasure {ω | j < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(j : ℝ))) := by
  obtain ⟨Ctail, hCt, hmom⟩ := ivpre_moments d cstar hc C1 hC1 kC hk
  obtain ⟨γE, hγE, -, hE⟩ := ivpre_E_moment d cstar hc
  refine ⟨Ctail, hCt, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γA, hγA, hγ32, hcap, hγ⟩ := hmom Creg hCreg
  refine ⟨min γA γE, lt_min hγA hγE, (min_le_left _ _).trans hγ32,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _))
      (by linarith only [hCt, hCreg])).trans hcap, fun γ hγ0 hle ↦ ?_⟩
  obtain ⟨hα, hq⟩ := hγ γ hγ0 (hle.trans (min_le_left _ _))
  obtain ⟨BE, hBE, hEB⟩ := hE γ hγ0 (hle.trans (min_le_right _ _))
  refine ⟨hα, fun q ↦ ?_⟩
  obtain ⟨B, C, hB, hC, h⟩ := hq q
  refine ⟨B + BE, C, ENNReal.add_lt_top.2 ⟨hB, hBE⟩, hC, fun M hM hrot ν ↦ ?_⟩
  obtain ⟨hsum, htail⟩ := h M hM hrot ν
  refine ⟨?_, htail⟩
  rw [show ∀ a b c e : ℝ≥0∞, a + e + b + c = a + b + c + e from fun a b c e ↦ by ring]
  exact add_le_add hsum (hEB M hM ν)

end IntermittentField
