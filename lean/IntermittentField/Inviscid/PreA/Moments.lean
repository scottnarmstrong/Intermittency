module

public import IntermittentField.Inviscid.PreA.DepthMoments
public import IntermittentField.Inviscid.PreA.EnergyMoments

/-! # The moment bounds (e.inv.pre.moments) of Lemma 7.1

The bound for `E_ν^16` is not part of this file: it needs ABK26 (5.8) (`s5_error_moment_bound`). -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- (e.inv.pre.moments) for `R_ν`, `3^{4(1-α)X_ν}`, `3^{4dX'_ν}` and the tail of `X_ν`, uniformly in the
viscosity and the rotation invariant shell models, for the SS literal depth with parameters `C1 ≥ 2`,
`kC ≥ 11` and every `C_reg` above the SS tail threshold; `α = 1 - C_reg √γ ∈ [3/4, 1)`. -/
theorem ivpre_moments (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) (C1 : ℝ) (hC1 : 2 ≤ C1)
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
                (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (1 - α) * (X ω : ℝ))) ∂M.P.toMeasure) +
                (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (d : ℝ) * (X' ω : ℝ))) ∂M.P.toMeasure) ≤ B) ∧
              ∀ j : ℕ, M.P.toMeasure {ω | j < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(j : ℝ))) := by
  obtain ⟨Ctail, hCt, hdep⟩ := ivpre_depthMoments d cstar hc C1 hC1 kC hk
  refine ⟨Ctail, hCt, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γD, hγD, hγ32, hcap, hD⟩ := hdep Creg hCreg
  obtain ⟨γR, hγR, hR⟩ := ivpre_R_moments d cstar hc
  refine ⟨min γD γR, lt_min hγD hγR, (min_le_left _ _).trans hγ32,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _))
      (by linarith only [hCt, hCreg])).trans hcap, fun γ hγ hsmall ↦ ?_⟩
  obtain ⟨hα, BD, C, hBD, hC, hD⟩ := hD γ hγ (hsmall.trans (min_le_left _ _))
  refine ⟨hα, fun q ↦ ?_⟩
  obtain ⟨BR, hBR, hR⟩ := hR γ hγ (hsmall.trans (min_le_right _ _)) q
  refine ⟨BR + BD, C, ENNReal.add_lt_top.2 ⟨hBR, hBD⟩, hC, fun M hM hrot ν ↦ ?_⟩
  obtain ⟨hsum, htail⟩ := hD M hM ν
  refine ⟨?_, htail⟩
  rw [add_assoc]
  exact add_le_add (hR M hM hrot ν) hsum

end IntermittentField
