module

public import SpontaneousStochasticity.Interfaces.Omit
import SpontaneousStochasticity.Omit.Diffusivity
import SpontaneousStochasticity.Omit.PairingAtWidth
import SpontaneousStochasticity.Blocksetup.ContractionGain

/-! # The common witnesses for the two omission comparisons -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Blocks Grad Diffstat
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Energy
open scoped ENNReal

/-- Both comparisons from sections/05-contraction.tex:175–184, with
one threshold, one constant and the same stationary skew witnesses.
All hypotheses of the conditional form are proved. -/
theorem omissionStmt_cond : omissionStmt := by
  unfold omissionStmt omissionBlockEstimate
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH Chom hreg hconstants hChom K ψ hψ
  obtain ⟨CD, hCD, HD⟩ := omissionDiffusivityStmt_cond d cstar hcstar hd Creg K1 cH Chom hreg hconstants hChom ψ hψ
  obtain ⟨CP, hCP, HP⟩ := exists_omission_pairing_at_width d cstar hd hcstar Creg K1 cH Chom hreg hconstants hChom ψ hψ
  let C := max CD CP
  have hCreg : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact h
  have hK : 1 ≤ K := hCreg.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C, hCD.trans (le_max_left _ _), ?_⟩
  intro c1 eps hc1 hcK heps heps₂
  have hc1₁ := hcK.trans (inv_le_one_of_one_le₀ hK)
  obtain ⟨gD, hgD, _, _, _, HD⟩ := HD c1 eps hc1 hcK heps heps₂
  obtain ⟨gP, hgP, _, HP⟩ := HP c1 eps hc1 hc1₁ ⟨heps, heps₂⟩
  obtain ⟨g, hg, hgt, hg32, hgR, hg8⟩ :=
    Blocksetup.exists_contractionRegime_threshold hCreg (lt_min hgD hgP)
  refine ⟨g, hg, hg32, hgR, hg8, ?_⟩
  intro γ hγ hsmall P hP ν m hactive h h₀ hh hh₀ hquarter κt hκt
  have hγD := hsmall.trans (hgt.trans (min_le_left _ _))
  have hγP := hsmall.trans (hgt.trans (min_le_right _ _))
  have hR : IsContractionRegime γ Creg :=
    ⟨hγ, hCreg, (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall)
      (zero_le_one.trans hCreg)) hsmall).trans hgR, (mul_le_mul_of_nonneg_left hsmall (by norm_num)).trans hg8⟩
  have h4 : 4 * h₀ ≤ h := by exact_mod_cast (show 4 * (h₀ : ℝ) ≤ (h : ℝ) by linarith)
  have hblock : IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ :=
    ⟨⟨hγ, hcstar, hactive⟩, hc1, hcK, hh, hh₀, h4⟩
  obtain ⟨ρ, ρt, hk, hkt, hD⟩ := HD γ hγ hγD P hP ν m hactive hh hh₀ hquarter κt hκt
  let e : Vec d := Pi.single ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1
  have he0 : vecNormSq e = 1 := by simp [vecNormSq, e, vecDot_single_left]
  have he : ‖HilbertVec.ofVec e‖ = 1 := by
    have hs : ‖HilbertVec.ofVec e‖ ^ 2 = 1 :=
      (HilbertVec.norm_sq_eq_vecDot _).trans he0
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hs)
  have hPbound := HP γ hγP hR P hP ν m hblock hk hkt hκt e he
  let σ : ℝ := effectiveDiffusivity P hP m ν
  have hσ : 0 ≤ σ := (effectiveDiffusivity P hP m ν).2.le
  have hθ : 0 ≤ Interfaces.Contract.cutoffSensitivity P hP m ν :=
    div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) hσ
  refine ⟨ρ, ρt, hk, hkt, ?_, ?_⟩
  · exact hD.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) heps.le)
        (Real.sqrt_nonneg _)) hσ)
  · refine hPbound.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
          (pow_nonneg hγ.le _))) hσ) hθ
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hσ) heps.le) (Real.sqrt_nonneg _)

/-- The second conclusion of the omission lemma uses the same constant
and skew witnesses as the diffusivity comparison. -/
theorem omissionPairingStmt_cond : omissionPairingStmt := by
  unfold omissionPairingStmt omissionBlockEstimate
  intro d cstar hcstar hd Creg K1 cH Chom hreg hconstants hChom K ψ hψ
  obtain ⟨C, hC, H⟩ := omissionStmt_cond d cstar hcstar hd Creg K1 cH Chom hreg hconstants hChom ψ hψ
  refine ⟨C, hC, ?_⟩
  intro c1 eps hc1 hcK heps heps₂
  obtain ⟨g, hg, hg32, hgR, hg8, H⟩ := H c1 eps hc1 hcK heps heps₂
  refine ⟨g, hg, hg32, hgR, hg8, ?_⟩
  intro γ hγ hsmall P hP ν m hactive h h₀ hh hh₀ hquarter κt hκt
  obtain ⟨ρ, ρt, hk, hkt, _, hP⟩ := H γ hγ hsmall P hP ν m hactive hh hh₀ hquarter κt hκt
  exact ⟨ρ, ρt, hk, hkt, hP⟩

end SpontaneousStochasticity.Omit
