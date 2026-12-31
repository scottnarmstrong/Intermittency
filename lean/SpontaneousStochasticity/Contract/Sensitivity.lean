module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Contract.Choices
import SpontaneousStochasticity.Contract.ComparisonFlux
import SpontaneousStochasticity.Contract.Normalize
import SpontaneousStochasticity.Composite.ScalarComparison
import Mathlib.Tactic.Linarith

/-! # The sensitivity across a block

Use the omission and reinsertion estimates for the same retained coefficient
and the gain for the same comparison scalar.
-/

public section

namespace SpontaneousStochasticity.Contract

open Homogenization MeasureTheory ABKHomogenization Grad Diffstat
open Interfaces.Omit Interfaces.Reinsert Interfaces.Contract Interfaces.Blocksetup
open scoped ENNReal

/-- The sensitivity row of sections/05-contraction.tex:164–171.
The constants (c_{mathrm H}) and (K_1) are the common constants of
the block-energy proposition.

Hypotheses: the statements `e.block.widths` (admissible), `l.omission`, `l.reinsertion` and
`e.contraction.gain`. -/
theorem sensitivityBlock_cond
    (h_widths : blockWidthsAdmissibleStmt)
    (h_omission : omissionStmt) (h_reinsertion : reinsertionStmt)
    (h_gain : contractionGainStmt)
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg K1 cH Chom : ℝ, Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
    Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    isOmissionHomogenizationConstant d Chom →
    let K := contractionBlockK K1 Creg cH
    ∃ c2 C1 : ℝ, 0 < c2 ∧ c2 ≤ 1 / 2 ∧ 1 ≤ C1 ∧
      ∀ c1 eps : ℝ, 0 < c1 → c1 ≤ K⁻¹ → 0 < eps → eps ≤ c2 * c1 →
        ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
          ∀ (gamma : ℝ) (hg : 0 < gamma), gamma ≤ gamma0 →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
            (ν : Set.Ioi (0 : ℝ)) (m : ℤ),
            activeScale ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hcstar hg)⟩
              ⟨gamma, hg⟩ ν ≤ m →
            let h := Blocks.blockWidth c1 gamma
            let h0 := omissionLowerWidth d Chom eps gamma
            ENNReal.ofReal (cutoffSensitivity P hP (m + h) ν) ≤
              ENNReal.ofReal (1 - c2 * c1 * Real.sqrt gamma) *
                  ENNReal.ofReal (cutoffSensitivity P hP m ν) +
                ENNReal.ofReal (C1 * (eps * Real.sqrt gamma + gamma * (h0 : ℝ))) *
                  Pairing.localPairingFourthMoment hP Creg m ν := by
  dsimp only
  intro Creg K1 cH Chom hReg hEnergy hHom
  let K := contractionBlockK K1 Creg cH
  obtain ⟨ψ, hψ⟩ := contraction_exists_comparisonBump
  obtain ⟨C5, hC5, hO⟩ := h_omission d cstar hcstar hd Creg K1 cH Chom hReg hEnergy hHom ψ hψ
  obtain ⟨C, hC, hR⟩ := h_reinsertion d cstar hcstar hd Creg K1 cH hReg hEnergy
  obtain ⟨gs, hgs, _, hScalar⟩ := Composite.cutoff_effectiveDiffusivity_comparison d cstar hcstar
  have hCreg : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, hCreg, _⟩ := hReg
    exact hCreg
  let c2 : ℝ := 1 / (32 * C5)
  let C1 : ℝ := (5 / 3) * max C5 C
  have hc2 : 0 < c2 := by dsimp only [c2]; positivity
  have hc2' : c2 ≤ 1 / 4 := (div_le_iff₀ (show 0 < 32 * C5 by positivity)).2
    (by linarith only [hC5])
  have hC1 : 1 ≤ C1 := by
    have := hC5.trans (le_max_left C5 C)
    dsimp only [C1]
    linarith
  refine ⟨c2, C1, hc2, hc2'.trans (by norm_num), hC1, ?_⟩
  intro c1 eps hc1 hcK heps heps'
  have hK : 1 ≤ K := hCreg.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hc11 : c1 ≤ 1 := hcK.trans (inv_le_one_of_one_le₀ hK)
  have hepsHalf : eps ≤ 1 / 2 := heps'.trans
    ((mul_le_of_le_one_right hc2.le hc11).trans (hc2'.trans (by norm_num)))
  obtain ⟨go, hgo, _, _, _, hO⟩ := hO c1 eps hc1 hcK heps hepsHalf
  obtain ⟨gr, hgr, _, _, _, hR⟩ := hR c1 hc1 hcK
  obtain ⟨gg, hgg, _, hregg, h8g, hG⟩ :=
    h_gain ψ hψ d cstar hd hcstar Creg hReg K1 cH hEnergy c1 hc1 hc11
  let limit := min go (min gr (min gg gs))
  have hlimit : 0 < limit := lt_min hgo (lt_min hgr (lt_min hgg hgs))
  obtain ⟨gamma0, hg0, hg0lim, hg032, hChoices⟩ :=
    sensitivityBlockChoices_cond h_widths d Chom C5 C c1 eps limit hHom hC5 hC hc1
      heps hepsHalf heps' hlimit
  refine ⟨gamma0, hg0, hg032, ?_⟩
  intro gamma hg hγ P hP ν m hm
  let h := Blocks.blockWidth c1 gamma
  let h0 := omissionLowerWidth d Chom eps gamma
  have hle : gamma ≤ limit := hγ.trans hg0lim
  have hγg : gamma ≤ gg := hle.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hregime : IsContractionRegime gamma Creg :=
    ⟨hg, hCreg, (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγg)
      (zero_le_one.trans hCreg)) hγg).trans hregg,
      (mul_le_mul_of_nonneg_left hγg (by norm_num)).trans h8g⟩
  obtain ⟨hh, hh0, hhquarter, _, hSmall⟩ := hChoices gamma hg hγ
  have hhq : 4 * h0 ≤ h := by
    exact_mod_cast (show 4 * (h0 : ℝ) ≤ (h : ℝ) by linarith only [hhquarter])
  have hblock : Interfaces.Energy.IsActiveEnergyBlock gamma cstar ν K⁻¹ m c1 h0 :=
    ⟨⟨hg, hcstar, hm⟩, hc1, hcK, hh, hh0, hhq⟩
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let top : ℝ := effectiveDiffusivity P hP (m + h) ν
  let ktr := fun ω x => σ • Interfaces.Compare.clippedComparisonSkew hd ψ
    (Blocks.normalizedUpperBlock P hP ν m h h0) ω x
  have hktr : isOmissionComparisonSkew P hP ψ hd ν m h h0 ktr := fun _ _ => rfl
  obtain ⟨_, _, hk, hkTr, hOd, hOp⟩ :=
    hO gamma hg (hle.trans (min_le_left _ _)) P hP ν m hm hh hh0 hhquarter ktr hktr
  obtain ⟨_, hk', hRd, hRp⟩ :=
    hR gamma hg (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) P hP ν m h0 hm
      hh hh0 hhquarter
  let e : Vec d := Pi.single ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1
  have he : ‖HilbertVec.ofVec e‖ = 1 := by
    have hsq : ‖HilbertVec.ofVec e‖ ^ 2 = 1 := by
      rw [HilbertVec.norm_sq_eq_vecDot, HilbertVec.toVec_ofVec]
      simp only [e, vecDot_single_left, Pi.single_eq_same]
    nlinarith only [hsq, norm_nonneg (HilbertVec.ofVec e)]
  obtain ⟨F, hF, hSeq, hDeq⟩ :=
    contraction_comparison_flux_family hP hd ψ hψ ν m h h0 e he hkTr hktr
  obtain ⟨hσS, hder, hG, hμ, _⟩ := hG gamma hγg hregime P hP ν m h0 hblock e he F hF
  rw [hSeq] at hσS
  rw [hDeq] at hder
  rw [hSeq, hDeq] at hG
  obtain ⟨hrSmall, hoSmall, htSmall⟩ := hSmall _ hμ
  have hγs : gamma ≤ gs := hle.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg (by omega)
  have hRatio := (hScalar gamma hg hγs P hP m ν h.toNat).1
  rw [hCast] at hRatio
  have htop : 0 < top := (effectiveDiffusivity P hP (m + h) ν).2
  have hs : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hθ : 0 ≤ cutoffSensitivity P hP m ν := by
    unfold cutoffSensitivity
    exact div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) hs.le
  let μ := Interfaces.Compare.comparisonVariance gamma cstar σ m h h0
  have hscale : 0 ≤ c1 * Real.sqrt gamma := mul_nonneg hc1.le (Real.sqrt_nonneg _)
  have ha : c2 * c1 * Real.sqrt gamma ≤ μ / 2 := by
    rw [mul_assoc]
    have hq := mul_le_mul_of_nonneg_right hc2' hscale
    linarith only [hq, hμ]
  have hb : (5 / 3) * (C5 * eps * Real.sqrt gamma + C * gamma * (h0 : ℝ)) ≤
      C1 * (eps * Real.sqrt gamma + gamma * (h0 : ℝ)) := by
    have h0r : (0 : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast (show 0 ≤ h0 by omega)
    dsimp only [C1]
    rw [mul_assoc (5 / 3 : ℝ) (max C5 C), mul_add (max C5 C)]
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) heps.le) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le) h0r)) (by norm_num)
  have hFwd := (existsUnique_stationaryCorrection hP hk ν e).unique
    (stationaryCorrection_spec hP hk ν e) (stationaryCorrection_spec hP hk' ν e)
  have hAdj := (existsUnique_stationaryCorrection hP (stationarySkewField_neg hk) ν e).unique
    (stationaryCorrection_spec hP (stationarySkewField_neg hk) ν e)
    (stationaryCorrection_spec hP (stationarySkewField_neg hk') ν e)
  have hRest :
      reinsertionBounds P hP Creg C ν m h h0 e hk =
        reinsertionBounds P hP Creg C ν m h h0 e hk' := by
    simp only [reinsertionBounds, omittedStationaryPairing, hFwd, hAdj]
    rfl
  change (reinsertionBounds P hP Creg C ν m h h0 e hk').1 at hRd
  change (reinsertionBounds P hP Creg C ν m h h0 e hk').2 at hRp
  rw [← hRest] at hRd hRp
  dsimp only [omissionBounds] at hOd hOp
  dsimp only [reinsertionBounds] at hRd hRp
  have h := contraction_normalizeSensitivity (truncation := C5 * eps ^ 2 * gamma ^ 3)
    hs htop hσS
    ((div_nonneg hscale (by norm_num)).trans hμ) hder hG hOd hRd hoSmall hrSmall
    (by positivity) (by simpa only [mul_assoc] using htSmall)
    (by linarith only [hRatio]) hθ ha hb
    (by simpa only [mul_assoc] using hOp) (by
      rw [mul_comm σ (C * gamma * (h0 : ℝ))]
      exact hRp)
  simpa only [cutoffSensitivity, abs_mul, abs_of_pos ν.2, top] using h

end SpontaneousStochasticity.Contract
