module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Blocksetup.BlockEllipticityMoments
import SpontaneousStochasticity.Fixed.Membership

/-! # The energy and lower ellipticity moments of the neutral adjoint -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks
open Interfaces Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

/-- At the bottom observation scale the adjoint neutral coefficient has
the lower ellipticity and energy moments used in the diffusivity estimate. -/
theorem exists_reinsertion_neutral_adjoint_moments (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg K1 cH : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 ∧ 8 * γ₀ ≤ 1 / 128 ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      let K := contractionBlockK K1 Creg cH
      Energy.IsActiveEnergyBlock γ cstar ν K⁻¹ m c1 h₀ →
      let h := blockWidth c1 γ
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      let omitted := Finset.Ioc m (m + h₀)
      let κ := retainedShellSum (d := d) (m + h) omitted ∅
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
      ∀ (Ft : ShellGradientL2 P),
        IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft →
      let A (ω : ShellSequence d) := σ *
        (lambdaSq (originCube d m) (1 / 4) (.finite 2)
          (blockCenteredCoeffFamily ν 0 (κ ω) (retainedShellSum_skew (m + h) omitted ∅ ω) true))⁻¹
      let E (ω : ShellSequence d) := Energy.blockNormalizedEnergy ν σ U
        (Energy.blockGradientRealization e Ft ω)
      (MemLp A 3 P.toMeasure ∧ eLpNorm A 3 P.toMeasure ≤ ENNReal.ofReal C) ∧
        (MemLp E 64 P.toMeasure ∧ eLpNorm E 64 P.toMeasure ≤ ENNReal.ofReal K) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH hreg henergy
  obtain ⟨ge, hge, hge32, hgeReg, hge8, HE⟩ :=
    SpontaneousStochasticity.Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH henergy Creg hreg
  obtain ⟨ga, hga, _, _, _, HA⟩ := SpontaneousStochasticity.Blocksetup.blockHolderEllipticityStmt_cond
    Fixed.fixedCutoffIStmt_holds d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Ca, hCa, HA⟩ := HA 3 (by norm_num)
  let γ₀ := min ge ga
  have hreg₁ : 1 ≤ Creg := hreg.choose_spec.choose_spec.choose_spec.2.2.1
  have hγ₀e : γ₀ ≤ ge := min_le_left _ _
  have hγ₀a : γ₀ ≤ ga := min_le_right _ _
  refine ⟨Ca, γ₀, hCa, lt_min hge hga, hγ₀e.trans hge32, ?_, ?_, ?_⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ₀e)
      (zero_le_one.trans hreg₁)) hγ₀e).trans hgeReg
  · exact (mul_le_mul_of_nonneg_left hγ₀e (by norm_num)).trans hge8
  intro γ hγ hr P hP ν m c1 h₀ K hb h U omitted κ σ e he Ft hFt A E
  constructor
  · have H := HA γ (hγ.trans hγ₀a) hr P hP ν m c1 h₀ hb 0 m le_rfl (m + h) omitted ∅
      (Or.inr (Or.inl ⟨rfl, by omega, Or.inl ⟨rfl, rfl⟩⟩)) true
    rw [ENNReal.ofReal_ofNat] at H
    exact H
  · have hh := hb.2.2.2.1
    have hκmem : (fun ω x => κ ω x) ∈ Energy.blockSkewChoices d m h h₀ := Set.mem_insert _ _
    have hm' : (m : ℝ) ≤ ((m + h : ℤ) : ℝ) := by exact_mod_cast (show m ≤ m + h by omega)
    have H := HE γ (hγ.trans hγ₀e) hr P hP ν m c1 h₀ hb _ hκmem true e he 0 m le_rfl hm' Ft hFt
    rw [Real.rpow_intCast] at H
    exact H

end SpontaneousStochasticity.Reinsert
