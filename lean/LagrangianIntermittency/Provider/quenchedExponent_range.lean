module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent
import AnomalousScaling.Frozen.as_upper
import AnomalousScaling.Proof.Main.Observations
import IntermittentField.Block.Remainders.Columns
import LagrangianIntermittency.Floor.Range.Main
import LagrangianIntermittency.Frozen.quenchedExponent_floor

/-! Proof of `LagrangianIntermittency.quenchedExponent_range` (Theorem 3.15(b),
`sections/06-floor.tex:63-70`): `C_reg, γ_SS` from Theorem 3.15(a), `c, C, γ₀` from AZ `as_upper` at the
identity rotation, `e = ξ`, `e' = e_i`; `lirange_range` and `lirange_beyond`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(b) (`01-statements.tex:316–326`): for every unit `ξ`, almost surely, `e.H.range` for
`2 ≤ p ≤ c(γh)^{−1/2}` and every `n` with `ϱ_{n+2} ≤ C_mol/h`, and, if `p_* = c(γh)^{−1/2} ≥ 2`, `e.H.beyond`
for every `p ≥ p_*` (one almost-sure event: the source's intersection with the event of (a)). -/
theorem quenchedExponent_range (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Creg γSS c : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := c * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          ((p - γ * growthExponent d p * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent M p n ξ ω) ∧
        (2 ≤ pstar → ∀ p : ℝ, pstar ≤ p → ∀ n : ℤ,
          molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          (((1 - Creg * Real.sqrt γ) * (p - pstar) + pstar -
              γ * growthExponent d pstar * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent M p n ξ ω) :=
  by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, γSS, hC, hγS, hγ32, Hfl⟩ := quenchedExponent_floor d hd cstar hcstar
  obtain ⟨c, hc0, hc1, Hup⟩ := as_upper d hd cstar hcstar κ hκ
  refine ⟨Creg, γSS, c, hC, hγS, hγ32, hc0, hc1, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨C, γ₀, hC1, hγ₀, -, Hr, Hs⟩ := Hup Cmol hCmol
  refine ⟨C, γ₀, hC1, hγ₀, fun γ hγ hγS' hγ₀' M hM hR ξ hξ ↦ ?_⟩
  intro h pstar
  have hne : ∀ i : Fin d, (Pi.single i 1 : Vec d) ≠ 0 := fun i h0 ↦ by
    have := congrFun h0 i
    simp at this
  have hup : ∀ i : Fin d, ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℤ,
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
      limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal (rotStructure M n ξ (Pi.single i 1) p m 1 ω)) /
        (Real.log 3 * (m - n) : ℝ)) atTop ≤
        ((γ * growthExponent d p * (1 + C / (h * Real.log 3)) : ℝ) : EReal) := fun i ↦
    ((Hs γ hγ hγ₀' M hM hR ξ _ hξ (hne i)).2 1)
  have hkap : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℤ,
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h → 0 < kappa d p := fun p hp2 hpp n hn ↦ by
    have := Proof.main_normalization_pos_of_structureFunction_pos M n (n + 2) ξ
      (Pi.single (⟨0, by omega⟩ : Fin d) 1) p
      (Hr γ hγ hγ₀' p hp2 hpp M hM hR n hn ξ _ hξ (hne _) (n + 2) le_rfl).1
    rwa [normalization, bkrem_vecNorm_single, Real.one_rpow, mul_one] at this
  filter_upwards [Hfl γ hγ hγS' M hM hR, ae_all_iff.2 hup] with ω hfl hup
  refine ⟨fun p hp2 hpp n hn ↦ lirange_range M hp2 ξ ω (hkap p hp2 hpp n hn)
    fun i ↦ hup i p hp2 hpp n hn, fun hps p hpp n hn ↦ ?_⟩
  exact lirange_beyond M hps hpp ξ ω (hkap pstar hps le_rfl n hn)
    (fun i ↦ hup i pstar hps le_rfl n hn)
    (lirange_floor_le_gradExp M n ξ ω fun q hq ↦ (hfl ξ hξ n q hq).1)

end

end LagrangianIntermittency.Provider
