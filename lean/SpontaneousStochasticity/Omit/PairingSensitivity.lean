module

public import SpontaneousStochasticity.Omit.ComparisonDerivative
public import SpontaneousStochasticity.Omit.ComparisonAtWidth
public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Omit.FullSlopePair
import SpontaneousStochasticity.Contract.ComparisonFlux
import SpontaneousStochasticity.Blocksetup.ContractionGain
import SpontaneousStochasticity.Gain.Contraction
import SpontaneousStochasticity.Gain.ActiveVarianceInterface
import SpontaneousStochasticity.Compare.InterfaceFields
import SpontaneousStochasticity.Compare.InterfaceTail
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The sensitivities in the main term of the omission pairing -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Blocks Diffstat
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Compare Interfaces.Contract Interfaces.Energy Compare
open scoped ENNReal InnerProductSpace

/-- At the two paired cutoff viscosities, the base derivative gives
exactly the absolute sensitivity prefactor. -/
theorem omission_cutoff_sensitivity_readout {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
    |ν.1 * deriv S ν| = (effectiveDiffusivity P hP m ν : ℝ) * cutoffSensitivity P hP m ν := by
  intro S
  unfold cutoffSensitivity
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds ν.2), abs_mul, abs_of_nonneg ν.2.le]
  change ν.1 * |deriv S ν| = (effectiveDiffusivity P hP m ν : ℝ) *
    (ν.1 * |deriv S ν| / (effectiveDiffusivity P hP m ν : ℝ))
  field_simp [(effectiveDiffusivity P hP m ν).2.ne']

/-- The order-two oscillation of the comparison gradient controls
the covariance error in the paired slopes. -/
theorem omission_pairing_slope_error {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (b : ℤ) (e : Vec d) (G H : ShellGradientL2 P)
    (hG : G ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hH : H ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    {V : ShellSequence d → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : MemLp V 32 P.toMeasure) (hVn : eLpNorm V 32 P.toMeasure ≤ ENNReal.ofReal δ)
    (hHn : eLpNorm (⇑H) 64 P.toMeasure ≤ ENNReal.ofReal (1 / 3))
    (hVpt : ∀ᵐ ω ∂P.toMeasure,
      Algsuperdiff.Section4.Support.normalizedL2On (openCube (0 : Vec d) ((3 : ℝ) ^ b))
        (fun x => ‖shellRealization G ω x - omissionBoxAverage hP b G ω‖) ≤ V ω) :
    let a := ⟪stationaryFullGradient P e (omissionBoxAverage hP b G),
      stationaryFullGradient P e (omissionBoxAverage hP b H)⟫_ℝ
    |a - ⟪stationaryFullGradient P e G, stationaryFullGradient P e H⟫_ℝ| ≤ δ := by
  intro a
  have hcov := omission_full_box_slope_error hP b e G H hG hH (hV.mono_exponent (by norm_num)) hVpt
  have hv := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 32)).trans hVn
  have hh : eLpNorm (⇑H) 2 P.toMeasure ≤ 1 :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 64)).trans
      (hHn.trans ((ENNReal.ofReal_le_ofReal (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq ENNReal.ofReal_one))
  exact (ENNReal.ofReal_le_ofReal_iff hδ).1 (hcov.trans ((mul_le_mul' hv hh).trans_eq (mul_one _)))

/-- The gain estimate supplies positivity of the derivative of the
same dimensionful clipped law used in the omission statement. -/
theorem exists_omission_positive_comparison_derivative (d : ℕ) [NeZero d] (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (Creg K1 cH : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) :
    ∀ c1 : ℝ, 0 < c1 → c1 ≤ 1 →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m h₀ : ℤ),
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
          ∀ {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hk : IsStationarySkewField P κ ρ),
            isOmissionComparisonSkew P hP ψ hd ν m (blockWidth c1 γ) h₀ κ →
          let S := fun s => shellEffectiveConductivity (shellSkewCoeffLaw P s hk)
          0 < deriv S (effectiveDiffusivity P hP m ν) := by
  intro c1 hc1 hc1₁
  obtain ⟨g, hg, hg32, _, _, H⟩ :=
    Blocksetup.contractionGainStmt_cond
      (Gain.comparisonContractionStmt_cond comparisonFieldPropertiesStmt_holds comparisonTailStmt_holds
        comparisonFieldVarianceStmt_holds) Gain.comparisonGainActiveVarianceStmt_cond
      ψ hψ d cstar hd hcstar Creg hreg K1 cH hconstants c1 hc1 hc1₁
  refine ⟨g, hg, hg32, ?_⟩
  intro γ hγ hR P hP ν m h₀ hblock e he κ ρ hk hκ S
  obtain ⟨F, hF, _, hder⟩ :=
    Contract.contraction_comparison_flux_family hP hd ψ hψ ν m (blockWidth c1 γ) h₀ e he hk hκ
  have hD := ((H γ hγ hR P hP ν m h₀ hblock) e he F hF).2.1
  rw [hder] at hD
  exact pos_of_mul_pos_right hD (effectiveDiffusivity P hP m ν).2.le

end SpontaneousStochasticity.Omit
