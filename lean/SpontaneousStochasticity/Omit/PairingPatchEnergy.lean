module

public import SpontaneousStochasticity.Omit.AffineEnergy
public import SpontaneousStochasticity.Omit.ComparisonAtWidth
public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Omit.ExpansionRealization
import SpontaneousStochasticity.Omit.BoxSlopeMoments
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Uniform order-eight energies for the two large factors in the pairing -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Blocks Diffstat
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Compare Interfaces.Energy Compare
open scoped ENNReal

/-- Order-64 comparison gradients bound the affine slope coordinates
of any box average in order 16. -/
theorem omission_pairing_slope_coordinates {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (b : ℤ) (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (G : ShellGradientL2 P) (hG : MemLp (⇑G) 64 P.toMeasure)
    (hGn : eLpNorm (⇑G) 64 P.toMeasure ≤ ENNReal.ofReal (1 / 3)) :
    let p := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b G ω).toVec
    ∀ i, MemLp (fun ω => p ω i) 16 P.toMeasure ∧
      eLpNorm (fun ω => p ω i) 16 P.toMeasure ≤ ENNReal.ofReal (4 / 3) := by
  intro p i
  have H := omission_box_slope_coordinate_moment hP b e G i (p := 64) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hG)
  rw [ENNReal.ofReal_ofNat, he] at H
  refine ⟨H.1.mono_exponent (by norm_num), (eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num : (16 : ℝ≥0∞) ≤ 64)).trans (H.2.trans ((add_le_add le_rfl hGn).trans_eq ?_))⟩
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- The neutral field has uniform order-eight normalized energy on
each pairing patch. Both signs satisfy the bound. -/
theorem exists_omission_neutral_patch_energy (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
          let h := blockWidth c1 γ
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ {ρ : ℝ} (hk : IsStationarySkewField P
            (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ),
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 → ∀ adjoint : Bool, ∀ z : Vec d,
          let Fn := stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
          let D := fun ω => blockNormalizedEnergy ν (effectiveDiffusivity P hP m ν)
            (openCube z ((3 : ℝ) ^ (m + 2))) (blockGradientRealization e Fn ω)
          MemLp D 8 P.toMeasure ∧ eLpNorm D 8 P.toMeasure ≤ ENNReal.ofReal K := by
  obtain ⟨γ₀, hg, hg32, _, _, H⟩ := Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH hconstants Creg hreg
  let K := contractionBlockK K1 Creg cH
  have hK : 0 < K := hconstants.2.2.1.trans_le (le_max_left _ _)
  refine ⟨γ₀, K, hg, hg32, hK, ?_⟩
  intro γ hsmall hR P hP ν m c1 h₀ h hblock ρ hk e he adjoint z Fn D
  let κ := fun ω x => retainedShellSum (d := d) (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
  have hκ : κ ∈ blockSkewChoices d m h h₀ := by simp [Interfaces.Common.blockSkewChoices, κ]
  have hml : (m : ℝ) ≤ ((m + 2 : ℤ) : ℝ) := by exact_mod_cast (show m ≤ m + 2 by omega)
  have hlh : ((m + 2 : ℤ) : ℝ) ≤ ((m + h : ℤ) : ℝ) := by
    have hh := hblock.2.2.2.1
    change 4 ≤ h at hh
    exact_mod_cast (show m + 2 ≤ m + h by omega)
  have HE := H γ hsmall hR P hP ν m c1 h₀ hblock κ hκ adjoint e he z _ hml hlh Fn
    (omission_signed_correction_spec hP hk ν e adjoint)
  rw [Real.rpow_intCast] at HE
  exact ⟨HE.1.mono_exponent (by norm_num),
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (8 : ℝ≥0∞) ≤ 64)).trans HE.2⟩

end SpontaneousStochasticity.Omit
