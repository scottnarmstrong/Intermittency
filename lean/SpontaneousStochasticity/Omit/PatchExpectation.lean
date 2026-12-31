module

public import SpontaneousStochasticity.Pairing.RandomScore
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Dirmean.PairingMoment
import SpontaneousStochasticity.Dirmean.HolderMoment

/-! # Integrating the signed local omission errors -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing Dirmean
open scoped ENNReal

/-- The order-four local score, the two order-16 regularity factors, and
an order-eight large factor leave order two for the small factor. The
bound applies equally to both orders of the pairing. -/
theorem omission_patch_expectation {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ)
    (hβ : Creg * Real.sqrt γ < 1 / 2) (m : ℤ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) {f E Y : ShellSequence d → ℝ}
    (hf : AEStronglyMeasurable f P.toMeasure) (hE : MemLp E 2 P.toMeasure)
    (hY : AEStronglyMeasurable Y P.toMeasure)
    {R : ShellSequence d → ℝ≥0∞} (hR : AEMeasurable R P.toMeasure)
    {A C B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hRn : (∫⁻ ω, (R ω) ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal C)
    (hYn : eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B)
    (hpoint : ∀ᵐ ω ∂P.toMeasure,
      ENNReal.ofReal |f ω| ≤ ENNReal.ofReal A *
        (localPairingRandomScore hP Creg m ν z ω * R ω * (R ω * ENNReal.ofReal |Y ω|) * ENNReal.ofReal |E ω|)) :
    Integrable f P.toMeasure ∧
      ENNReal.ofReal |∫ ω, f ω ∂P.toMeasure| ≤
        ENNReal.ofReal (A * C ^ (1 / 16 : ℝ) * (C ^ (1 / 16 : ℝ) * B)) *
          localPairingFourthMoment hP Creg m ν * eLpNorm E 2 P.toMeasure := by
  let μ := P.toMeasure
  let S := localPairingRandomScore hP Creg m ν z
  let N := fun ω => R ω * ENNReal.ofReal |Y ω|
  let Z := fun ω => ENNReal.ofReal |E ω|
  have hSm : AEMeasurable S μ :=
    ((measurable_localPairingRandomScore hP Creg hβ₀ hβ m ν z).mono
      (Shell.restrictionSigma_le_ambient (Set.Iic m) _) le_rfl).aemeasurable
  have hNm : AEMeasurable N μ :=
    hR.mul (ENNReal.measurable_ofReal.comp_aemeasurable hY.norm.aemeasurable)
  have hZm : AEMeasurable Z μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hE.aestronglyMeasurable.norm.aemeasurable
  have hS : (∫⁻ ω, S ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) = localPairingFourthMoment hP Creg m ν := by
    simpa only [ENNReal.rpow_ofNat] using localPairingRandomScore_fourthMoment_eq hP Creg m ν z
  have hZ : (∫⁻ ω, Z ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm E 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hE.aestronglyMeasurable]
    simp only [μ, Z, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofNat]
  have hN : (∫⁻ ω, N ω ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) ≤
      ENNReal.ofReal (C ^ (1 / 16 : ℝ) * B) := by
    have H := (eLpNorm_norm Y hY).trans_le hYn
    exact dirichlet_holder_moment_of_product hC hR hY.norm hRn
      (by simpa only [Real.norm_eq_abs] using H) (ae_of_all _ fun _ => le_rfl)
  have hR' : (∫⁻ ω, R ω ^ (16 : ℝ) ∂μ) ^ (1 / 16 : ℝ) ≤ ENNReal.ofReal (C ^ (1 / 16 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]
    exact ENNReal.rpow_le_rpow ((le_of_eq (lintegral_congr fun ω =>
      ENNReal.rpow_natCast (R ω) 16)).trans hRn) (by norm_num)
  have hSt := localPairingFourthMoment_lt_top hP Creg hβ₀ hβ m ν
  obtain ⟨hi, hI⟩ := dirichlet_pairing_error_moment hf hSm hR hNm hZm hpoint (by
    rw [hS, hZ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hSt
        (hR'.trans_lt ENNReal.ofReal_lt_top)) (hN.trans_lt ENNReal.ofReal_lt_top)) hE.eLpNorm_lt_top))
  rw [hS, hZ] at hI
  refine ⟨hi, hI.trans ((mul_le_mul' le_rfl
    (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hR') hN) (le_refl _))).trans_eq ?_)⟩
  rw [ENNReal.ofReal_mul (mul_nonneg hA (by positivity)), ENNReal.ofReal_mul hA]
  ac_rfl

end SpontaneousStochasticity.Omit
