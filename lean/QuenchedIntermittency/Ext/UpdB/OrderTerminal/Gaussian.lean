module

public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellCoord
public import QuenchedIntermittency.Frozen.Defs.terminalCoeff
import QuenchedIntermittency.Ext.UpdB.Rescale.ShellLaw
import QuenchedIntermittency.Ext.UpdB.Strain.AxialSpec
import QuenchedIntermittency.Ext.UpdB.Strain.Coefficients

/-! # The coefficients of a centred Gaussian shell

`sections/12-order.tex:587-589` (Step B of the proof of Corollary 3.20): `Υ(λ) = λ²/(2(d+2))`,
`Λ_c = (2d(d+2))^{1/2}`, `Λ_t = 2Λ_c` and `Υ′(Λ_c) = (2d/(d+2))^{1/2}`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.Separation

namespace QuenchedIntermittency

/-- The four values in Corollary 3.20(b): the second conjunct of the theorem. -/
theorem gaussian_shell_coefficients (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ρ : ProbabilityMeasure (ShellField d), ∀ hρ : IsModelZeroShellLaw cstar ρ,
      IsCentredGaussianProcess qicm_shellCoord ρ.toMeasure →
      let Λc : ℝ := Real.sqrt (2 * d * (d + 2))
      ∃ hc : criticalCoeff cstar ρ hρ = (Λc : EReal),
        (∀ t : ℝ, strainProfile cstar ρ hρ t = t ^ 2 / (2 * (d + 2))) ∧
        terminalCoeff cstar ρ hρ ⟨Λc, hc⟩ = ((2 * Λc : ℝ) : EReal) ∧
        deriv (strainProfile cstar ρ hρ) Λc = Real.sqrt (2 * d / (d + 2)) := by
  have : NeZero d := ⟨by omega⟩
  intro ρ hρ hG Λc
  have hd₂ : (0 : ℝ) < d + 2 := by positivity
  have hΥ : ∀ t : ℝ, strainProfile cstar ρ hρ t = t ^ 2 / (2 * (d + 2)) := by
    obtain ⟨M, hM, hrot, rfl⟩ := isShellLaw_of_isModelZeroShellLaw hρ (1 / 4) (by norm_num) le_rfl
    obtain ⟨_, -, H⟩ := axialStrain_properties d hd cstar hcstar
    exact (H (1 / 4) (by norm_num) le_rfl M hM hrot).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hG
  have hder (t : ℝ) : deriv (strainProfile cstar ρ hρ) t = t / (d + 2) := by
    rw [funext hΥ]
    simp only [deriv_div_const, deriv_pow_field]
    field_simp
    simp
  obtain ⟨Λ, Λt, hc, ht, -, -, -, hΛ, hΛt, hD, -, hT⟩ :=
    criticalCoeff_roots_of_tendsto cstar ρ hρ (tendsto_strainProfile_critical_difference cstar ρ hρ)
  simp only [hder, hΥ] at hD hT
  have hsq : Λ ^ 2 = 2 * d * (d + 2) := by
    field_simp at hD
    linarith only [hD]
  obtain rfl : Λ = Λc := by rw [← Real.sqrt_sq hΛ.le, hsq]
  have hΛt' : Λt = 2 * Λc := by
    field_simp at hT
    refine mul_left_cancel₀ (hΛ.trans hΛt).ne' ?_
    linarith only [hT]
  refine ⟨hc, hΥ, hΛt' ▸ ht, ?_⟩
  rw [hder, ← Real.sqrt_sq (div_pos hΛ hd₂).le, div_pow, hsq]
  congr 1
  field_simp

end QuenchedIntermittency
