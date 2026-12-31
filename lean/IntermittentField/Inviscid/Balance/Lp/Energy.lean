module

public import IntermittentField.Inviscid.Balance.Flux.Defs
import IntermittentField.Inviscid.PreA.Affine
import IntermittentField.Inviscid.PreA.EnergyMoments

/-!
# The local energy is bounded in every `L^q(ℙ)` (Lemma 7.3, last paragraph)

`sections/07-inviscid.tex:226-227`. "The left side of (e.inv.viscous) is at most `‖χ‖_∞ σ̄_0(ν) R_ν² |ξ|²`,
which is bounded in every `L^q(ℙ)`": pathwise `ivbal_energy_le` (Lemma 7.1(i)), and `ivbal_energy_moment` (the
moments of `R_ν`, `ivpre_R_moments`, with `σ̄_0(ν)` bounded). This is the uniform integrability input for the
`L^p(ℙ)` convergence of the first limit of (e.inv.balance).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **Pathwise bound of the local energy**: `|∫_D χ ν |∇u^ν|²| ≤ B σ̄_0(ν) R_ν² |ξ|²` if `|χ| ≤ B`. -/
theorem ivbal_energy_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    {χ : Vec d → ℝ} {B : ℝ} (hB : ∀ x, |χ x| ≤ B) :
    |∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)| ≤
      B * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq ξ) := by
  obtain ⟨hI, hE⟩ := ivpre_energy M ν ω ξ
  have hq x : 0 ≤ vecNormSq (ivbalGrad ν ω ξ x) := by
    unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hI' : IntegrableOn (fun x ↦ B * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) (cube (0 : Vec d) 0) volume :=
    hI.const_mul (B * ν.1)
  have h1 : ‖∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)‖ ≤
      ∫ x in cube (0 : Vec d) 0, B * ν.1 * vecNormSq (ivbalGrad ν ω ξ x) := by
    refine norm_integral_le_of_norm_le hI' (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ν.2,
      abs_of_nonneg (hq x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB x) ν.2.le) (hq x)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [integral_const_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hE' : ν.1 * ∫ x in cube (0 : Vec d) 0, vecNormSq (ivbalGrad ν ω ξ x) ≤
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq ξ := hE
  have := mul_le_mul_of_nonneg_left hE' hB0
  linarith only [this]

/-- **The local energy is bounded in every `L^q(ℙ)`** (07:226-227), uniformly in `ν` with `σ̄_0(ν) ≤ S`:
`E |∫_D χ ν |∇u^ν|²|^q ≤ (B S |ξ|²)^q K_q` if `|χ| ≤ B`. -/
theorem ivbal_energy_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ q : ℝ, 0 ≤ q → ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ (ν : {v : ℝ // 0 < v}) (S B : ℝ),
        0 ≤ B → sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 ≤ S → ∀ (ξ : Vec d) (χ : Vec d → ℝ),
        (∀ x, |χ x| ≤ B) →
        ∫⁻ ω, ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)| ^ q
          ∂M.P.toMeasure ≤ ENNReal.ofReal (B * S * vecNormSq ξ) ^ q * K := by
  obtain ⟨γA, hγA, hR⟩ := ivpre_R_moments d cstar hc
  refine ⟨γA, hγA, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨K, hK, hKb⟩ := hR γ hγ hle (2 * q)
  refine ⟨K, hK, fun M hM hrot ν S B hB hS ξ χ hχ ↦ ?_⟩
  have hξ : 0 ≤ vecNormSq ξ := by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hσ : 0 ≤ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ _).2.le
  have hc0 : 0 ≤ B * S * vecNormSq ξ := mul_nonneg (mul_nonneg hB (hσ.trans hS)) hξ
  calc ∫⁻ ω, ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)| ^ q
        ∂M.P.toMeasure ≤ ∫⁻ ω, ENNReal.ofReal (B * S * vecNormSq ξ) ^ q * ENNReal.ofReal (ivpre_R M ν ω) ^ (2 * q)
          ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        have hR1 := ivpre_one_le_R M ν ω
        have h1 := ivbal_energy_le M ν ω ξ hχ
        have h2 : B * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq ξ) ≤
            B * S * vecNormSq ξ * ivpre_R M ν ω ^ 2 := by
          have : sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq ξ ≤
              S * vecNormSq ξ * ivpre_R M ν ω ^ 2 := by
            nlinarith [mul_nonneg hξ (sq_nonneg (ivpre_R M ν ω)), mul_le_mul_of_nonneg_right hS (mul_nonneg hξ (sq_nonneg (ivpre_R M ν ω)))]
          nlinarith [mul_le_mul_of_nonneg_left this hB]
        have h3 : ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)| ≤
            ENNReal.ofReal (B * S * vecNormSq ξ) * ENNReal.ofReal (ivpre_R M ν ω) ^ 2 := by
          rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul hc0]
          exact ENNReal.ofReal_le_ofReal (h1.trans (h2.trans_eq (by ring)))
        refine (ENNReal.rpow_le_rpow h3 hq).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num [mul_comm]
    _ ≤ ENNReal.ofReal (B * S * vecNormSq ξ) ^ q * K := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)]
        exact mul_le_mul_right (hKb M hM hrot ν) _

end IntermittentField
