module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.PathMoments.LowerCell.Theta

import LagrangianIntermittency.Frozen.lagStructureFn_two_comparable
import LagrangianIntermittency.PathMoments.LowerCell.Removed
import LagrangianIntermittency.PathMoments.LowerGradient.Main
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import LagrangianIntermittency.PathMoments.Parameters.Threshold

/-! # The lower bound for `Θ_p` at a general slope law (`sections/09-path.tex:29-164`)

For a probability law `π` on unit slopes, the weighted lower bound
`c^p e^{A_p H − (C/h) A_p E} ≤ 3^{-np} Θ_p(π)`. The constants are chosen before `π`: the slope
law `σ` (Theorem 3.1(b)) and `δ_ξ` (Corollary 3.3(b)) are the two instances. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

/-- The lower bound for `Θ_p(π)` for every probability law `π` on unit slopes, with the order of
constants `cord, Crow, c`, then `csharp ≤ cord`, `C ≥ 1 + Crow`, then `R` and a bound `γ₀` on the scale. -/
theorem ljmom_lower_of_slopeLaw (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cord Crow c : ℝ, 0 < cord ∧ cord ≤ 1 ∧ 1 ≤ Crow ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ csharp C : ℝ, 0 < csharp → csharp ≤ cord → 1 + Crow ≤ C →
    ∀ R γ₀ : ℝ, 0 < γ₀ → ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ γR ≤ γ₀ ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], (∀ᵐ ξ ∂π, Book.Ch02.vecNorm ξ = 1) →
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * height M.nu γ cstar m n -
          C / blockLength κ γ * growthExponent d p *
            heightError R (height M.nu γ cstar m n))) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * ljlowA_theta M hd hγ p m n π := by
  obtain ⟨ca, C₂, γ₂, hca, -, -, hγ₂, -, htwo⟩ :=
    LagrangianIntermittency.lagStructureFn_two_comparable d hd cstar hcstar
  obtain ⟨γj, Cht, hγj, hjen⟩ := ljlowA_jensen d hd cstar hcstar
  obtain ⟨K, Ct, γr, cloc, hK, hCt, hγr, -, hcloc, hrem⟩ := ljlowA_removed d hd cstar hcstar
  obtain ⟨cord, γl, Crow, Hstar, hcord, hcord2, hγl, -, hCrow, -, hlow⟩ :=
    ljlowB_lower d hd cstar hcstar κ hκ
  obtain ⟨c, hc, hc1, hlow⟩ := hlow ca K hca hK
  refine ⟨cord, Crow, c, hcord, hcord2.trans (by norm_num), hCrow, hc, hc1,
    fun csharp C hcs hcsc hC R γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨γp, hγp, hγp32, hpar⟩ := ljmpar_exists_threshold (κ := κ) (csharp := csharp)
    (γthr := min γ₀ (min γ₂ (min γj (min γr γl)))) (Creg := 1) (cloc := cloc) hκ.1 hcs
    (lt_min hγ₀ (lt_min hγ₂ (lt_min hγj (lt_min hγr hγl)))) one_pos hcloc
    Cht Hstar Hstar Crow Ct 1 1 R
  refine ⟨γp, hγp, hγp32, (le_min_iff.1 (hpar γp hγp le_rfl).1).1,
    fun γ hγ hγle M hM hRot n m hnm hR p hp hple π _ hπu ↦ ?_⟩
  obtain ⟨hthr, hCht, h4, hHs, -, hrow, -, -, -, hloc, hCtb, -, -⟩ := hpar γ hγ.1 hγle
  simp only [le_min_iff] at hthr
  obtain ⟨-, hγ₂', hγj', hγr', hγl'⟩ := hthr
  set h : ℝ := (blockLength κ γ : ℝ) with hh
  have hh0 : 0 < h := by linarith
  have hroot : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.1.le hh0.le) _
  have hpcord : p ≤ cord * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hple.trans (mul_le_mul_of_nonneg_right hcsc hroot)
  obtain ⟨hR0, hH, -, -, hHB, -⟩ := ljmpar_height_consequences (cstar := cstar) (γ := γ)
    (ν := M.nu) (h := h) (Crow := Crow) (R := R) hcstar ⟨hγ.1, by linarith [hγ.2]⟩ M.nu_pos.le
    hnm hR hh0 (by linarith) hrow
  have hA : 0 ≤ growthExponent d p := by
    unfold growthExponent
    have := hp.trans' (zero_le_two : (0 : ℝ) ≤ 2)
    positivity
  have hB : 0 ≤ heightError R (height M.nu γ cstar m n) := le_trans hH hHB
  have hjen' := hjen γ hγ hγj' hCht M hM hRot n m hnm p hp π ca hca (hπu.mono fun ξ hξ ↦ by
    have h2 := htwo γ hγ hγ₂' M hM hRot n m hnm ξ hξ
    exact h2.1.trans h2.2.1.le)
  have hCt0 : 0 ≤ Ct := zero_le_one.trans hCt
  have hT : 0 ≤ h * (Ct * γ * |Real.log γ| ^ 6) :=
    mul_nonneg hh0.le (mul_nonneg (mul_nonneg hCt0 hγ.1.le) (by positivity))
  have hploc : p * (2 * h * γ) ≤ cloc := by
    linarith [mul_le_mul_of_nonneg_right hple ((by have := hγ.1; positivity : 0 ≤ 2 * h * γ))]
  have hpCt : p * (h * (Ct * γ * |Real.log γ| ^ 6)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hple hT
    have := mul_nonneg (mul_nonneg hcs.le hroot) hT
    linarith
  have hrem' := hrem γ hγ hγr' M hM hRot n m hnm p h hp (by linarith)
    (le_trans (le_of_eq (by ring)) hploc) (le_trans (le_of_eq (by ring)) hpCt) π
  have hΘ := hlow R hR0 γ hγ.1 hγl' hHs M hM hRot n m hnm hR p hp hpcord π hπu
    (ljlowA_theta M hd hγ p m n π) hrem' hjen'
  refine le_trans ?_ (mul_le_mul_right hΘ _)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (3 : ℝ) ^ (-(n : ℝ) * p) * (3 : ℝ) ^ ((n : ℝ) * p) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_mul, neg_add_cancel, Real.rpow_zero]
  set A := growthExponent d p
  set E := heightError R (height M.nu γ cstar m n)
  have hE : (1 + Crow) / h * A * E ≤ C / h * A * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hC hh0.le) hA) hB
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_left hE _))
    (Real.rpow_nonneg hc.le p)).trans (le_of_eq ?_)
  linear_combination (-(c ^ p * Real.exp (A * height M.nu γ cstar m n - (1 + Crow) / h * A * E))) * h3

end LagrangianIntermittency.PathMoments
