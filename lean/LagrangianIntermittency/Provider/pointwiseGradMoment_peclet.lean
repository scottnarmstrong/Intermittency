module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.pecletNumber
public import LagrangianIntermittency.Frozen.Defs.pointwiseGradMoment
import LagrangianIntermittency.Peclet.Lower.Sphere
import LagrangianIntermittency.Peclet.Upper.Glue
import LagrangianIntermittency.Peclet.Upper.StepA
import LagrangianIntermittency.Peclet.Upper.StepB
import LagrangianIntermittency.Similarity.Moments.Small

/-! Proof of `LagrangianIntermittency.pointwiseGradMoment_peclet` (Theorem 3.13, `01-statements.tex:280–288`):
the lower bound is `lipec_lower`; the upper bound combines `lipeu_glue` (unit directions to `G_p`) with
`lipeu_caseA` (`m ≥ n + k_b + 6`) and `lipeu_caseB` (`m < n + k_b + 6`, where `Pe_m` is bounded below by one
and the moment is bounded by a constant). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem pointwiseGradMoment_peclet (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cG C C₀ γ₁ : ℝ, 0 < cG ∧ cG ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ p : ℝ, 2 ≤ p → p ≤ cG * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ cγp Cγp : ℝ, 0 < cγp ∧ cγp ≤ Cγp ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, C₀ ≤ pecletNumber M m →
      ENNReal.ofReal (cγp * pecletNumber M m ^ (growthExponent d p * (1 - C / blockLength κ γ))) ≤
          pointwiseGradMoment M p m ∧
        pointwiseGradMoment M p m ≤
          ENNReal.ofReal (Cγp * pecletNumber M m ^ (growthExponent d p * (1 + C / blockLength κ γ))) := by
  obtain ⟨c, C₁, γ₁, hc0, hc1, hC₁, hγ₁, -, hlow⟩ := Peclet.lipec_lower d hd cstar hcstar κ hκ
  obtain ⟨kb, hkb, cx, Cx, Hx, γA, ε, hcx, hcx1, hCx, hHx, hγA, hε, hcaseA⟩ :=
    lipeu_caseA d hd cstar hcstar κ hκ
  obtain ⟨γB, hγB, hcaseB⟩ := lipeu_caseB d hd cstar hcstar
  obtain ⟨γS, hγS, -, hS⟩ := limomA_small_block hκ.1 (max 3 (2 * Hx)) hε
  refine ⟨min c (cx / 2), max C₁ (2 + 4 * Cx), 4, min (min γ₁ γA) (min γB γS),
    lt_min hc0 (by positivity), (min_le_left _ _).trans hc1, hC₁.trans (le_max_left _ _),
    by norm_num, lt_min (lt_min hγ₁ hγA) (lt_min hγB hγS), fun γ hγ hγle p hp hpc ↦ ?_⟩
  have hγ₁' : γ ≤ γ₁ := (hγle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hγA' : γ ≤ γA := (hγle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hγB' : γ ≤ γB := (hγle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγS' : γ ≤ γS := (hγle.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hb3, hb2, hbε⟩ : 3 ≤ (blockLength κ γ : ℝ) ∧ 2 * Hx ≤ (blockLength κ γ : ℝ) ∧
      γ * blockLength κ γ ≤ ε := by
    obtain ⟨h1, h2⟩ := hS γ hγ hγS'
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩
  have hY : 0 ≤ (γ * blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hpc1 : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hY)
  have hpc2 : p ≤ cx / 2 * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hY)
  obtain ⟨cγp, hcγp, hlowM⟩ := hlow γ hγ hγ₁' p hp hpc1
  obtain ⟨KA, hKA, hAM⟩ := hcaseA γ hγ hγA' hb3 hb2 hbε p hp hpc2
  obtain ⟨KB, hKB, hBM⟩ := hcaseB γ hγ hγB' _ hb3 kb p hp
  set h : ℝ := (blockLength κ γ : ℝ) with hh
  have hh0 : 0 < h := by linarith
  have hD : 0 ≤ (d : ℝ) ^ (p - 1) * d := by positivity
  have hAe : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  refine ⟨cγp, max cγp ((d : ℝ) ^ (p - 1) * d * (KA + KB)), hcγp, le_max_left _ _, ?_⟩
  intro M hM hrot m hPe
  have hPe4 : 4 ≤ pecletNumber M m := by linarith
  have hPe1 : 1 ≤ pecletNumber M m := by linarith
  have hexpC : growthExponent d p * (1 + (2 + 4 * Cx) / h) ≤ growthExponent d p * (1 + max C₁ (2 + 4 * Cx) / h) :=
    mul_le_mul_of_nonneg_left (by gcongr; exact le_max_right _ _) hAe
  have hexpL : growthExponent d p * (1 - max C₁ (2 + 4 * Cx) / h) ≤ growthExponent d p * (1 - C₁ / h) :=
    mul_le_mul_of_nonneg_left (by gcongr; exact le_max_left _ _) hAe
  have hexp0 : 0 ≤ growthExponent d p * (1 + max C₁ (2 + 4 * Cx) / h) := by
    have : 0 ≤ max C₁ (2 + 4 * Cx) := by
      have := hC₁.trans (le_max_left C₁ (2 + 4 * Cx)); linarith
    positivity
  refine ⟨?_, ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlowM M hM hrot m hPe4)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hPe1 hexpL) hcγp.le
  · have hfin : ∀ K P Q : ℝ, 0 ≤ K → K ≤ KA + KB → 0 ≤ P → P ≤ Q →
        ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ((d : ℝ≥0∞) * ENNReal.ofReal (K * P)) ≤
          ENNReal.ofReal (max cγp ((d : ℝ) ^ (p - 1) * d * (KA + KB)) * Q) := by
      intro K P Q hK hKK hP hPQ
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hQ : 0 ≤ Q := hP.trans hPQ
      have h1 : K * P ≤ (KA + KB) * Q := mul_le_mul hKK hPQ hP (by linarith)
      calc (d : ℝ) ^ (p - 1) * (d * (K * P)) = ((d : ℝ) ^ (p - 1) * d) * (K * P) := by ring
        _ ≤ ((d : ℝ) ^ (p - 1) * d) * ((KA + KB) * Q) := mul_le_mul_of_nonneg_left h1 hD
        _ = ((d : ℝ) ^ (p - 1) * d * (KA + KB)) * Q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ
    have hQ1 : (1 : ℝ) ≤ pecletNumber M m ^ (growthExponent d p * (1 + max C₁ (2 + 4 * Cx) / h)) :=
      Real.one_le_rpow hPe1 hexp0
    by_cases hm : Peclet.lipec_cellScale M.nu γ cstar h + kb + 6 ≤ m
    · refine (lipeu_glue M (by omega) (by linarith) m (fun e he ↦ hAM M hM hrot m hPe4 hm e he)).trans ?_
      exact hfin KA _ _ hKA.le (by linarith) (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_le_rpow_of_exponent_le hPe1 hexpC)
    · refine (lipeu_glue M (by omega) (by linarith) m
        (fun e he ↦ hBM M hM hrot m hPe4 (not_le.mp hm) e he)).trans ?_
      have := hfin KB 1 _ hKB.le (by linarith) zero_le_one hQ1
      rwa [mul_one] at this
end

end LagrangianIntermittency.Provider
