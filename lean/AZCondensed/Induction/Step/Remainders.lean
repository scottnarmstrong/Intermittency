module

public import AZCondensed.Induction.Step.History
public import AZCondensed.Frozen.Defs.taylorRemainder
import AZCondensed.Induction.Step.Admissibility
import Mathlib.Tactic.Linarith

/-! # The two signed remainders of the expansion -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Induction

noncomputable section

variable (d : ℕ) (cstar : ℝ)

variable (startup : ∀ J : ℕ, 64 ≤ J → ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (g : ℝ)| ≤
          C * p * Real.sqrt γ)

variable (mean_scalar : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, ∀ j : ℤ,
      |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ)

variable (base_lower :
    ∀ J : ℕ, 64 ≤ J → ∃ C₀ γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
        (1 / 2 : ℝ≥0∞) ≤ observationMoment M n e' obs p (n + 2) 0 ∧
          observationMoment M n e' obs p (n + 2) 0 < ⊤)

variable (e_mean_row : ∀ (d : ℕ), 2 ≤ d →
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ,
    (∀ (j : ℤ) (ξ : Vec d),
      Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
        M.P.toMeasure ∧
      (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
        (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    |firstVariation M n e' obs p m L L' -
        p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal ∧
    |b m - b L| ≤ C * Real.sqrt (γ / h))

variable (e_slopes_rows : ∀ (d : ℕ), 2 ≤ d →
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    S m < ⊤ ∧
    Integrable (topMeanIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    |taylorRemainder M n e' obs p m L L'| ≤ C * p ^ 2 * γ * (S L').toReal)

include startup mean_scalar base_lower e_mean_row e_slopes_rows in
/-- Equation (9.7). The sum of the signed variation error and the Taylor remainder is bounded on the
preceding rung. -/
theorem growth_remainders_of_inputs (hd : 2 ≤ d)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, (∀ (j : ℤ) (ξ : Vec d),
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) = (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
      let g := ladderScale g₀ (blockLength γ)
      let x := fun i ↦ observationMoment M n e' obs p (g i) 0
      let D := Real.log 3 * growthExponent d p * γ * blockLength γ
      (∀ i < k, 0 < x i ∧ x i < ⊤) →
      (∀ j, 3 * J ≤ j → j < k →
        |Real.log ((x j).toReal / (x (j - 1)).toReal) - D -
          p * (b (g j) - b (g (j - 1)))| ≤ K * p ^ 2 * γ) →
      let m := g k
      let L := m - blockLength γ
      let L' := m - ((J : ℤ) + 1) * blockLength γ
      |firstVariation M n e' obs p m L L' -
          p * (b m - b L) * (x (k - 1 - J)).toReal| +
        |taylorRemainder M n e' obs p m L L'| ≤ C * p ^ 2 * γ * (x (k - 1)).toReal := by
  obtain ⟨J₀, hJ₀, hrow⟩ := e_mean_row d hd
  obtain ⟨J₁, _, htilt⟩ := e_slopes_rows d hd
  refine ⟨max J₀ J₁, hJ₀.trans (le_max_left _ _), ?_⟩
  intro J hJ
  have h64 : 64 ≤ J := hJ₀.trans ((le_max_left _ _).trans hJ)
  obtain ⟨Br, hBr, Cr, δr, hCr, hδr, _, hrow⟩ :=
    hrow J ((le_max_left _ _).trans hJ) cstar hcstar
  obtain ⟨Bt, hBt, Ct, δt, hCt, hδt, _, htilt⟩ :=
    htilt J ((le_max_right _ _).trans hJ) cstar hcstar
  obtain ⟨Bh, hBh, hhist⟩ :=
    maximalHistory_of_growth_cmp_of_inputs d J cstar (startup J h64) mean_scalar
      (base_lower J h64) hd h64 hcstar
  let B := max Bh (max Br Bt)
  have hhB : Bh ≤ B := le_max_left _ _
  have hrB : Br ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have htB : Bt ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBhpos : 0 < Bh := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hBh)
  have hBrpos : 0 < Br := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hBr)
  have hBtpos : 0 < Bt := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hBt)
  have hBpos := hBhpos.trans_le hhB
  refine ⟨B, hBh.trans hhB, fun lam hlam ↦ ?_⟩
  let C := 2 * (Cr + Ct)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨_, δh, _, hδh, _, hhist⟩ := hhist lam hlam K hK
  refine ⟨min (min δr δt) (min δh B⁻¹),
    lt_min (lt_min hδr hδt) (lt_min hδh (inv_pos.mpr hBpos)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγmax M hM hR
  obtain ⟨b, hb, hhist⟩ := hhist γ hγ
    (hγmax.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hR
  obtain ⟨br, hbr, hrow⟩ := hrow γ hγ
    (hγmax.trans ((min_le_left _ _).trans (min_le_left _ _))) M hM hR
  have htilt := htilt γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨b, fun j ξ ↦ (hb j).2 ξ, ?_⟩
  intro p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk g x D hx hc m L L'
  let S := fun j ↦ observationMoment M n e' obs p j 0
  have hhist := hhist p hp (hr.trans (inv_anti₀ hBhpos hhB)) n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc
  have hrow := hrow p hp (hr.trans (inv_anti₀ hBrpos hrB)) n e' he' obs g₀ hg₀ hg₁ k hk hhist
  have htilt := htilt p hp (hr.trans (inv_anti₀ hBtpos htB)) M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hhist
  have he0 : e' ≠ 0 := by
    intro he
    simp only [he, Book.Ch02.vecNorm, WithLp.toLp_zero, norm_zero, zero_ne_one] at he'
  have hb_eq (j : ℤ) : br j = b j := by
    have heq := (hbr j e').2.symm.trans ((hb j).2 e').2
    have h := (smul_left_injective ℝ he0) heq
    linarith only [h]
  obtain ⟨_, hL'⟩ := induction_previous_scales g₀ (blockLength γ) J k (by omega)
  have hLx : S L' = x (k - 1 - J) := congrArg S hL'
  have hprev : x (k - 1 - J) ≤ 2 * x (k - 1) :=
    (le_max_right _ _).trans (hhist.2 (k - 1 - J) (k - 1) (by omega) le_rfl).1
  have hreal := (ENNReal.toReal_mono (hhist.2 (k - 1) (k - 1) le_rfl le_rfl).2.ne hprev)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  have hfirst := hrow.2.1
  have hlast := htilt.2.2.2
  change |firstVariation M n e' obs p m L L' - p * (br m - br L) * (S L').toReal| ≤ Cr * p ^ 2 * γ * (S L').toReal at hfirst
  change |taylorRemainder M n e' obs p m L L'| ≤ _ at hlast
  rw [hb_eq m, hb_eq L, hLx] at hfirst
  change _ ≤ Ct * p ^ 2 * γ * (S L').toReal at hlast
  rw [hLx] at hlast
  calc
    _ ≤ Cr * p ^ 2 * γ * (x (k - 1 - J)).toReal +
        Ct * p ^ 2 * γ * (x (k - 1 - J)).toReal := by
          exact add_le_add hfirst hlast
    _ = (Cr + Ct) * p ^ 2 * γ * (x (k - 1 - J)).toReal := by ring
    _ ≤ (Cr + Ct) * p ^ 2 * γ * (2 * (x (k - 1)).toReal) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by dsimp only [C]; ring

end

end AZCondensed.Induction
