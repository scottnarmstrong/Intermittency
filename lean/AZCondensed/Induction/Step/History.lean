module

public import AZCondensed.Induction.Step.Past
import Mathlib.Tactic.Linarith

/-! # The history condition at a new rung -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Induction

/-- The order restriction makes p√γ uniformly small as the block length grows. -/
theorem induction_sqrt_order_small {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ δ → ∀ p : ℝ, 2 ≤ p →
      p ^ 2 * γ * blockLength γ ≤ 1 → p * Real.sqrt γ ≤ ε := by
  obtain ⟨δ, hδ, hlarge⟩ := induction_blockLength_large (ε ^ 2)⁻¹
  refine ⟨δ, hδ, fun γ hγ hγδ p hp hr ↦ ?_⟩
  have hh := hlarge γ hγ hγδ
  have he : 0 < ε ^ 2 := pow_pos hε _
  have hhpos : 0 < (blockLength γ : ℝ) := (inv_pos.mpr he).trans_le hh
  have heh : 1 ≤ ε ^ 2 * blockLength γ := by
    simpa only [mul_inv_cancel₀ he.ne'] using mul_le_mul_of_nonneg_left hh he.le
  have hsq : (p * Real.sqrt γ) ^ 2 = p ^ 2 * γ := by
    rw [mul_pow, Real.sq_sqrt hγ.le]
  have habs : (p * Real.sqrt γ) ^ 2 ≤ ε ^ 2 := by
    rw [hsq]
    exact le_of_mul_le_mul_right (hr.trans heh) hhpos
  exact le_of_sq_le_sq habs hε.le

noncomputable section

variable (d : ℕ) (J : ℕ) (cstar : ℝ)

variable (startup : ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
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
    ∃ C₀ γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
        (1 / 2 : ℝ≥0∞) ≤ observationMoment M n e' obs p (n + 2) 0 ∧
          observationMoment M n e' obs p (n + 2) 0 < ⊤)

include startup mean_scalar base_lower in
/-- Lemma 9.1 (history). The reference moment and all earlier rungs satisfy the history condition
through k−1. -/
theorem maximalHistory_of_growth_cmp_of_inputs (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ K : ℝ, 0 ≤ K →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, (∀ j : ℤ, |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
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
      maximalHistory (fun m ↦ observationMoment M n e' obs p m 0) n g₀ (blockLength γ) (k - 1) := by
  obtain ⟨B₀, hB₀, hpast⟩ := growth_past_of_inputs d J cstar startup mean_scalar hd hJ hcstar
  obtain ⟨B₁, hB₁, href⟩ := startup_reference_of_inputs d J cstar startup hJ
  obtain ⟨B₂, δ₂, hB₂, hδ₂, _, hbase⟩ := base_lower
  let B := max B₀ (max B₁ B₂)
  have h0 : B₀ ≤ B := le_max_left _ _
  have h1 : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hb₀ : 0 < B₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hB₀)
  have hb₁ : 0 < B₁ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hB₁)
  have hb₂ : 0 < B₂ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hB₂)
  have hb : 0 < B := hb₀.trans_le h0
  have hBinv : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    linarith only [(le_max_left (256 : ℝ) _).trans (hB₀.trans h0)])
  refine ⟨B, hB₀.trans h0, fun lam hlam K hK ↦ ?_⟩
  obtain ⟨Cp, hCp, hpast⟩ := hpast lam hlam
  obtain ⟨δ₀, hδ₀, _, hpast⟩ := hpast K hK
  obtain ⟨Cr, δ₁, hCr, hδ₁, _, href⟩ := href lam hlam
  have hCpos : 0 < Cp + Cr := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨ε, hε, hsmall⟩ := induction_sqrt_order_small (div_pos hlog2 hCpos)
  refine ⟨Cp, min (min δ₀ δ₁) (min δ₂ (min ε B⁻¹)), hCp,
    lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ (lt_min hε (inv_pos.mpr hb))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro γ hγ hγmax M hM hR
  have hγ₀ := hγmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ₁ := hγmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₂ := hγmax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγε := hγmax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨b, hbchar, hpast⟩ := hpast γ hγ hγ₀ M hM hR
  refine ⟨b, hbchar, ?_⟩
  intro p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk g x D hx hc
  let S := fun m ↦ observationMoment M n e' obs p m 0
  have hpast := hpast p hp (hr.trans (inv_anti₀ hb₀ h0)) n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc
  have href := href γ hγ hγ₁ p hp (hr.trans (inv_anti₀ hb₁ h1))
    M hM hR n hρ e' he' obs g₀ hg₀ hg₁
  have hbase := hbase γ hγ hγ₂ p hp (hr.trans (inv_anti₀ hb₂ h2)) M hM hR n e' he' obs
  have ht := (le_div_iff₀ hCpos).mp (hsmall γ hγ hγε p hp (hr.trans hBinv))
  have hD : 0 ≤ D := by
    dsimp only [D]
    have hlog3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have hblock : 0 ≤ (blockLength γ : ℝ) := Int.cast_nonneg (Int.ceil_nonneg (by positivity))
    have hp' : 0 ≤ p := by linarith
    unfold growthExponent
    positivity
  refine ⟨hbase.1, ?_⟩
  intro i ℓ hi hℓ
  have hℓk : ℓ < k := by omega
  have hik : i < k := by omega
  have h0k : 0 < k := by omega
  have hlog (i : ℕ) (hiℓ : i ≤ ℓ) :
      Real.log (x i).toReal - Real.log (x ℓ).toReal ≤ Cp * p * Real.sqrt γ := by
    have h := (hpast i ℓ hiℓ hℓk).1
    change _ ≤ Real.log ((x ℓ).toReal / (x i).toReal) at h
    rw [Real.log_div (ENNReal.toReal_pos_iff.mpr (hx ℓ hℓk)).ne'
      (ENNReal.toReal_pos_iff.mpr (hx i (hiℓ.trans_lt hℓk))).ne'] at h
    have hiℓ' : (i : ℝ) ≤ ℓ := by exact_mod_cast hiℓ
    have hnon := mul_nonneg (sub_nonneg.mpr hiℓ') hD
    linarith only [h, hnon]
  have hrefpos : 0 < (S (n + 2)).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨(by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans_le hbase.1, hbase.2⟩
  have hxzero : x 0 = S g₀ := by
    simp only [x, g, S, ladderScale, Nat.cast_zero, zero_mul, add_zero]
  change Real.log ((S (n + 2)).toReal / (S g₀).toReal) ≤ Cr * p * Real.sqrt γ at href
  rw [← hxzero] at href
  rw [Real.log_div hrefpos.ne' (ENNReal.toReal_pos_iff.mpr (hx 0 h0k)).ne'] at href
  have hℓpos := ENNReal.toReal_pos_iff.mpr (hx ℓ hℓk)
  have hc' : Real.log (2 * (x ℓ).toReal) = Real.log 2 + Real.log (x ℓ).toReal :=
    Real.log_mul (by norm_num) hℓpos.ne'
  have ht' : 0 ≤ Cr * p * Real.sqrt γ := by positivity
  have hoff (a : ℝ≥0∞) (ha : 0 < a) (haf : a < ⊤)
      (hla : Real.log a.toReal - Real.log (x ℓ).toReal ≤ Real.log 2) : a ≤ 2 * x ℓ := by
    have hr : a.toReal ≤ 2 * (x ℓ).toReal :=
      (Real.log_le_log_iff (ENNReal.toReal_pos_iff.mpr ⟨ha, haf⟩) (by positivity)).mp
        (by linarith only [hla, hc'])
    rw [← ENNReal.ofReal_toReal haf.ne, ← ENNReal.ofReal_toReal (hx ℓ hℓk).2.ne]
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal hr
  change max (S (n + 2)) (x i) ≤ 2 * x ℓ ∧ 2 * x ℓ < ⊤
  refine ⟨max_le ?_ ?_, ENNReal.mul_lt_top (by norm_num) (hx ℓ hℓk).2⟩
  · exact hoff _ (ENNReal.toReal_pos_iff.mp hrefpos).1 hbase.2 (by linarith only [href, hlog 0 (Nat.zero_le ℓ), ht])
  · exact hoff _ (hx i hik).1 (hx i hik).2 (by linarith only [hlog i hi, ht, ht'])

end

end AZCondensed.Induction
