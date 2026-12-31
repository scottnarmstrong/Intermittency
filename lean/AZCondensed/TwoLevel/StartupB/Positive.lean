module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.TwoLevel.StartupB.Base
import AZCondensed.TwoLevel.StartupB.Multiplier
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! # Positivity of the short-gap observation moment -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Topology

namespace AZCondensed.Startup

private theorem startup_blockLength_eventually_ge (A : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ δ → A ≤ (blockLength γ : ℝ) := by
  have he : ∀ᶠ γ : ℝ in 𝓝[>] 0, Real.logb 3 γ ≤ -(4 / 3) * A :=
    tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 3)) _
  obtain ⟨δ, hδ, h⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp he
  refine ⟨δ, hδ, fun γ hγ hγδ ↦ ?_⟩
  have hlog := h (x := γ) ⟨hγ, hγδ⟩
  exact (show A ≤ (3 / 4 : ℝ) * -Real.logb 3 γ by linarith only [hlog]).trans
    ((mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)).trans (Int.le_ceil _))

private theorem startup_order_mul_sqrt_le {γ p C₀ : ℝ}
    (hγ : 0 < γ) (hC₀ : 1 ≤ C₀) (hh : 0 < (blockLength γ : ℝ))
    (hrange : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹) :
    p * Real.sqrt γ ≤ 1 / Real.sqrt (blockLength γ : ℝ) := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 hh)).2
  have hs : (p * Real.sqrt γ * Real.sqrt (blockLength γ : ℝ)) ^ 2 ≤ 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt hh.le]
    exact hrange.trans (inv_le_one_of_one_le₀ hC₀)
  nlinarith only [hs]

private theorem startup_positive_from_comparisons (d : ℕ) (J : ℕ) (cstar : ℝ)
    (e_obs_base_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
          let S := observationMoment M n e' obs p (n + 2) 0
          S < ⊤ ∧ |S.toReal - 1| ≤ C * p * Real.sqrt γ ∧ C * p * Real.sqrt γ ≤ 1 / 2)
    (e_obs_multiplier :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
        ∀ lam : ℝ, 0 ≤ lam →
        ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g : ℕ, 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
        molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
          let S := observationMoment M n e' obs p (n + 2 + g) 0
          S < ⊤ ∧ |S.toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))| ≤
            C * p * Real.sqrt γ + C * p ^ 2 * γ ∧
          C * p * Real.sqrt γ + C * p ^ 2 * γ ≤ (2 * C) * p * Real.sqrt γ) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      let F := (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))
      S < ⊤ ∧ F - C * p * Real.sqrt γ ≤ S.toReal ∧
        1 - C / Real.sqrt (blockLength γ : ℝ) ≤ F - C * p * Real.sqrt γ ∧
        1 / 2 ≤ 1 - C / Real.sqrt (blockLength γ : ℝ) := by
  obtain ⟨B₀, B, β, hB₀, hB, hβ, _, hb⟩ := e_obs_base_comparison
  obtain ⟨D₀, hD₀, hd⟩ := e_obs_multiplier
  let C₀ := max B₀ D₀
  have hBpos : 0 < B₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB₀)
  have hDpos : 0 < D₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hD₀)
  have hCB : C₀⁻¹ ≤ B₀⁻¹ := inv_anti₀ hBpos (le_max_left _ _)
  have hCD : C₀⁻¹ ≤ D₀⁻¹ := inv_anti₀ hDpos (le_max_right _ _)
  refine ⟨C₀, hB₀.trans (le_max_left _ _), ?_⟩
  intro lam hlam
  obtain ⟨D, δ, hD, hδ, _, hd⟩ := hd lam hlam
  let C := max B (2 * D)
  have hC : 1 ≤ C := hB.trans (le_max_left _ _)
  obtain ⟨ε, hε, he⟩ := startup_blockLength_eventually_ge ((2 * C) ^ 2)
  let γ₀ := min C₀⁻¹ (min β (min δ ε))
  have hCpos : 0 < C₀ := hBpos.trans_le (le_max_left _ _)
  refine ⟨C, γ₀, hC, lt_min (inv_pos.mpr hCpos) (lt_min hβ (lt_min hδ hε)), min_le_left _ _, ?_⟩
  intro γ hγ hγ' p hp hrange M hM hR n e' hunit obs g hg hratio S F
  have hh := hγ'.trans (min_le_right _ _)
  have hβ' := hh.trans (min_le_left _ _)
  have hδε := hh.trans (min_le_right _ _)
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hcmp : S < ⊤ ∧ |S.toReal - F| ≤ C * p * Real.sqrt γ := by
    rcases Nat.eq_zero_or_pos g with rfl | hgpos
    · obtain ⟨hfin, hb, _⟩ := hb γ hγ hβ' p hp (hrange.trans hCB) M hM hR n e' hunit obs
      simp only [Nat.cast_zero, add_zero, mul_zero, Real.rpow_zero, S, F]
      exact ⟨hfin, hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0) (Real.sqrt_nonneg _))⟩
    · obtain ⟨hfin, hd, habs⟩ := hd γ hγ (hδε.trans (min_le_left _ _)) p hp (hrange.trans hCD)
        M hM hR n e' hunit obs g hgpos hg hratio
      exact ⟨hfin, (hd.trans habs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hp0) (Real.sqrt_nonneg _))⟩
  have hblock := he γ hγ (hδε.trans (min_le_right _ _))
  have hhpos : 0 < (blockLength γ : ℝ) :=
    (sq_pos_of_pos (by linarith only [hC])).trans_le hblock
  have hC₀one : 1 ≤ C₀ := by
    have := (le_max_left (256 : ℝ) _).trans (hB₀.trans (le_max_left B₀ D₀))
    linarith
  have herror := mul_le_mul_of_nonneg_left
    (startup_order_mul_sqrt_le hγ hC₀one hhpos hrange) (show 0 ≤ C by linarith only [hC])
  rw [mul_one_div] at herror
  have hF : 1 ≤ F := by
    apply Real.one_le_rpow (by norm_num)
    unfold growthExponent
    positivity
  have hroot := Real.sqrt_le_sqrt hblock
  rw [Real.sqrt_sq (show 0 ≤ 2 * C by linarith only [hC])] at hroot
  have hhalf : C / Real.sqrt (blockLength γ : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hhpos)).2
    linarith only [hroot]
  refine ⟨hcmp.1, ?_, ?_, by linarith only [hhalf]⟩
  · linarith only [(abs_le.mp hcmp.2).1]
  · linarith only [herror, hF]

/-- Lemma 7.4 (positive). The deterministic clocks and the base comparison give a uniform positive
lower bound across the short gaps. -/
theorem startup_positive_of_inputs (d : ℕ) (J : ℕ) (cstar : ℝ)
    (e_obs_moment_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      ∀ a ∈ cellIndex d n (n + (g : ℤ)),
        let m := n + 2 + (g : ℤ)
        let y := triadicLatticePoint n a
        let η := observationVector M n e' obs 0 m y
        let H := fun ω ↦ matVecMul (matTranspose
          (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        let F := fun ω ↦ Book.Ch02.vecNorm (η ω) ^ p - Book.Ch02.vecNorm (H ω) ^ p
        Integrable F M.P.toMeasure ∧ (∫ ω, |F ω| ∂M.P.toMeasure) ≤ C * p * Real.sqrt γ)
    (e_g_fresh_moments :
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g))
    (e_g_fm_child :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ U : Set (Vec d), NullMeasurableSet U volume → U ⊆ cube 0 m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ U, Book.Ch02.vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L) →
    (∀ x ∈ U, ∀ y ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ η : (ℤ → ShellField d) → Vec d, Measurable[sigmaLE M L] η →
    let X := condLExp (sigmaLE M L) M.P.toMeasure.completion
      (fun ω ↦ ENNReal.ofReal
        (Book.Ch02.vecNorm (matVecMul (matTranspose
          (1 + volumeAverageMat U (freshTensor M 0 m g ω))) (η ω)) ^ p))
    ∀ᵐ ω ∂M.P.toMeasure.completion,
      X ω < ⊤ ∧
      |(X ω).toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ)) * Book.Ch02.vecNorm (η ω) ^ p| ≤
        C * (1 + lam) * p ^ 2 * γ * Book.Ch02.vecNorm (η ω) ^ p) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      let F := (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))
      S < ⊤ ∧ F - C * p * Real.sqrt γ ≤ S.toReal ∧
        1 - C / Real.sqrt (blockLength γ : ℝ) ≤ F - C * p * Real.sqrt γ ∧
        1 / 2 ≤ 1 - C / Real.sqrt (blockLength γ : ℝ) :=
  startup_positive_from_comparisons d J cstar
    (startup_base_comparison_of_inputs d J cstar e_obs_moment_comparison)
    (startup_multiplier_of_inputs d J cstar e_obs_moment_comparison e_g_fresh_moments e_g_fm_child)

end AZCondensed.Startup
