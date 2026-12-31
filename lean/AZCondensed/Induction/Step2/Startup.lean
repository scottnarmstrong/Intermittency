module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.freshTensor
import AZCondensed.Frozen.Defs.firstCoordVec
import AZCondensed.Induction.Step.History
import AZCondensed.Fresh.Multiplier.Scale
import AZCondensed.Slopes.Tilt.MeanGradient

/-! # Startup, the scalar bias, and the induction history -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Topology Matrix.Norms.Elementwise

namespace AZCondensed.Induction

noncomputable section

variable (d : ℕ) (cstar : ℝ)

variable (startup : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      let m : ℤ := n + 2 + g
      (∀ k ∈ cellIndex d n (m - 2),
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)
        let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
          matVecMul (matTranspose (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        AEMeasurable D M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (D ω))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
      (1 / 2 : ℝ≥0∞) ≤ observationMoment M n e' obs p (n + 2) 0 ∧
      observationMoment M n e' obs p (n + 2) 0 < ⊤ ∧
      (molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
        let S := observationMoment M n e' obs p m 0
        0 < S ∧ S < ⊤ ∧
          |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (g : ℝ)| ≤
            C * p * Real.sqrt γ))

include startup in
/-- The short logarithmic clock is the last clause of the joint startup statement. -/
theorem induction_startup_clock_of_inputs (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ J : ℕ, 64 ≤ J → ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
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
          C * p * Real.sqrt γ := by
  intro J hJ
  obtain ⟨C₀, hC₀, H⟩ := startup d hd J hJ cstar hcstar
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hmax, H⟩ := H lam hlam
  refine ⟨C, γ₀, hC, hγ₀, hmax, ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs g hg hρ
  exact (H γ hγ hγmax p hp hr M hM hR n e' he' obs g hg).2.2.2 hρ

include startup in
/-- The joint startup statement at gap zero bounds and makes finite the base moment. -/
theorem induction_startup_base_of_inputs (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ J : ℕ, 64 ≤ J → ∃ C₀ γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
        (1 / 2 : ℝ≥0∞) ≤ observationMoment M n e' obs p (n + 2) 0 ∧
          observationMoment M n e' obs p (n + 2) 0 < ⊤ := by
  intro J hJ
  obtain ⟨C₀, hC₀, H⟩ := startup d hd J hJ cstar hcstar
  obtain ⟨_, γ₀, _, hγ₀, hmax, H⟩ := H 0 le_rfl
  refine ⟨C₀, γ₀, hC₀, hγ₀, hmax, ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hnon : 0 ≤ 3 * (J : ℤ) * blockLength γ := by positivity
  obtain ⟨_, hlo, hfin, _⟩ := H γ hγ hγmax p hp hr M hM hR n e' he' obs 0 (by simpa using hnon)
  exact ⟨hlo, hfin⟩

include startup in
/-- The zero-gap startup estimate gives the scalar mean-gradient bias at every scale. -/
theorem induction_mean_bias_of_inputs (J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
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
          (1 + b j) • ξ := by
  obtain ⟨B, hB, H⟩ := startup d hd J hJ cstar hcstar
  obtain ⟨C, δ, hC, hδ, hδB, H⟩ := H 0 le_rfl
  obtain ⟨B', hB', D, ε, hD, hε, hεB', H'⟩ :=
    Slopes.mean_cell_gradient_bias_of_inputs d hd J hJ cstar hcstar
      ⟨B, hB, C, δ, hC, hδ, hδB, fun γ hγ hγmax p hp hr M hM hR n e' he' obs g hg ↦
        (H γ hγ hγmax p hp hr M hM hR n e' he' obs g hg).1⟩
  have hBpos : 0 < B' := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB')
  have ht := Fresh.Multiplier.blockLength_mul_rpow_tendsto_zero (r := 1) (by norm_num)
  simp only [Real.rpow_one] at ht
  obtain ⟨δ', hδ', hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.1
    (ht.eventually (gt_mem_nhds (show 0 < B'⁻¹ / 4 by positivity)))
  refine ⟨B', hB', D, min ε δ', hD, lt_min hε hδ', (min_le_left _ _).trans hεB', ?_⟩
  intro γ hγ hγmax M hM hR
  have hsmall' := hsmall ⟨hγ, hγmax.trans (min_le_right _ _)⟩
  have hp : (2 : ℝ) ^ 2 * γ * blockLength γ ≤ B'⁻¹ := by
    change ↑(blockLength γ) * γ < B'⁻¹ / 4 at hsmall'
    rw [show (2 : ℝ) ^ 2 * γ * blockLength γ = 4 * (↑(blockLength γ) * γ) by ring]
    linarith only [hsmall']
  let i : Fin d := ⟨0, by omega⟩
  let e := firstCoordVec d
  let b j := (∫ ω, volumeAverageVec (cube 0 (j - 2))
    (harmonicCubeGrad M 0 j ω e) ∂M.P.toMeasure) i - 1
  refine ⟨b, fun j ↦ ?_⟩
  obtain ⟨bj, hj, hmean⟩ := H' γ hγ (hγmax.trans (min_le_left _ _)) 2 le_rfl hp M hM hR j
  have he : e i = 1 := ite_eq_left rfl
  have hb : b j = bj := by
    have h := congrFun (hmean e).2 i
    dsimp only [b]
    change _ = (1 + bj) * e i at h
    rw [he, mul_one] at h
    linarith only [h]
  rw [hb]
  exact ⟨hj, hmean⟩

include startup in
/-- Equation (9.2). The first three J rungs satisfy the startup logarithmic estimate. -/
theorem startup_ladder_from_startup_of_inputs (J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ i : ℕ, i < 3 * J →
      let m := ladderScale g₀ (blockLength γ) i
      let S := observationMoment M n e' obs p m 0
      0 < S ∧ S < ⊤ ∧
      |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (m - n - 2)| ≤
        C * p * Real.sqrt γ := by
  have hclock := induction_startup_clock_of_inputs d cstar startup hd hcstar J hJ
  exact startup_ladder_of_inputs d J cstar hclock

include startup in
/-- Lemma 9.1 (startup reference). The reference moment is bounded relative to the first rung. -/
theorem startup_reference_from_startup_of_inputs (J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      let S := fun m ↦ observationMoment M n e' obs p m 0
      Real.log ((S (n + 2)).toReal / (S g₀).toReal) ≤ C * p * Real.sqrt γ := by
  have hclock := induction_startup_clock_of_inputs d cstar startup hd hcstar J hJ
  exact startup_reference_of_inputs d J cstar hclock hJ

include startup in
/-- Equation (9.4). The consecutive startup logarithms have a signed scalar-corrected error of order
p√γ. -/
theorem startup_ladder_step_from_startup_of_inputs (J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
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
    ∀ j : ℕ, 1 ≤ j → j < 3 * J →
      let g := ladderScale g₀ (blockLength γ)
      let x := fun i ↦ observationMoment M n e' obs p (g i) 0
      |Real.log ((x j).toReal / (x (j - 1)).toReal) -
        Real.log 3 * growthExponent d p * γ * blockLength γ -
        p * (b (g j) - b (g (j - 1)))| ≤ C * p * Real.sqrt γ := by
  have hclock := induction_startup_clock_of_inputs d cstar startup hd hcstar J hJ
  have hmean := fun d hd J hJ cstar hcstar ↦ induction_mean_bias_of_inputs d cstar startup J hd hJ hcstar
  exact startup_ladder_step_of_inputs d J cstar hclock hmean hd hJ hcstar

include startup in
/-- Equation (9.5). The past rung growth obeys two-sided drift bounds, with an error coefficient
independent of the coefficient K in the signed induction hypothesis. -/
theorem growth_past_from_startup_of_inputs (J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ K : ℝ, 0 ≤ K →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
      ∀ i ℓ : ℕ, i ≤ ℓ → ℓ < k →
        ((ℓ : ℝ) - i) * D / 2 - C * p * Real.sqrt γ ≤
          Real.log ((x ℓ).toReal / (x i).toReal) ∧
        Real.log ((x ℓ).toReal / (x i).toReal) ≤
          3 * ((ℓ : ℝ) - i) * D / 2 + C * p * Real.sqrt γ := by
  have hclock := induction_startup_clock_of_inputs d cstar startup hd hcstar J hJ
  have hmean := fun d hd J hJ cstar hcstar ↦ induction_mean_bias_of_inputs d cstar startup J hd hJ hcstar
  exact growth_past_of_inputs d J cstar hclock hmean hd hJ hcstar

include startup in
/-- Lemma 9.1 (history). The reference moment and all earlier rungs satisfy the history condition
through k−1. -/
theorem maximalHistory_of_growth_cmp_from_startup_of_inputs (J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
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
  have hclock := induction_startup_clock_of_inputs d cstar startup hd hcstar J hJ
  have hmean := fun d hd J hJ cstar hcstar ↦ induction_mean_bias_of_inputs d cstar startup J hd hJ hcstar
  exact maximalHistory_of_growth_cmp_of_inputs d J cstar hclock hmean
    (induction_startup_base_of_inputs d cstar startup hd hcstar J hJ) hd hJ hcstar

end

end AZCondensed.Induction
