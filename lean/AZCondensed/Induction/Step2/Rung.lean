module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.taylorRemainder
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AZCondensed.Induction.Step.RatioAlgebra
import AZCondensed.Induction.Step.Remainders
import AZCondensed.Induction.Step2.Multiplier
import AZCondensed.Induction.Step2.Startup
import AZCondensed.TwoLevel.StartupB.Expansion

/-! # The consecutive estimates in the induction from the paper's inputs -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Induction

noncomputable section

variable (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)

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

variable (band_row : ∀ (d : ℕ) (_hd : 2 ≤ d),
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

variable (tilt_stability : ∀ (d : ℕ) (_hd : 2 ≤ d),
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

variable (fresh_multiplier : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
        C * (1 + lam) * p ^ 2 * γ * Book.Ch02.vecNorm (η ω) ^ p)

include startup band_row tilt_stability in
/-- Equation (9.7). The sum of the signed variation error and the Taylor remainder is bounded on the
preceding rung. -/
theorem growth_remainders_from_frozen_of_inputs (hd : 2 ≤ d)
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
  have hstartup := induction_startup_clock_of_inputs d cstar startup hd hcstar
  have hbase := induction_startup_base_of_inputs d cstar startup hd hcstar
  have hmean := fun d hd J hJ cstar hcstar ↦
    induction_mean_bias_of_inputs d cstar startup J hd hJ hcstar
  exact growth_remainders_of_inputs d cstar hstartup hmean hbase band_row tilt_stability hd hcstar

include startup band_row tilt_stability fresh_multiplier in
private theorem uniform_rung_estimates_from_frozen (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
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
      let m := g k
      let L := m - blockLength γ
      let B := p * (b m - b L)
      |(x k).toReal / (x (k - 1)).toReal - Real.exp D -
        B * ((x (k - 1 - J)).toReal / (x (k - 1)).toReal)| ≤ C * p ^ 2 * γ ∧
      |(x k).toReal / (Real.exp D * (x (k - 1)).toReal) - 1 - B| ≤ C * p ^ 2 * γ ∧
      |(x k).toReal / (Real.exp D * (x (k - 1)).toReal) - 1| ≤ C * p * Real.sqrt γ ∧
      C * p * Real.sqrt γ ≤ 1 / 2 ∧
      0 < x k ∧ x k < ⊤ ∧
      |Real.log ((x k).toReal / (x (k - 1)).toReal) - D - B| ≤ C * p ^ 2 * γ := by
  obtain ⟨J₀, hJ₀, hrem⟩ :=
    growth_remainders_from_frozen_of_inputs d cstar startup band_row tilt_stability hd hcstar
  obtain ⟨Jb, _, hband⟩ := band_row d hd
  refine ⟨max J₀ Jb, hJ₀.trans (le_max_left _ _), ?_⟩
  intro J hJ
  have h64 : 64 ≤ J := hJ₀.trans ((le_max_left _ _).trans hJ)
  obtain ⟨Br, hBr, hrem⟩ := hrem J ((le_max_left _ _).trans hJ)
  obtain ⟨Bb, hBb, Cb, δb, hCb, hδb, _, hband⟩ :=
    hband J ((le_max_right _ _).trans hJ) cstar hcstar
  obtain ⟨Bp, hBp, hpast⟩ :=
    growth_past_from_startup_of_inputs d cstar startup J hd h64 hcstar
  obtain ⟨Bh, hBh, hhist⟩ :=
    maximalHistory_of_growth_cmp_from_startup_of_inputs d cstar startup J hd h64 hcstar
  obtain ⟨Bf, hBf, hfresh⟩ :=
    growth_multiplier_from_fresh_of_inputs d hd J h64 cstar hcstar fresh_multiplier
  let C₀ := max (max Br Bb) (max Bp (max Bh Bf))
  have hr₀ : Br ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hb₀ : Bb ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hp₀ : Bp ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hh₀ : Bh ≤ C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hf₀ : Bf ≤ C₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpositive (B : ℝ) (hB : max 256 (3 * (J : ℝ)) ≤ B) : 0 < B :=
    (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB)
  have hC₀pos := (hpositive Br hBr).trans_le hr₀
  have hC₀ := hBr.trans hr₀
  have hC₀inv : C₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    linarith only [(le_max_left (256 : ℝ) _).trans hC₀])
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨Cr, hCr, hrem⟩ := hrem lam hlam
  obtain ⟨Cf, δf, hCf, hδf, _, hfresh⟩ := hfresh lam hlam
  obtain ⟨Cp, hCp, hpast⟩ := hpast lam hlam
  let C₁ := Cr + Cf
  let T := (3 / 2 : ℝ) * J + 1
  let C₂ := C₁ + 2 * Cb * (T * Real.log 3 + Cp)
  let C₃ := C₂ + 2 * Cp
  let C := C₃ + 2 * C₃ ^ 2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have h₂ : C₁ ≤ C₂ := le_add_of_nonneg_right (by positivity)
  have h₃ : C₂ ≤ C₃ := le_add_of_nonneg_right (by positivity)
  have h₄ : C₃ ≤ C := le_add_of_nonneg_right (by positivity)
  have h₁ : 1 ≤ C₁ := by dsimp [C₁]; linarith
  have hC : 1 ≤ C := h₁.trans (h₂.trans (h₃.trans h₄))
  have hCpC : Cp ≤ C := by
    have := h₁.trans h₂
    dsimp only [C₃] at h₄
    linarith
  obtain ⟨δs, hδs, hsmall⟩ := induction_sqrt_order_small (show 0 < (2 * C)⁻¹ by positivity)
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨δr, hδr, _, hrem⟩ := hrem K hK
  obtain ⟨δp, hδp, _, hpast⟩ := hpast K hK
  obtain ⟨_, δh, _, hδh, _, hhist⟩ := hhist lam hlam K hK
  refine ⟨min (min (min δr δb) (min δp δh)) (min (min δf δs) C₀⁻¹),
    lt_min (lt_min (lt_min hδr hδb) (lt_min hδp hδh)) (lt_min (lt_min hδf hδs) (inv_pos.mpr hC₀pos)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγmax M hM hR
  have hγr := hγmax.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγb := hγmax.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγp := hγmax.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγh := hγmax.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγf := hγmax.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγs := hγmax.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨b, hb, hpast⟩ := hpast γ hγ hγp M hM hR
  obtain ⟨br, hbr, hrem⟩ := hrem γ hγ hγr M hM hR
  obtain ⟨bb, hbb, hband⟩ := hband γ hγ hγb M hM hR
  obtain ⟨bh, hbh, hhist⟩ := hhist γ hγ hγh M hM hR
  refine ⟨b, fun j ↦ ⟨(hb j).1.trans (mul_le_mul_of_nonneg_right hCpC (Real.sqrt_nonneg _)),
    (hb j).2⟩, ?_⟩
  intro p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk g x D hx hc m L B
  have he₀ : e' ≠ 0 := by
    intro he
    simp only [he, Book.Ch02.vecNorm, WithLp.toLp_zero, norm_zero, zero_ne_one] at he'
  have eqb (j : ℤ) (t : ℝ)
      (ht : (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω e') ∂M.P.toMeasure) = (1 + t) • e') : t = b j := by
    have hh := (smul_left_injective ℝ he₀) (ht.symm.trans ((hb j).2 e').2)
    linarith only [hh]
  have hr_eq : br = b := funext fun j ↦ eqb j _ (hbr j e').2
  have hb_eq : bb = b := funext fun j ↦ eqb j _ (hbb j e').2
  have hh_eq : bh = b := funext fun j ↦ eqb j _ ((hbh j).2 e').2
  subst br
  subst bh
  subst bb
  have hpast := hpast p hp (hr.trans (inv_anti₀ (hpositive Bp hBp) hp₀)) n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc
  have hhist := hhist p hp (hr.trans (inv_anti₀ (hpositive Bh hBh) hh₀)) n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc
  have hrem := hrem p hp (hr.trans (inv_anti₀ (hpositive Br hBr) hr₀)) n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc
  have hfresh := (hfresh γ hγ hγf p hp (hr.trans (inv_anti₀ (hpositive Bf hBf) hf₀))
    M hM hR n hρ e' he' obs g₀ hg₀ hg₁ k hk hx).2
  have hband := (hband p hp (hr.trans (inv_anti₀ (hpositive Bb hBb) hb₀))
    n e' he' obs g₀ hg₀ hg₁ k hk hhist).2.2
  let c := m - ((J : ℤ) + 1) * blockLength γ
  let y := (x (k - 1)).toReal
  let z := (x (k - 1 - J)).toReal
  let X := (x k).toReal
  let v := firstVariation M n e' obs p m L c
  let r := taylorRemainder M n e' obs p m L c
  let f := topMeanMoment M n e' obs p m L c
  have hy : 0 < y := ENNReal.toReal_pos_iff.mpr (hx _ (by omega))
  have hz : 0 < z := ENNReal.toReal_pos_iff.mpr (hx _ (by omega))
  have hxz : z ≤ 2 * y := by
    have h := hhist.2 (k - 1 - J) (k - 1) (by omega) le_rfl
    have h' := ENNReal.toReal_mono h.2.ne ((le_max_right _ _).trans h.1)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using h'
  have hX : X = f + v + r := by
    exact TwoLevel.top_moment_expansion M n e' obs p m L c
  change |f - Real.exp D * y| ≤ Cf * p ^ 2 * γ * y at hfresh
  change |v - B * z| + |r| ≤ Cr * p ^ 2 * γ * y at hrem
  have hratio : |X / y - Real.exp D - B * (z / y)| ≤ C₁ * p ^ 2 * γ := by
    calc
      _ = |(f - Real.exp D * y + (v - B * z) + r) / y| := by
        rw [hX]
        congr 1
        field_simp [hy.ne']
        ring
      _ ≤ (|f - Real.exp D * y| + (|v - B * z| + |r|)) / y := by
        rw [abs_div, abs_of_pos hy]
        apply div_le_div_of_nonneg_right _ hy.le
        rw [add_assoc]
        exact (abs_add_le (f - Real.exp D * y) (v - B * z + r)).trans
          (add_le_add le_rfl (abs_add_le (v - B * z) r))
      _ ≤ _ := (div_le_iff₀ hy).mpr (by dsimp only [C₁]; nlinarith only [hfresh, hrem])
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    have hγone : γ < 1 := hγmax.trans_lt (lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_lt (min_le_right _ _) (inv_lt_one_of_one_lt₀ (by
        linarith only [(le_max_left (256 : ℝ) _).trans hC₀]))))
    have hlg := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ hγone
    have hp : 0 < blockLength γ := Int.ceil_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr hlg.ne))
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have hp₀' : 0 ≤ p := by linarith
  have hD : 0 ≤ D := by
    dsimp only [D]
    have hhn : 0 ≤ (blockLength γ : ℝ) := by linarith
    unfold growthExponent
    positivity
  obtain ⟨hlo, hhi⟩ := hpast (k - 1 - J) (k - 1) (by omega) (by omega)
  have hj : (((k - 1 : ℕ) : ℝ) - ((k - 1 - J : ℕ) : ℝ)) = J := by
    rw [Nat.cast_sub (show J ≤ k - 1 by omega)]
    ring
  change (((k - 1 : ℕ) : ℝ) - ((k - 1 - J : ℕ) : ℝ)) * D / 2 -
    Cp * p * Real.sqrt γ ≤ Real.log (y / z) at hlo
  change Real.log (y / z) ≤ 3 * (((k - 1 : ℕ) : ℝ) - ((k - 1 - J : ℕ) : ℝ)) * D / 2 +
    Cp * p * Real.sqrt γ at hhi
  rw [hj] at hlo hhi
  let q := p * Real.sqrt γ
  have hl : |Real.log (z / y) - D| ≤ T * D + Cp * q := by
    rw [Real.log_div hz.ne' hy.ne']
    rw [Real.log_div hy.ne' hz.ne'] at hlo hhi
    dsimp only [T, q]
    exact abs_le.mpr ⟨by linarith only [hhi], by
      linarith only [hlo, hD, mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hD]⟩
  have hb' : |B| ≤ Cb * (p * Real.sqrt (γ / blockLength γ)) := by
    dsimp only [B]
    rw [abs_mul, abs_of_nonneg hp₀']
    have hv := mul_le_mul_of_nonneg_left hband hp₀'
    nlinarith only [hv]
  obtain ⟨hclock, hqband⟩ := band_error_clock_le d hp hγ hh (hr.trans hC₀inv)
  have habs : 2 * |B| * |Real.log (z / y) - D| ≤
      2 * Cb * (T * Real.log 3 + Cp) * (p ^ 2 * γ) := by
    have hmul := mul_le_mul hb' hl (abs_nonneg _) (by positivity :
      0 ≤ Cb * (p * Real.sqrt (γ / blockLength γ)))
    calc
      _ = 2 * (|B| * |Real.log (z / y) - D|) := by ring
      _ ≤ 2 * (Cb * (p * Real.sqrt (γ / blockLength γ)) * (T * D + Cp * q)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 * Cb * ((T * Real.log 3) * (p * Real.sqrt (γ / blockLength γ) *
          (growthExponent d p * γ * blockLength γ)) +
          Cp * (p * Real.sqrt (γ / blockLength γ) * (p * Real.sqrt γ))) := by
        dsimp only [D, q]
        ring
      _ ≤ 2 * Cb * ((T * Real.log 3) * (p ^ 2 * γ) + Cp * (p ^ 2 * γ)) := by
        have hl := mul_le_mul_of_nonneg_left hclock (mul_nonneg hT hlog)
        have hr := mul_le_mul_of_nonneg_left hqband (show 0 ≤ Cp by linarith)
        exact mul_le_mul_of_nonneg_left (add_le_add hl hr) (by positivity)
      _ = _ := by ring
  have hrel : |X / (Real.exp D * y) - 1 - B| ≤ C₂ * p ^ 2 * γ := by
    have h' := normalized_ratio_error_le hy hz hD hxz hratio
    dsimp only [C₂]
    nlinarith only [h', habs]
  have hbq : |B| ≤ 2 * Cp * q := by
    dsimp only [B, q]
    rw [abs_mul, abs_of_nonneg hp₀']
    have hbd := (abs_sub (b m) (b L)).trans (add_le_add (hb _).1 (hb _).1)
    nlinarith only [mul_le_mul_of_nonneg_left hbd hp₀']
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq₂ : q ^ 2 = p ^ 2 * γ := by dsimp [q]; rw [mul_pow, Real.sq_sqrt hγ.le]
  have hqhalf := hsmall γ hγ hγs p hp (hr.trans hC₀inv)
  have hhalf : C * q ≤ 1 / 2 := by
    have he : 0 < 2 * C := by positivity
    have hq' : q ≤ 1 / (2 * C) := by rw [one_div]; exact hqhalf
    have h := (le_div_iff₀ he).mp hq'
    linarith only [h]
  have hqle : q ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hC hq
    linarith only [hh, hhalf]
  have hsq : p ^ 2 * γ ≤ q := by rw [← hq₂]; nlinarith only [mul_nonneg hq (sub_nonneg.mpr hqle)]
  have hs : |X / (Real.exp D * y) - 1| ≤ C₃ * q := by
    have ha := abs_add_le (X / (Real.exp D * y) - 1 - B) B
    rw [sub_add_cancel] at ha
    exact ha.trans (by
      have hh := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C₂ from (by norm_num : (0 : ℝ) ≤ 1).trans (h₁.trans h₂))
      dsimp only [C₃]
      linarith only [hrel, hbq, hh])
  have hsC := mul_le_mul_of_nonneg_right h₄ hq
  have ⟨hx₀, hxf, hlogerr⟩ := log_ratio_error_le hy hs
    (hsC.trans hhalf) hrel
  have hlogC : C₂ * p ^ 2 * γ + 2 * (C₃ * q) ^ 2 ≤ C * p ^ 2 * γ := by
    rw [mul_pow, hq₂]
    have hh := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ p ^ 2 * γ by positivity)
    dsimp only [C]
    nlinarith only [hh]
  have hqC : C * p * Real.sqrt γ = C * q := by dsimp only [q]; ring
  rw [hqC]
  refine ⟨hratio.trans ?_, hrel.trans ?_, ?_, hhalf, hx₀, hxf, hlogerr.trans hlogC⟩
  · have hh := h₂.trans (h₃.trans h₄)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) hγ.le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₃.trans h₄) (sq_nonneg _)) hγ.le
  · exact hs.trans hsC


include startup band_row tilt_stability fresh_multiplier in
/-- Equation (9.8). The one-step moment ratio retains the factor at the earlier rung. -/
theorem growth_step_ratio_from_frozen_of_inputs (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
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
      let m := g k
      let L := m - blockLength γ
      let B := p * (b m - b L)
      |(x k).toReal / (x (k - 1)).toReal - Real.exp D -
        B * ((x (k - 1 - J)).toReal / (x (k - 1)).toReal)| ≤ C * p ^ 2 * γ := by
  obtain ⟨J₀, hJ₀, h⟩ := uniform_rung_estimates_from_frozen d cstar startup band_row tilt_stability
    fresh_multiplier hd hcstar
  refine ⟨J₀, hJ₀, fun J hJ ↦ ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h J hJ
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h lam hlam
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγC₀, h⟩ := h K hK
  refine ⟨γ₀, hγ₀, hγC₀, fun γ hγ hγmax M hM hR ↦ ?_⟩
  obtain ⟨b, hb, h⟩ := h γ hγ hγmax M hM hR
  exact ⟨b, hb, fun p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc ↦
    (h p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc).1⟩

include startup band_row tilt_stability fresh_multiplier in
/-- Lemma 9.1 (relative step). The normalized moment ratio has the signed scalar correction. -/
theorem growth_relative_step_from_frozen_of_inputs (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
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
      let m := g k
      let L := m - blockLength γ
      let B := p * (b m - b L)
      |(x k).toReal / (Real.exp D * (x (k - 1)).toReal) - 1 - B| ≤ C * p ^ 2 * γ := by
  obtain ⟨J₀, hJ₀, h⟩ := uniform_rung_estimates_from_frozen d cstar startup band_row tilt_stability
    fresh_multiplier hd hcstar
  refine ⟨J₀, hJ₀, fun J hJ ↦ ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h J hJ
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h lam hlam
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγC₀, h⟩ := h K hK
  refine ⟨γ₀, hγ₀, hγC₀, fun γ hγ hγmax M hM hR ↦ ?_⟩
  obtain ⟨b, hb, h⟩ := h γ hγ hγmax M hM hR
  exact ⟨b, hb, fun p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc ↦
    (h p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc).2.1⟩

include startup band_row tilt_stability fresh_multiplier in
/-- Lemma 9.1 (log step). The normalized ratio is positive and its logarithm has the stated signed
error. -/
theorem growth_log_step_from_frozen_of_inputs (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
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
      let m := g k
      let L := m - blockLength γ
      let B := p * (b m - b L)
      |(x k).toReal / (Real.exp D * (x (k - 1)).toReal) - 1| ≤ C * p * Real.sqrt γ ∧
      C * p * Real.sqrt γ ≤ 1 / 2 ∧
      0 < x k ∧ x k < ⊤ ∧
      |Real.log ((x k).toReal / (x (k - 1)).toReal) - D - B| ≤ C * p ^ 2 * γ := by
  obtain ⟨J₀, hJ₀, h⟩ := uniform_rung_estimates_from_frozen d cstar startup band_row tilt_stability
    fresh_multiplier hd hcstar
  refine ⟨J₀, hJ₀, fun J hJ ↦ ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h J hJ
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h lam hlam
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγC₀, h⟩ := h K hK
  refine ⟨γ₀, hγ₀, hγC₀, fun γ hγ hγmax M hM hR ↦ ?_⟩
  obtain ⟨b, hb, h⟩ := h γ hγ hγmax M hM hR
  exact ⟨b, hb, fun p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc ↦
    (h p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk hx hc).2.2⟩


end

end AZCondensed.Induction
