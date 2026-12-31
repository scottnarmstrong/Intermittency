module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.taylorRemainder
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AZCondensed.Induction.Step2.Rung
import AZCondensed.Induction.Step2.Startup
import AZCondensed.Induction.Step2.ObservationMoment
import AZCondensed.Induction.Step.Admissibility
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closing the signed induction and recovering every observation scale -/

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

include hd hcstar startup band_row tilt_stability fresh_multiplier in
/-- Equation (9.3). One fixed signed logarithmic error bound works at every nonstartup rung. -/
theorem growth_cmp_from_frozen_of_inputs :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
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
    ∀ k : ℕ, 3 * J ≤ k →
      let g := ladderScale g₀ (blockLength γ)
      let x := fun i ↦ observationMoment M n e' obs p (g i) 0
      let D := Real.log 3 * growthExponent d p * γ * blockLength γ
      0 < x k ∧ x k < ⊤ ∧
      |Real.log ((x k).toReal / (x (k - 1)).toReal) - D -
        p * (b (g k) - b (g (k - 1)))| ≤ C * p ^ 2 * γ := by
  obtain ⟨J₀, hJ₀, hs⟩ := growth_log_step_from_frozen_of_inputs d cstar startup band_row
    tilt_stability fresh_multiplier hd hcstar
  refine ⟨J₀, hJ₀, fun J hJ ↦ ?_⟩
  have h64 := hJ₀.trans hJ
  obtain ⟨B, hB, hs⟩ := hs J hJ
  obtain ⟨B', hB', hu⟩ := startup_ladder_from_startup_of_inputs d cstar startup J hd h64 hcstar
  let C₀ := max B B'
  have hBpos : 0 < B := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB)
  have hB'pos : 0 < B' := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB')
  have hp₀ : 0 < C₀ := hBpos.trans_le (le_max_left _ _)
  refine ⟨C₀, hB.trans (le_max_left _ _), fun lam hlam ↦ ?_⟩
  obtain ⟨C, hC, hs⟩ := hs lam hlam
  obtain ⟨δ, hδ, _, hs⟩ := hs C (by linarith)
  obtain ⟨_, δ', _, hδ', _, hu⟩ := hu lam hlam
  refine ⟨C, min (min δ δ') C₀⁻¹, hC, lt_min (lt_min hδ hδ') (inv_pos.mpr hp₀),
    min_le_right _ _, ?_⟩
  intro γ hγ hγmax M hM hR
  obtain ⟨b, hb, hs⟩ := hs γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_left _ _))) M hM hR
  refine ⟨b, hb, ?_⟩
  intro p hp hr n hρ e' he' obs g₀ hg₀ hg₁
  have hs := hs p hp (hr.trans (inv_anti₀ hBpos (le_max_left _ _))) n hρ e' he' obs g₀ hg₀ hg₁
  have hu := hu γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_right _ _))) p hp
    (hr.trans (inv_anti₀ hB'pos (le_max_right _ _))) M hM hR n hρ e' he' obs g₀ hg₀ hg₁
  let g := ladderScale g₀ (blockLength γ)
  let x := fun i ↦ observationMoment M n e' obs p (g i) 0
  let D := Real.log 3 * growthExponent d p * γ * blockLength γ
  have hi (k : ℕ) : (0 < x k ∧ x k < ⊤) ∧ (3 * J ≤ k →
      |Real.log ((x k).toReal / (x (k - 1)).toReal) - D -
        p * (b (g k) - b (g (k - 1)))| ≤ C * p ^ 2 * γ) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : 3 * J ≤ k
      · have hk' := hs k hk (fun i hi ↦ (ih i hi).1)
          (fun i hi hik ↦ (ih i hik).2 hi)
        refine ⟨⟨hk'.2.2.1, hk'.2.2.2.1⟩, fun _ ↦ ?_⟩
        have hL := (induction_previous_scales g₀ (blockLength γ) J k (by omega)).1
        change g k - blockLength γ = g (k - 1) at hL
        have hlog := hk'.2.2.2.2
        change |Real.log ((x k).toReal / (x (k - 1)).toReal) - D -
          p * (b (g k) - b (g k - blockLength γ))| ≤ _ at hlog
        rwa [hL] at hlog
      · have h := hu k (by omega)
        exact ⟨⟨h.1, h.2.1⟩, fun h ↦ False.elim (hk h)⟩
  intro k hk
  exact ⟨(hi k).1.1, (hi k).1.2, (hi k).2 hk⟩

include hd hcstar startup band_row tilt_stability fresh_multiplier in
/-- Lemma 9.1 (sum growth). Telescoping the corrected logarithms gives absolute growth for each
later rung. -/
theorem growth_sum_from_frozen_of_inputs :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
      let m := ladderScale g₀ (blockLength γ) k
      let S := observationMoment M n e' obs p m 0
      0 < S ∧ S < ⊤ ∧
      |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (m - n - 2)| ≤
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2) := by
  obtain ⟨J₀, hJ₀, hg⟩ :=
    growth_cmp_from_frozen_of_inputs d hd cstar hcstar startup band_row tilt_stability fresh_multiplier
  refine ⟨J₀, hJ₀, fun J hJ ↦ ?_⟩
  have h64 := hJ₀.trans hJ
  obtain ⟨B, hB, hg⟩ := hg J hJ
  obtain ⟨B', hB', hs⟩ := startup_ladder_from_startup_of_inputs d cstar startup J hd h64 hcstar
  let C₀ := max B B'
  have hBpos : 0 < B := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB)
  have hB'pos : 0 < B' := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB')
  have hC₀pos : 0 < C₀ := hBpos.trans_le (le_max_left _ _)
  refine ⟨C₀, hB.trans (le_max_left _ _), fun lam hlam ↦ ?_⟩
  obtain ⟨Cg, δg, hCg, hδg, _, hg⟩ := hg lam hlam
  obtain ⟨Cs, δs, hCs, hδs, _, hs⟩ := hs lam hlam
  let C := max (Cs + 2 * Cg) (2 * ((d : ℝ) + 2) * Cg)
  have hfirst : Cs + 2 * Cg ≤ C := le_max_left _ _
  have hlast : 2 * ((d : ℝ) + 2) * Cg ≤ C := le_max_right _ _
  have hC : 1 ≤ C := by linarith
  refine ⟨C, min (min δg δs) C₀⁻¹, hC, lt_min (lt_min hδg hδs) (inv_pos.mpr hC₀pos),
    min_le_right _ _, ?_⟩
  intro γ hγ hγmax M hM hR
  obtain ⟨b, hb, hg⟩ := hg γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_left _ _))) M hM hR
  intro p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk m S
  have hg := hg p hp (hr.trans (inv_anti₀ hBpos (le_max_left _ _))) n hρ e' he' obs g₀ hg₀ hg₁
  have hs := hs γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_right _ _))) p hp
    (hr.trans (inv_anti₀ hB'pos (le_max_right _ _))) M hM hR n hρ e' he' obs g₀ hg₀ hg₁
  let h := blockLength γ
  let g := ladderScale g₀ h
  let x i := observationMoment M n e' obs p (g i) 0
  let A := Real.log 3 * growthExponent d p * γ
  let v i := Real.log (x i).toReal - A * ((g i : ℝ) - n - 2) - p * b (g i)
  let a := 3 * J - 1
  have hγone : γ < 1 := hγmax.trans_lt (lt_of_le_of_lt (min_le_right _ _) (inv_lt_one_of_one_lt₀ (by
    linarith only [(le_max_left (256 : ℝ) _).trans (hB.trans (le_max_left B B'))])))
  have hpos : 0 < h := Int.ceil_pos.mpr (mul_pos (by norm_num)
    (abs_pos.mpr (Real.logb_neg (by norm_num) hγ hγone).ne))
  have hpos' : 0 < (h : ℝ) := Int.cast_pos.mpr hpos
  have hx (i : ℕ) : 0 < (x i).toReal := by
    by_cases hi : 3 * J ≤ i
    · exact ENNReal.toReal_pos_iff.mpr ⟨(hg i hi).1, (hg i hi).2.1⟩
    · exact ENNReal.toReal_pos_iff.mpr ⟨(hs i (by omega)).1, (hs i (by omega)).2.1⟩
  have he (i : ℕ) (hi : a ≤ i) : |v (i + 1) - v i| ≤ Cg * p ^ 2 * γ := by
    have hh := (hg (i + 1) (by omega)).2.2
    change |Real.log ((x (i + 1)).toReal / (x i).toReal) - A * h -
      p * (b (g (i + 1)) - b (g i))| ≤ _ at hh
    rw [Real.log_div (hx _).ne' (hx _).ne'] at hh
    have hg' : (g (i + 1) : ℝ) - (g i : ℝ) = h := by
      exact_mod_cast (show g (i + 1) - g i = h by simp only [g, ladderScale, Nat.cast_add, Nat.cast_one]; ring)
    dsimp only [v]
    apply abs_le.mpr
    constructor <;> nlinarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, congrArg (A * ·) hg']
  have hsum : |v k - v a| ≤ ((k : ℝ) - a) * (Cg * p ^ 2 * γ) := by
    have hak : a ≤ k := by omega
    rw [← Finset.sum_Ico_sub v hak]
    calc
      _ ≤ ∑ j ∈ Finset.Ico a k, |v (j + 1) - v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico a k, Cg * p ^ 2 * γ :=
        Finset.sum_le_sum fun j hj ↦ he j (Finset.mem_Ico.mp hj).1
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hak]
  have hstart := (hs a (by omega)).2.2
  have hpp : 0 ≤ p := by linarith
  have hbd := (abs_sub (b (g k)) (b (g a))).trans (add_le_add (hb _).1 (hb _).1)
  have hbd' := mul_le_mul_of_nonneg_left hbd hpp
  rw [← abs_of_nonneg hpp, ← abs_mul, abs_of_nonneg hpp] at hbd'
  have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hpA : p ^ 2 ≤ 2 * ((d : ℝ) + 2) * growthExponent d p := by
    rw [growthExponent, mul_div_cancel₀ _ (by positivity)]
    nlinarith only [mul_nonneg hpp (Nat.cast_nonneg (α := ℝ) d)]
  have hka : 0 ≤ (k : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast (show a ≤ k by omega))
  have hga : (n : ℝ) + 2 ≤ (g a : ℝ) := by
    exact_mod_cast (hg₀.trans (le_add_of_nonneg_right
      (mul_nonneg (Int.natCast_nonneg a) hpos.le)) : n + 2 ≤ g a)
  have helapsed : ((k : ℝ) - a) * h = (g k : ℝ) - (g a : ℝ) := by
    simp only [g, ladderScale, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  have htimes : (k : ℝ) - a ≤ ((g k : ℝ) - n - 2) / h := by
    apply (le_div_iff₀ hpos').mpr
    linarith only [helapsed, hga]
  have hmk : 0 ≤ (m : ℝ) - n - 2 := by
    change 0 ≤ (g k : ℝ) - n - 2
    linarith only [helapsed, hga, mul_nonneg hka hpos'.le]
  have hsum' : ((k : ℝ) - a) * (Cg * p ^ 2 * γ) ≤
      C / (h : ℝ) * growthExponent d p * γ * ((m : ℝ) - n - 2) := calc
    _ ≤ ((k : ℝ) - a) * (Cg * (2 * ((d : ℝ) + 2) * growthExponent d p) * γ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpA (by linarith))
        hγ.le) hka
    _ = ((k : ℝ) - a) * (2 * ((d : ℝ) + 2) * Cg * growthExponent d p * γ) := by ring
    _ ≤ (((m : ℝ) - n - 2) / h) * (2 * ((d : ℝ) + 2) * Cg * growthExponent d p * γ) :=
      mul_le_mul_of_nonneg_right htimes (by positivity)
    _ ≤ (((m : ℝ) - n - 2) / h) * (C * growthExponent d p * γ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlast hA)
        hγ.le) (div_nonneg hmk hpos'.le)
    _ = _ := by ring
  have hfirst' := mul_le_mul_of_nonneg_right hfirst (show 0 ≤ p * Real.sqrt γ by positivity)
  have h := hg k hk
  refine ⟨h.1, h.2.1, ?_⟩
  change |Real.log (x k).toReal - A * ((g k : ℝ) - n - 2)| ≤ _
  change |Real.log (x a).toReal - A * ((g a : ℝ) - n - 2)| ≤ _ at hstart
  dsimp only [v] at hsum
  obtain ⟨hl, hu⟩ := abs_le.mp (hsum.trans hsum')
  obtain ⟨hl', hu'⟩ := abs_le.mp hstart
  obtain ⟨hl'', hu''⟩ := abs_le.mp hbd'
  exact abs_le.mpr ⟨by linarith only [hl, hl', hl'', hfirst'], by linarith only [hu, hu', hu'', hfirst']⟩

include hd hcstar startup band_row tilt_stability fresh_multiplier in
/-- Lemma 9.1.
The growth bound holds at every scale for either observation, uniformly in the offset. -/
theorem inc_induction_from_frozen_of_inputs :
    ∃ C₀ : ℝ, 256 ≤ C₀ ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ m : ℤ, n + 2 ≤ m → ∀ k : Fin d → ℤ,
      let S := observationMoment M n e' obs p m k
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (m - n - 2)| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2) := by
  obtain ⟨J, hJ, hsum⟩ := growth_sum_from_frozen_of_inputs d hd cstar hcstar startup band_row tilt_stability fresh_multiplier
  obtain ⟨B, hB, hsum⟩ := hsum J le_rfl
  obtain ⟨B', hB', hbase⟩ := startup_ladder_from_startup_of_inputs d cstar startup J hd hJ hcstar
  let C₀ := max B B'
  have hBpos : 0 < B := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB)
  have hB'pos : 0 < B' := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB')
  have hC₀ : 256 ≤ C₀ := (le_max_left _ _).trans (hB.trans (le_max_left _ _))
  have hC₀pos : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le hC₀
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C, δ, hC, hδ, _, hsum⟩ := hsum lam hlam
  obtain ⟨C', δ', hC', hδ', _, hbase⟩ := hbase lam hlam
  let Cp := max C C'
  refine ⟨Cp, min (min δ δ') C₀⁻¹, hC.trans (le_max_left _ _),
    lt_min (lt_min hδ hδ') (inv_pos.mpr hC₀pos), min_le_right _ _, ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n hρ e' he' obs m hm k S
  have hγone : γ < 1 := hγmax.trans_lt (lt_of_le_of_lt (min_le_right _ _)
    (inv_lt_one_of_one_lt₀ (by linarith)))
  let h := blockLength γ
  have hh : 0 < h := Int.ceil_pos.mpr (mul_pos (by norm_num)
    (abs_pos.mpr (Real.logb_neg (by norm_num) hγ hγone).ne))
  let a := m - n - 2
  let g₀ := n + 2 + a % h
  let i := (a / h).toNat
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hmod := Int.emod_nonneg a hh.ne'
  have hmod' := Int.emod_lt_of_pos a hh
  have hg₀ : n + 2 ≤ g₀ := by dsimp [g₀]; omega
  have hg₁ : g₀ ≤ n + h + 1 := by dsimp [g₀]; omega
  have hi : (i : ℤ) = a / h := Int.toNat_of_nonneg (Int.ediv_nonneg ha hh.le)
  have hscale : ladderScale g₀ h i = m := by
    dsimp only [ladderScale, g₀]
    rw [hi, add_assoc, Int.emod_add_ediv_mul]
    dsimp [a]
    ring
  have hp₀ : 0 ≤ p := by linarith
  have hhh : 0 < (h : ℝ) := Int.cast_pos.mpr hh
  have hγh : 0 < γ * h := mul_pos hγ hhh
  have horder : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hsq : (p * Real.sqrt (γ * h)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγh.le, one_pow, ← mul_assoc]
      exact hr.trans (inv_le_one_of_one_le₀ (by linarith))
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hγh)).mpr (le_of_sq_le_sq hsq (by norm_num))
  have hcenter := (observationMoment_eq_at_lattice_center M hM hR n m hm p hp horder e' he' obs k).1
  change observationMoment M n e' obs p m k = _ at hcenter
  dsimp only [S]
  rw [hcenter]
  have hnon : 0 ≤ growthExponent d p * γ * ((m : ℝ) - n - 2) := by
    have hnonZ : 0 ≤ m - n - 2 := ha
    have hmn : 0 ≤ (m : ℝ) - n - 2 := by exact_mod_cast hnonZ
    unfold growthExponent
    positivity
  by_cases hi' : 3 * J ≤ i
  · have hs := hsum γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_left _ _))) M hM hR
      p hp (hr.trans (inv_anti₀ hBpos (le_max_left _ _))) n hρ e' he' obs g₀ hg₀ hg₁ i hi'
    dsimp only at hs
    rw [hscale] at hs
    refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
    have hleft := mul_le_mul_of_nonneg_right (le_max_left C C') (show 0 ≤ p * Real.sqrt γ by positivity)
    have hright := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left C C') hhh.le) hnon
    dsimp only [Cp]
    nlinarith only [hleft, hright]
  · have hs := hbase γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_right _ _))) p hp
      (hr.trans (inv_anti₀ hB'pos (le_max_right _ _))) M hM hR n hρ e' he' obs g₀ hg₀ hg₁ i (by omega)
    dsimp only at hs
    rw [hscale] at hs
    refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
    have hleft := mul_le_mul_of_nonneg_right (le_max_right C C') (show 0 ≤ p * Real.sqrt γ by positivity)
    have hright := mul_nonneg (show 0 ≤ Cp / (h : ℝ) by positivity) hnon
    dsimp only [Cp] at *
    nlinarith only [hleft, hright]


end

end AZCondensed.Induction
