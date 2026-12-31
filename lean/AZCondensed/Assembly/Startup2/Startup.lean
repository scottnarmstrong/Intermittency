module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AZCondensed.Assembly.Startup.Startup
import AZCondensed.Frozen.homogenization_inputs
import AZCondensed.Frozen.localized_regularity
import AZCondensed.Local.Chain.Comparison
import AZCondensed.Local.Chain.Energy
import AZCondensed.Local.FreshSum.Oscillation
import AZCondensed.Prelim.LocalCube.Parameters

/-! Startup from the weighted fresh-shell estimate at a scale-separated index. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

/-- Lemma 7.4, conditional on the fresh multiplier. Apply the startup estimate at a larger index
satisfying scale separation, then restrict the gap. -/
theorem startup_round2_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_multiplier : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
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
        C * (1 + lam) * p ^ 2 * γ * Book.Ch02.vecNorm (η ω) ^ p) :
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
            C * p * Real.sqrt γ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨K, _, hK, _⟩ := Prelim.exists_homogenization_scale_separation d
  let J' := max J K
  have hJJ' : J ≤ J' := le_max_left _ _
  have hKJ' : (K : ℝ) ≤ (J' : ℝ) := by
    exact_mod_cast (le_max_right J K)
  have hJ' := hJ.trans hJJ'
  have hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤
      (J' : ℝ) / (2 * Real.log 3) :=
    hK.trans (div_le_div_of_nonneg_right hKJ' (by positivity))
  have hfresh := Local.weighted_fresh_oscillation_uniform_le_of_inputs d J' cstar
    (Local.e_local_fresh_comparison d J' cstar hd hJ' hsep hcstar)
    (Local.e_local_energy_osc d J' cstar hd hJ' hcstar) hd hcstar hJ'
  obtain ⟨C₀, hC₀, H⟩ := startup_of_inputs d hd J' hJ' cstar hcstar
    AZCondensed.homogenization_inputs AZCondensed.localized_regularity fresh_multiplier hfresh
  have hJJreal : (J : ℝ) ≤ (J' : ℝ) := by exact_mod_cast hJJ'
  have hJJint : (J : ℤ) ≤ (J' : ℤ) := by exact_mod_cast hJJ'
  refine ⟨C₀, (max_le_max le_rfl (mul_le_mul_of_nonneg_left hJJreal (by norm_num))).trans hC₀, ?_⟩
  intro lam hlam
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀C₀, H⟩ := H lam hlam
  refine ⟨C, γ₀, hC, hγ₀, hγ₀C₀, ?_⟩
  intro γ hγ hγsmall p hp hpγ M hs hr n e' he' obs g hg
  have hblock : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hgap := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJJint (by norm_num : (0 : ℤ) ≤ 3)) hblock
  exact H γ hγ hγsmall p hp hpγ M hs hr n e' he' obs g (hg.trans hgap)

end AZCondensed.Assembly
