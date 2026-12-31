module

public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.normalizedSize
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import AZCondensed.TwoLevel.Comparison.Chain
public import AZCondensed.TwoLevel.Comparison.ResidualData
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.TwoLevel.Comparison.Top
import AZCondensed.TwoLevel.Comparison.Residual
import AZCondensed.TwoLevel.Comparison.Moments
import AZCondensed.TwoLevel.Comparison.Range
import AZCondensed.TwoLevel.Comparison.Summation
import AZCondensed.TwoLevel.Comparison.Measurable
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # The two-level comparison bound in each direction and in operator norm -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (continuous_vecNorm)
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.TwoLevel

variable (d : ℕ) (hd : 2 ≤ d) (J₀ : ℕ) (hJ₀ : 64 ≤ J₀)

variable (fresh_moments : ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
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

variable (fresh_sum : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη Cζ : ℝ), 1 ≤ A → 1 ≤ Cη → 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L] ζ → (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (z x : Vec d) (m j : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      ((x ∈ cube z (m - 2) ∧ L ≤ j ∧ j < m) ∨ (x = z ∧ j = m)) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    let w := fun ω y ↦ harmonicCubeFun M z m ω (η ω) y -
      freshSolutionFun M z m (m - L).toNat ω ξ y - vecDot (η ω - ξ) y
    let Y := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j) (w ω))
    AEMeasurable Y μ ∧
    (∫⁻ ω, ENNReal.ofReal (ζ ω) * (Y ω) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
        C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)))

variable (local_sigma : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ k k' : ℤ, 0 ≤ k' - k → k' - k ≤ 3 * (J : ℤ) * blockLength γ →
      sigmaBar M k / 2 ≤ sigmaBar M k' ∧ sigmaBar M k' ≤ 4 * sigmaBar M k ∧
      ((sigmaBar M k)⁻¹ + (sigmaBar M k')⁻¹) * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
        8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)

variable (forced_energy : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z x : Vec d) (m j : ℤ), x ∈ cube z (m - 2) →
    3 ≤ m - j → ((m - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ (U : (ℤ → ShellField d) → H1Function (cube z m)) (g : (ℤ → ShellField d) → VectorL2 (cube z m)),
    (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (U ω) (g ω)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j)) *
        (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x j) (U ω).grad)) ^ (4 * q / 3)
          ∂M.P.toMeasure) ^ (3 / (4 * q)) ≤
      ENNReal.ofReal C *
        (∫⁻ ω, (normalizedSize M m (cube z m) (U ω) (g ω)) ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)))

variable (local_drift : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c →
    ∀ (_hML : blockLength γ ≤ m - L₁) (_hLc : (J : ℤ) * blockLength γ ≤ L₁ - c),
    m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ (_hz : z ∈ cube 0 (m - 2)), z' - z ∈ cube 0 (L₁ - 2) →
    ∀ (_hS : cube z L₁ ⊆ cube 0 m) (_hD : cube z' c ⊆ cube z L₁),
    ∀ (ξ : Vec d) (q : ℝ), 1 ≤ q → q ≤ A * p →
      (∫⁻ ω,
        let u := harmonicCubeFun M 0 m ω ξ
        let w_pc := twoLevelDifference M m L₁ z ω ξ
        let g_b : Vec d → Vec d := fun x ↦
          (u x - volumeAverage (cube z L₁) u) •
            DivergenceFormProcess.Decay.skewFieldDiv
              (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x
        (ENNReal.ofReal (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled
          L₁ (cube z L₁) w_pc) + sizeDelta M L₁ (cube z L₁) g_b) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ)))

variable (local_shell_difference : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη Cζ : ℝ), 1 ≤ A → 1 ≤ Cη → 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L] ζ → (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (x : Vec d) (i : ℤ) (z : Fin 2 → Vec d) (m : Fin 2 → ℤ),
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      (∀ a, 1 ≤ m a - L ∧ m a - L ≤ 3 * (J : ℤ) * blockLength γ) →
      (∀ a, L < i ∧ i ≤ m a ∧ x ∈ cube (z a) (m a - 2)) →
    ∀ (hsub : ∀ a, cube x i ⊆ cube (z a) (m a)),
    ∀ (η : Fin 2 → (ℤ → ShellField d) → Vec d), (∀ a, AEMeasurable (η a) M.P.toMeasure) →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∀ a, eLpNorm (fun ω ↦ vecNorm (η a ω - ξ)) (ENNReal.ofReal (32 * t)) M.P.toMeasure ≤
      ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ))) →
    haveI := neZero_of_model M
    let hU : IsOpen (cube x i) := (Model.cube_isDomain x i).1
    let w := fun a ω ↦ (freshComparisonH1 M (z a) (m a) L ω (η a ω) ξ).restrict hU (hsub a)
    let R := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube x i)
      (cubeHarmonicCorrection x i (w 0 ω - w 1 ω)))
    let G := fun ω ↦ harmonicCubeGrad M (z 0) (m 0) ω (η 0 ω) -
      harmonicCubeGrad M (z 1) (m 1) ω (η 1 ω)
    AEMeasurable R μ ∧
      (∫⁻ ω, ENNReal.ofReal (ζ ω) * R ω ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / J) + Real.sqrt γ)) *
          (ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
            (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x i) (G ω))) ^ (4 * t)
              ∂M.P.toMeasure) ^ (1 / (4 * t))) +
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)))

variable (nested_chain :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b →
    ∀ (R : ℤ → Matrix.orthogonalGroup (Fin d) ℝ) (z : ℤ → Vec d),
    (∀ j ∈ Finset.Ioc a b, rotCube (R (j - 1)).1 (z (j - 1)) (j - 1) ⊆ rotCube (R j).1 (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ rotCube (R (j - 1)).1 (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (rotCube (R j).1 (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (rotCube (R b).1 (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (rotCube (R j).1 (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (rotCube (R j).1 (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (rotCube (R j).1 (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (rotCube (R a).1 (z a) a) u ≤
      C * oscillationScaled b (rotCube (R b).1 (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (rotCube (R a).1 (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (rotCube (R b).1 (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j)

include hd hJ₀ fresh_moments fresh_sum local_sigma forced_energy local_drift local_shell_difference nested_chain in
/-- Proposition 7.3 (directional). The tilted moment of the directional slope error is bounded by
the top defect and the sum of the residual moments. -/
theorem twoLevel_directional_of_inputs :
    ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    let μ := M.P.toMeasure.completion
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    AEMeasurable (fun ω ↦ matVecMul (D ω) ξ) M.P.toMeasure ∧
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) * (ENNReal.ofReal (vecNorm (matVecMul (D ω) ξ))) ^ q ∂μ) ^
        (1 / q) ≤ ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro J hJ cstar hcstar
  have hJ' : 64 ≤ J := hJ₀.trans hJ
  obtain ⟨B, hB, Hchain⟩ := twoLevel_slope_chain_of_inputs d nested_chain
  obtain ⟨S, hSpos, Hsum⟩ := twoLevel_residual_budget_sum J (by omega)
  obtain ⟨Cₐ, hCₐ, _, δₐ, _, hδₐ, _, Hₐ⟩ :=
    twoLevel_admissibility_of_inputs (d := d) J hJ' cstar hcstar (fresh_moments cstar hcstar)
  obtain ⟨Ct, hCt, Ht⟩ :=
    twoLevel_top_defect_of_inputs (d := d) J hJ' cstar hcstar
      (fresh_moments cstar hcstar) (fresh_sum J hJ cstar hcstar)
  obtain ⟨Cr, hCr, Hr⟩ :=
    twoLevel_residual_moment_of_inputs d J hJ' cstar hcstar (fresh_moments cstar hcstar)
      (local_sigma J hJ cstar hcstar) (forced_energy J hJ cstar hcstar)
      (local_drift J hJ cstar hcstar) (local_shell_difference J hJ cstar hcstar)
  obtain ⟨δ, hδ, Hδ⟩ := exists_twoLevel_scale_bounds J (by omega)
  let C₀ := max Cₐ (max Ct Cr)
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hCₐ.trans (le_max_left ..)
  have hpos : 0 < max 256 (3 * (J : ℝ)) := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hca : C₀⁻¹ ≤ Cₐ⁻¹ := inv_anti₀ (hpos.trans_le hCₐ) (le_max_left ..)
  have hct : C₀⁻¹ ≤ Ct⁻¹ := inv_anti₀ (hpos.trans_le hCt)
    ((le_max_left ..).trans (le_max_right ..))
  have hcr : C₀⁻¹ ≤ Cr⁻¹ := inv_anti₀ (hpos.trans_le hCr)
    ((le_max_right ..).trans (le_max_right ..))
  refine ⟨C₀, hC₀, ?_⟩
  intro Cζ hCζ
  obtain ⟨T, δt, hT, hδt, _, Ht⟩ := Ht Cζ hCζ
  obtain ⟨R, δr, hR, hδr, _, Hr⟩ := Hr Cζ hCζ
  let δ₀ := min δₐ (min (min δt δr) (min δ (1 / 4)))
  let C := 1 + B * (T + R * S)
  refine ⟨C, min δ₀ C₀⁻¹, le_add_of_nonneg_right (by positivity),
    lt_min (lt_min hδₐ (lt_min (lt_min hδt hδr) (lt_min hδ (by norm_num))))
      (inv_pos.mpr (hpos.trans_le hC₀)), min_le_right .., ?_⟩
  intro γ hγ hγmax p hp hpγ M hs hr n m L c hc hmL hLc hmc k hk k' hk' z z' μ D ξ hξ
  have hγ' : γ ≤ δ₀ := hγmax.trans (min_le_left ..)
  have hγa : γ ≤ δₐ := hγ'.trans (min_le_left ..)
  have hγtr : γ ≤ min δt δr := hγ'.trans ((min_le_right ..).trans (min_le_left ..))
  have hγδ : γ ≤ min δ (1 / 4) := hγ'.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨hh, _, hsmall, _⟩ := Hδ γ hγ hγδ p hp
    (hpγ.trans (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 256).trans
      ((le_max_left ..).trans hC₀))))
  obtain ⟨hη, _, _, _, _, _, _, _, _, hx, hz, hsub⟩ :=
    Hₐ γ hγ hγa p hp (hpγ.trans hca) M hs hr n m L c hc hmL hLc hmc k hk k' hk' ξ hξ
  have hcL : c ≤ L - 3 := by
    have := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ J by exact_mod_cast (show 3 ≤ J by omega))
      (show 0 ≤ blockLength γ by omega)
    omega
  refine ⟨twoLevel_direction_aemeasurable M m L c z z' hz (hsub c le_rfl hcL) ξ hη.aemeasurable, ?_⟩
  intro ζ hζ hζm hζ₁ hζ₂ q hq hqt
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let Z := fun (ω : Ω) ↦ ENNReal.ofReal (ζ ω)
  have hZ : AEMeasurable Z μ := by
    apply Measurable.aemeasurable
    apply Measurable.ennreal_ofReal
    refine hζm.mono (sup_le ?_ ?_) le_rfl
    · exact fun E hE ↦ (Cutoff.shellIndexSigma_le_borel _ E hE).nullMeasurableSet
    · exact MeasurableSpace.generateFrom_le fun E hE ↦ NullMeasurableSet.of_null hE
  have hZf : ∀ᵐ ω ∂μ, Z ω < ⊤ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let I := Finset.Ioc c (L - 3)
  let U := fun (ω : Ω) ↦ twoLevelResidualH1 M m L c z hz ω ξ
  let F := fun (ω : Ω) ↦ ENNReal.ofReal (vecNorm (matVecMul (D ω) ξ))
  let G := fun (ω : Ω) ↦ ENNReal.ofReal (oscillationScaled L (cube z L) (U ω).toFun)
  let hnest (i : ℤ) (hi : i ∈ I) := hsub i (Finset.mem_Ioc.1 hi).1.le (Finset.mem_Ioc.1 hi).2
  let r (i : I) := fun (ω : Ω) ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℤ)) * normalizedL2On (cube z' i)
    (cubeHarmonicCorrection z' i ((U ω).restrict
      (show IsOpen (cube z' i) from (Model.cube_isDomain z' i).1) (hnest i i.2))))
  let G₀ := fun (ω : ℤ → ShellField d) ↦ ENNReal.ofReal (oscillationScaled L (cube z L)
    (twoLevelDifference M m L z ω ξ - twoLevelFreshDifference M m L c z ω ξ))
  have hG_eq (ω : Ω) : G ω = G₀ ω := congrArg
    (fun f ↦ ENNReal.ofReal (oscillationScaled L (cube z L) f))
    (twoLevelResidualH1_toFun M m L c z hz ω ξ)
  have hGₘ : AEMeasurable G μ := by
    have hm : @Measurable Ω ℝ≥0∞ _ _ G₀ :=
      (twoLevel_oscillation_aemeasurable M m L c z hz ξ hη.aemeasurable).ennreal_ofReal.nullMeasurable.measurable'
    exact hm.aemeasurable.congr (ae_of_all _ fun ω ↦ (hG_eq ω).symm)
  have hG : (∫⁻ ω, Z ω * G ω ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (T * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (p * q)) := by
    have h := Ht γ hγ (hγtr.trans (min_le_left ..)) p hp (hpγ.trans hct) M hs hr n m L c hc hmL hLc hmc
      k hk k' hk' ζ hζ hζm hζ₁ hζ₂ q hq hqt ξ hξ
    refine le_trans (le_of_eq ?_) h
    congr 1
    exact lintegral_congr fun ω ↦ congrArg (fun t ↦ Z ω * t ^ q) (hG_eq ω)
  let budget (i : ℤ) :=
    p * γ * ((3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J) + Real.sqrt γ) +
      (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (p * q)
  have hRes (i : I) : AEMeasurable (r i) μ ∧
      (∫⁻ ω, Z ω * (r i ω) ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (R * budget i) := by
    obtain ⟨h₁, h₂⟩ := Hr γ hγ (hγtr.trans (min_le_right ..)) p hp (hpγ.trans hcr) M hs hr n m L c
      hc hmL hLc hmc k hk k' hk' hz ζ hζ hζm hζ₁ hζ₂ q hq hqt ξ hξ i
      (Finset.mem_Ioc.1 i.2).1 (Finset.mem_Ioc.1 i.2).2 (hnest i i.2)
    refine ⟨h₁, h₂.trans_eq ?_⟩
    congr 1
    dsimp [budget]
    ring
  have hbudget (i : I) : 0 ≤ budget i := by dsimp [budget]; positivity
  have hRsum : (∫⁻ ω, Z ω * (∑ i ∈ I.attach, r i ω) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (R * (S * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q)))) := by
    refine (weightedMoment_le_finset_sum (Ω := Ω) (μ := μ) hZ hZf hq I.attach r
      (fun i _ ↦ (hRes i).1) (fun _ ↦ le_rfl)).trans ?_
    have hlen : (((L - 3) - c : ℤ) : ℝ) ≤ 3 * (J : ℝ) * blockLength γ := by
      exact_mod_cast (show (L - 3) - c ≤ 3 * (J : ℤ) * blockLength γ by omega)
    have h := Hsum c (L - 3) (blockLength γ) p q γ
      (by exact_mod_cast (show 0 ≤ blockLength γ by omega)) (by linarith only [hp]) hγ.le hlen hsmall
    have hR' : 0 ≤ R := by linarith only [hR]
    calc
      _ ≤ ∑ i ∈ I.attach, ENNReal.ofReal (R * budget i) :=
        Finset.sum_le_sum fun i _ ↦ (hRes i).2
      _ = ENNReal.ofReal (R * ∑ i ∈ I.attach, budget i) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hR' (hbudget i)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hR')
        rw [Finset.sum_attach (s := I) (f := budget)]
        exact h
  let Y : Fin 2 → Ω → ℝ≥0∞ :=
    ![fun ω ↦ ENNReal.ofReal B * G ω, fun ω ↦ ENNReal.ofReal B * ∑ i ∈ I.attach, r i ω]
  have hY (i : Fin 2) : AEMeasurable (Y i) μ := by
    fin_cases i
    · exact aemeasurable_const.mul hGₘ
    · have hRₘ : AEMeasurable (fun ω : Ω ↦ ∑ j ∈ I.attach, r j ω) μ := by
        refine (Finset.aemeasurable_sum I.attach (fun j _ ↦ (hRes j).1)).congr (ae_of_all _ fun ω ↦ ?_)
        simp only [Finset.sum_apply]
      exact aemeasurable_const.mul hRₘ
  have hF (ω : ℤ → ShellField d) : F ω ≤ ∑ i : Fin 2, Y i ω := by
    have hpw := Hchain M m L c z z' hcL hx hz ω ξ
    rw [Fin.sum_univ_two]
    have hn : 0 ≤ oscillationScaled L (cube z L) (U ω).toFun := oscillationScaled_nonneg _ _ _
    change _ ≤ ENNReal.ofReal B * ENNReal.ofReal _ + ENNReal.ofReal B * ∑ i ∈ I.attach, r i ω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ show 0 ≤ (3 : ℝ) ^ (_ : ℤ) * normalizedL2On _ _ by
        exact mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)),
      ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul hB.le,
      ← ENNReal.ofReal_add (mul_nonneg hB.le hn) (by
        exact mul_nonneg hB.le (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)))]
    exact ENNReal.ofReal_le_ofReal hpw
  have hM := weightedMoment_le_finset_sum (Ω := Ω) (μ := μ) hZ hZf hq Finset.univ Y (fun i _ ↦ hY i) hF
  rw [Fin.sum_univ_two] at hM
  change _ ≤ (∫⁻ ω, Z ω * (ENNReal.ofReal B * G ω) ^ q ∂μ) ^ (1 / q) +
    (∫⁻ ω, Z ω * (ENNReal.ofReal B * ∑ i ∈ I.attach, r i ω) ^ q ∂μ) ^ (1 / q) at hM
  rw [weightedMoment_const_mul (Ω := Ω) (μ := μ) _ _ _ ENNReal.ofReal_ne_top (by linarith only [hq]),
    weightedMoment_const_mul (Ω := Ω) (μ := μ) _ _ _ ENNReal.ofReal_ne_top (by linarith only [hq])] at hM
  refine hM.trans ((add_le_add (mul_le_mul' le_rfl hG) (mul_le_mul' le_rfl hRsum)).trans ?_)
  rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he : T * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (p * q) ≤
      T * (γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) := by
    have h := mul_nonneg (show 0 ≤ T by linarith only [hT])
      (mul_nonneg hγ.le (show 0 ≤ p by linarith only [hp]))
    nlinarith only [h]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ B * (T * (γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q)))) +
        B * (R * (S * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q)))) :=
      add_le_add (mul_le_mul_of_nonneg_left he hB.le) le_rfl
    _ ≤ _ := by dsimp [C]; nlinarith only [show 0 ≤ γ * (p + (blockLength γ : ℝ) ^ 4 *
        Real.sqrt (p * q)) by positivity]

private theorem matrixOperatorNorm_le_sum_columns {n : ℕ} (A : Mat n) :
    matrixOperatorNorm A ≤ ∑ j : Fin n, vecNorm (matVecMul A (Pi.single j 1)) := by
  let v (j : Fin n) := vecNorm (matVecMul A (Pi.single j 1))
  have hmat (j : Fin n) : matVecMul A (Pi.single j 1) = fun i ↦ A i j :=
    Matrix.mulVec_single_one _ _
  have hv (j : Fin n) : v j ^ 2 = ∑ i : Fin n, A i j ^ 2 := by
    change vecNorm (matVecMul A (Pi.single j 1)) ^ 2 = _
    rw [vecNorm_sq_eq_vecNormSq, hmat]
    simp only [vecNormSq, vecDot, pow_two]
  have hsq : matrixFrobeniusNormSq A = ∑ j, v j ^ 2 := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := rfl
      _ = ∑ j : Fin n, ∑ i : Fin n, A i j ^ 2 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ (hv j).symm
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans ?_
  rw [matrixFrobeniusNorm, hsq]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ vecNorm_nonneg _)).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ vecNorm_nonneg _))

include hd hJ₀ fresh_moments fresh_sum local_sigma forced_energy local_drift local_shell_difference nested_chain in
/-- Proposition 7.3. For the nested cubes and tilt in the paper, the tilted operator-norm moment of
the difference between the two slope matrices satisfies the two-level bound. -/
theorem _root_.AZCondensed.two_level_of_inputs :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    let μ := M.P.toMeasure.completion
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    AEMeasurable D M.P.toMeasure ∧
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) := by
  classical
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ cstar hcstar
  obtain ⟨C₀, hC₀, H⟩ := twoLevel_directional_of_inputs d hd J₀ hJ₀ fresh_moments fresh_sum
    local_sigma forced_energy local_drift local_shell_difference nested_chain J hJ cstar hcstar
  refine ⟨C₀, hC₀, ?_⟩
  intro Cζ hCζ
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H Cζ hCζ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨(d : ℝ) * C, γ₀, one_le_mul_of_one_le_of_one_le hd' hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hpγ M hs hr n m L c hc hmL hLc hmc k hk k' hk' z z' μ D
  let e (j : Fin d) : Vec d := Pi.single j 1
  have he (j : Fin d) : vecNorm (e j) = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1
    rw [vecNorm_sq_eq_vecNormSq, one_pow]
    simp [e, vecNormSq, vecDot, Pi.single_apply, Finset.sum_ite_eq']
  have hcol (j : Fin d) := H γ hγ hγmax p hp hpγ M hs hr n m L c hc hmL hLc hmc k hk k' hk' (e j) (he j)
  constructor
  · refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
    have hm : AEMeasurable (fun ω ↦ matVecMul (D ω) (e j)) M.P.toMeasure := (hcol j).1
    have hc' (ω : ℤ → ShellField d) : matVecMul (D ω) (e j) = fun l ↦ D ω l j :=
      Matrix.mulVec_single_one _ _
    have hi : AEMeasurable (fun ω ↦ matVecMul (D ω) (e j) i) M.P.toMeasure :=
      (measurable_pi_apply i).comp_aemeasurable hm
    simpa only [hc'] using hi
  · intro ζ hζ hζm hζ₁ hζ₂ q hq hqt
    let Z := fun ω ↦ ENNReal.ofReal (ζ ω)
    have hZ : AEMeasurable Z μ := by
      apply Measurable.aemeasurable
      apply Measurable.ennreal_ofReal
      refine hζm.mono (sup_le ?_ ?_) le_rfl
      · exact fun E hE ↦ (Cutoff.shellIndexSigma_le_borel _ E hE).nullMeasurableSet
      · exact MeasurableSpace.generateFrom_le fun E hE ↦ NullMeasurableSet.of_null hE
    have hZf : ∀ᵐ ω ∂μ, Z ω < ⊤ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    let Y (j : Fin d) := fun ω ↦ ENNReal.ofReal (vecNorm (matVecMul (D ω) (e j)))
    have hY (j : Fin d) : AEMeasurable (Y j) μ :=
      ((continuous_vecNorm.measurable.comp_aemeasurable (hcol j).1).ennreal_ofReal.nullMeasurable).measurable'.aemeasurable
    have hpoint ω : ENNReal.ofReal (matrixOperatorNorm (D ω)) ≤ ∑ j : Fin d, Y j ω := by
      change _ ≤ ∑ j : Fin d, ENNReal.ofReal (vecNorm (matVecMul (D ω) (e j)))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ vecNorm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (matrixOperatorNorm_le_sum_columns (D ω))
    refine (weightedMoment_le_finset_sum (Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure) (μ := μ) hZ hZf hq Finset.univ Y
      (fun j _ ↦ hY j) hpoint).trans ?_
    let B := C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))
    have hb : 0 ≤ B := by positivity
    calc
      _ ≤ ∑ _j : Fin d, ENNReal.ofReal B := Finset.sum_le_sum fun j _ ↦ (hcol j).2 ζ hζ hζm hζ₁ hζ₂ q hq hqt
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hb), Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin]
        congr 1
        dsimp only [B]
        ring

end AZCondensed.TwoLevel
