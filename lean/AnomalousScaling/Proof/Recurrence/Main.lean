module

public import AnomalousScaling.Model.Block.Means
public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.BlockExpansion
import AnomalousScaling.Proof.Recurrence.FamilyRange
import AnomalousScaling.Proof.Recurrence.FreshBlock
import AnomalousScaling.Proof.Recurrence.LinearBlock
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Weighted.Sigma.Independence

/-!
# Proposition 4.1 from the Section 3 inputs

The hypotheses are the statements of the results of Section 3. The Haar identity and clock estimates
are used as proved theorems.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

/-- The recurrence of Proposition 4.1, conditional on the Section 3 statements. -/
theorem recurrence_of_inputs
    (h_fresh_field : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      (∀ (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D),
        Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
        Measure.map (fun ω ↦ -freshMatrix M x l g D hD ω) M.P.toMeasure =
          Measure.map (freshMatrix M x l g D hD) M.P.toMeasure ∧
        SubGaussian.psi2Norm (fun ω ↦ Book.Ch02.matrixOperatorNorm (freshMatrix M x l g D hD ω))
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * g))) ∧
      ∀ (y : Vec d) (s : ℝ), 0 < s → s ≤ (3 : ℝ) ^ (l - g) → sideCube y s ⊆ cube x (l - 2) →
      ∀ hQ : MeasurableSet (sideCube y s) ∧ sideCube y s ⊆ cube x l ∧ 0 < volume (sideCube y s),
        (∀ i₁ i₂ i₃ i₄ : Fin d, |∫ ω, freshMatrix M x l g _ hQ ω i₁ i₂ *
            freshMatrix M x l g _ hQ ω i₃ i₄ ∂M.P.toMeasure -
          tau M.nu γ cstar (l - g) g * freshC d i₁ i₂ i₃ i₄| ≤ C * γ) ∧
        ∀ ζ : Vec d, |∫ ω, Book.Ch02.vecNorm (matVecMul (matTranspose
            (1 + freshMatrix M x l g _ hQ ω)) ζ) ^ p ∂M.P.toMeasure -
          Real.exp (growthExponent d p * tau M.nu γ cstar (l - g) g) * Book.Ch02.vecNorm ζ ^ p| ≤
          C * p ^ 2 * γ * Book.Ch02.vecNorm ζ ^ p)
    (h_inner_smallest_scale : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    (∀ M : ABKModel d, haveI := neZero_of_model M
      ∀ (l : ℤ) (ν : ℝ) (hν : 0 < ν), Integrable (fun ω ↦ innerMatrix hν l 0 ω) M.P.toMeasure ∧
        ∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure =
          (1 + meanInnerFactor M ⟨ν * (3 : ℝ) ^ (-(M.gamma * l)), mul_pos hν (by positivity)⟩) •
            (1 : Mat d)) ∧
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ((∀ t, |meanInnerFactor M t| ≤ C * Real.sqrt γ) ∧
      ∀ l : ℤ, (∀ᵐ ω ∂M.P.toMeasure,
          Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1) ≤ C) ∧
        ∀ q : ℝ, 1 ≤ q → eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
          (innerMatrix M.nu_pos l 0 ω - 1)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      (∀ l : ℤ, n + 2 ≤ l → ∀ p : ℝ, 2 ≤ p →
        0 < 1 + betaAt M l ∧ (3 / 4 : ℝ) ^ p ≤ (1 + betaAt M l) ^ p ∧
        ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤ structureFunction M n e e' p l) ∧
      ∀ p : ℝ, 2 ≤ p → p ≤ γ ^ (-(1 / 2 : ℝ)) →
        0 < structureFunction M n e e' p (n + 2) ∧ structureFunction M n e e' p (n + 2) < ⊤ ∧
        |Real.log (structureFunction M n e e' p (n + 2)).toReal| ≤ C * p * Real.sqrt γ)
    (h_block_independence : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      haveI := neZero_of_model M
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
        L = residueScale n (blockLength κ M.gamma) r (b - 1) →
        L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        Measurable[sigmaIoc M L m] (blockFresh M hs i) ∧
        Measurable[sigmaIoc M L' m] (laggedFactor M hs i) ∧
        Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
          (fun ω (y : {y : Fin d → ℤ // y - i.1.1 ∈ cellIndex d n (L - 2)}) ↦
            cellMatrix M.nu_pos (by omega : n + 2 ≤ L) y.2 ω) ∧
        Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
          (fun ω (y : pairCells d n L' i.1) ↦ grandCell M hs y ω) ∧
        Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance) (sigmaLE M L Set.univ)
          M.P.toMeasure ∧
        Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance) (sigmaLE M L' Set.univ)
          M.P.toMeasure) ∧
    ∃ c₀ γ₀ A₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 ∧ 1 ≤ A₁ ∧ 1 ≤ C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ p' : ℝ, 1 ≤ p' → p' ^ 2 * γ * (j + 1) * blockLength κ γ ≤ c₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L' < k → k ≤ m →
      ∫ ω, laggedFactor M hs i ω ∂M.P.toMeasure = 1 ∧
      AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4
          M.P.toMeasure ^ 2 ≤ ENNReal.ofReal (C * γ * (j + 1) * blockLength κ γ) ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt γ) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p' *
          (Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1) +
            Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω) +
            Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤
        ENNReal.ofReal A₁)
    (h_second_order : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ q : ℝ, 2 ≤ q → q ≤ p →
        ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
          Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ (p - q) *
            (Book.Ch02.vecNorm (obsRemV M hs e' y ω) +
              Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) *
                Book.Ch02.vecNorm (obsGrand M hs e' y ω)) ^ q) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p L') ∧
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦ Book.Ch02.vecNorm (obsRemW M hs e' y ω) ^ p)
          ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * p * γ) ^ p) * structureFunction M n e e' p L')
    (h_coarse_slope_mean : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure =
        meanSlope M hs • (1 : Mat d) ∧
      |meanSlope M hs| ≤ ⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ∧
      (⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) ≤
        C * γ * blockLength κ γ ^ 4 ∧
      |(1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L| ≤ C * γ)
    (h_one_shell_changes : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    (∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
        L = residueScale n (blockLength κ M.gamma) r (b - 1) →
        L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
        eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (condSlope M hs i ω)) 2
          M.P.toMeasure.completion ≤ ENNReal.ofReal (C * γ * blockLength κ γ ^ 4)) ∧
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * γ) * structureFunction M n e e' p L')
    (h_local_stability : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
    ∃ X : (ℤ → ShellField d) → Mat d, Measurable[farSigma M i] X ∧
      Integrable X M.P.toMeasure.completion ∧
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (condSlope M hs i ω - X ω))
          ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * p * γ) * structureFunction M n e e' p L')
    (h_coarse_slope_decoupling : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
      (Φ : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Mat d → Mat d),
      (∀ i y A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ i y ω A) →
      (∀ i y, ∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        Book.Ch02.matrixOperatorNorm (Φ i y ω A) ≤
          Real.exp ((p - 1) * Book.Ch02.matrixOperatorNorm (A - 1)) *
            ((structureFunction M n e e' p L').toReal + Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p) ∧
        Book.Ch02.matrixOperatorNorm (Φ i y ω A - Φ i y ω A') ≤
          p * Real.exp ((p - 2) * (Book.Ch02.matrixOperatorNorm (A - 1) +
              Book.Ch02.matrixOperatorNorm (A - A'))) * Book.Ch02.matrixOperatorNorm (A - A') *
            ((structureFunction M n e e' p L').toReal + Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) →
      Integrable (fun ω ↦ pairCellAvg fun i y ↦ matInner (Φ i y ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure ∧
      |∫ ω, pairCellAvg (fun i y ↦ matInner (Φ i y ω (laggedFactor M hs i ω))
          (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) ∂M.P.toMeasure| ≤
        C * p * γ * (structureFunction M n e e' p L').toReal)
    : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      structureFunction M n e e' p m < ⊤ ∧
      |(structureFunction M n e e' p m).toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) *
            (structureFunction M n e e' p L).toReal -
          p * meanSlope M hs * (structureFunction M n e e' p L').toReal| ≤
        C * p ^ 2 * γ * (structureFunction M n e e' p L).toReal := by
  classical
  intro d hd cstar hcstar κ hκ
  obtain ⟨Jf, HF⟩ := h_fresh_field d hd cstar hcstar κ hκ
  obtain ⟨Ji, HI⟩ := h_block_independence d hd cstar hcstar κ hκ
  obtain ⟨Js, HS⟩ := h_second_order d hd cstar hcstar κ hκ
  obtain ⟨Jm, HM⟩ := h_coarse_slope_mean d hd cstar hcstar κ hκ
  obtain ⟨Jo, HO⟩ := h_one_shell_changes d hd cstar hcstar κ hκ
  obtain ⟨Jl, HL⟩ := h_local_stability d hd cstar hcstar κ hκ
  obtain ⟨Jd, HD⟩ := h_coarse_slope_decoupling d hd cstar hcstar κ hκ
  let J₁ := max Jf (max Ji (max Js (max Jm (max Jo (max Jl Jd)))))
  refine ⟨J₁, ?_⟩
  intro J j J₀ hJ hj hJ₀
  rcases (show Jf ≤ J ∧ Ji ≤ J ∧ Js ≤ J ∧ Jm ≤ J ∧ Jo ≤ J ∧ Jl ≤ J ∧ Jd ≤ J by
    simpa only [J₁, max_le_iff] using hJ) with ⟨hJf, hJi, hJs, hJm, hJo, hJl, hJd⟩
  obtain ⟨Cf, cf, hCf, hcf, hcf1, HF⟩ := HF J j J₀ hJf hj hJ₀
  obtain ⟨HI, cb, γb, A, B, hcb, _, hγb, _, hA, hB, HB⟩ := HI J j J₀ hJi hj hJ₀
  obtain ⟨Cs, cs, hCs, hcs, _, HS⟩ := HS J j J₀ hJs hj hJ₀
  obtain ⟨Cm, γm, hγm, HM⟩ := HM J j J₀ hJm hj hJ₀
  obtain ⟨⟨_, γo', hγo', _⟩, _, co, _, hco, _, HO⟩ := HO J j J₀ hJo hj hJ₀
  obtain ⟨_, cl, _, hcl, _, HL⟩ := HL J j J₀ hJl hj hJ₀
  obtain ⟨Cd, cd, hCd, hcd, _, HD⟩ := HD J j J₀ hJd hj hJ₀
  obtain ⟨γi, _, hγi, _, _, _⟩ := (h_inner_smallest_scale d hd cstar hcstar).2
  obtain ⟨C, cr, hC, hcr, hcr1, HR⟩ := recurrence_of_family_in_range hcstar hκ.1 hJ₀ hCf hcf hcf1 HF
    HI hcb hγb hA hB HB hγm HM hCs (zero_le_one.trans hCd)
  let c₀ := min cr (min cs (min cd (min co cl)))
  have hc₀ : 0 < c₀ := by simp only [c₀, lt_min_iff, hcr, hcs, hcd, hco, hcl, and_self]
  refine ⟨C, c₀, hC, hc₀, (min_le_left _ _).trans hcr1, ?_⟩
  intro c hc hcc
  rcases (show c ≤ cr ∧ c ≤ cs ∧ c ≤ cd ∧ c ≤ co ∧ c ≤ cl by
    simpa only [c₀, le_min_iff] using hcc) with ⟨hcr', hcs', hcd', hco', hcl'⟩
  obtain ⟨γr, hγr, hγrmax, HR⟩ := HR c hc hcr'
  obtain ⟨γs, hγs, _, HS⟩ := HS c hc hcs'
  obtain ⟨γd, hγd, _, HD⟩ := HD c hc hcd'
  obtain ⟨γo, hγo, _, _⟩ := HO c hc hco'
  obtain ⟨γl, hγl, _, _⟩ := HL c hc hcl'
  let γ₀ := min γr (min γs (min γd (min γi (min γo' (min γo γl)))))
  have hγ₀ : 0 < γ₀ := by simp only [γ₀, lt_min_iff, hγr, hγs, hγd, hγi, hγo', hγo, hγl, and_self]
  have hγmax₀ : γ₀ ≤ 1 / 256 := (min_le_left _ _).trans hγrmax
  refine ⟨γ₀, hγ₀, hγmax₀, ?_⟩
  rintro γ p ⟨hγ, hγle, hp, hpRange⟩
  have hγmax := hγle.trans hγmax₀
  rcases (show γ ≤ γr ∧ γ ≤ γs ∧ γ ≤ γd ∧ γ ≤ γi ∧ γ ≤ γo' ∧ γ ≤ γo ∧ γ ≤ γl by
    simpa only [γ₀, le_min_iff] using hγle) with ⟨hγr', hγs', hγd', _, _, _, _⟩
  have hsRange : (γ, p) ∈ admissibleRange κ c γs := ⟨hγ, hγs', hp, hpRange⟩
  have hdRange : (γ, p) ∈ admissibleRange κ c γd := ⟨hγ, hγd', hp, hpRange⟩
  intro M hM hR n e e' he he' r b hb hAM m L L' hm hL hL' hs
  let : NeZero d := neZero_of_model M
  obtain ⟨hSchild, hSgrand, hAMbound⟩ :=
    recurrence_almostMonotone_bounds M r (by omega : j + 1 ≤ b) hAM hL hL'
  let I := pairIndex d n L' L m
  have hInd := HI γ hγ hγmax M hM hR n r b hb m L L' hm hL hL' hs
  have hiX := fun i : I ↦ (hInd i).2.2.2.1
  have hSecond := HS γ p hsRange M hM hR n e e' he he' r b hb hAM m L L' hm hL hL' hs
  let Φ (i : I) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) (A : Mat d) :=
    recurrenceTest p (obsGrand M hs e' y ω) A
  have hΦm (i : I) (y : pairCells d n L' i.1) (A : Mat d) :
      Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] (fun ω ↦ Φ i y ω A) :=
    (continuous_recurrenceTest hp).measurable.comp
      ((recurrence_measurable_obsGrand M hs e' i (hiX i) y).prodMk measurable_const)
  have hDec := HD γ p hdRange M hM hR n e e' he he' r b hb hAM m L L' hm hL hL' hs Φ hΦm
    (fun i y ↦ ae_of_all _ fun ω A A' ↦
      recurrence_linear_test_bounds hp (obsGrand M hs e' y ω) ENNReal.toReal_nonneg A A')
  have hG (i : I) := recurrence_grand_moments M ⟨hγ, hγmax⟩ hcstar hM hR he he' hp hs hSgrand i
  have hchild := recurrence_child_moments M ⟨hγ, hγmax⟩ hcstar hM hR he he' hp hs hSchild
  have hc (i : I) (y : pairCells d n L' i.1) :
      Measurable[sigmaLE M L Set.univ] (obsChild M hs e' y) :=
    (recurrence_measurable_obsChild M hs e' i (hInd i).2.2.1 y).mono
      (Weighted.wtSigmaLE_mono M le_rfl (Set.subset_univ _)) le_rfl
  exact HR γ p ⟨hγ, hγr', hp, hpRange⟩ M hM hR n r b hb m L L' hm hL hL' hs
    (fun _ y ↦ obsGrand M hs e' y) (fun _ y ↦ obsChild M hs e' y)
    (fun _ y ω ↦ matVecMul (matTranspose (parentCell M hs y ω)) e') (fun _ y ↦ obsRemV M hs e' y)
    (fun _ y ↦ obsRemW M hs e' y) (recurrence_child_eq_grand_add M hs e')
    (recurrence_parent_eq_child_add M hs e')
    (fun i y ↦ recurrence_measurable_obsGrand M hs e' i (hiX i) y) hc
    (fun _ y ↦ recurrence_aemeasurable_transposeMul
      (recurrence_measurable_parentCell M hs y).aemeasurable aemeasurable_const)
    hSgrand hAMbound (fun i ↦ (hG i).1) (fun i ↦ (hG i).2)
    (recurrence_grand_linear_test M ⟨hγ, hγmax⟩ hcstar hM hR he he' hp hs hSgrand)
    hchild.1 hchild.2 (recurrence_parent_moment M ⟨hγ, hγmax⟩ hcstar hM hR he he' hp hs)
    hSecond.1 hSecond.2 hDec.1 hDec.2

end AnomalousScaling.Proof
