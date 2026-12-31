module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.resampledSlope
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# The statements of AZ Proposition 3.16 and Theorems 3.17 and 3.18, as propositions

Each definition below is the full statement of a theorem, so that it can be used as a hypothesis in a proof
which comes before the proof of that theorem. The theorems themselves are
`AnomalousScaling.one_shell_changes`, `AnomalousScaling.local_stability`,
`AnomalousScaling.coarse_slope_decoupling` and `AnomalousScaling.coarse_slope_decoupling_indep`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Interfaces

noncomputable section

/-- The statement of `AnomalousScaling.one_shell_changes` (AZ Proposition 3.16, one-shell changes of the
coarse slope), as a proposition. -/
def oneShellChangesStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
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
        ENNReal.ofReal (C * γ) * structureFunction M n e e' p L'

/-- The statement of `AnomalousScaling.local_stability` (AZ Theorem 3.17, local stability), as a
proposition. -/
def localStabilityStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
        ENNReal.ofReal (C * p * γ) * structureFunction M n e e' p L'

/-- The statement of `AnomalousScaling.coarse_slope_decoupling` (AZ Theorem 3.18, decoupling of the coarse
slope), as a proposition. -/
def coarseSlopeDecouplingStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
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
        C * p * γ * (structureFunction M n e e' p L').toReal

/-- The statement of `AnomalousScaling.coarse_slope_decoupling_indep` (AZ Theorem 3.18, decoupling of the
coarse slope, generalized: one test map per pair, which may depend on an independent random element), as a
proposition. -/
def coarseSlopeDecouplingIndepStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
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
      (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
      (Φ : pairIndex d n L' L m → (ℤ → ShellField d) × Ω' → Mat d → Mat d),
      (∀ i A, Measurable[(sigmaLE M L' (cube (latticePt n i.1.2) L')).prod ‹MeasurableSpace Ω'›]
        fun z ↦ Φ i z A) →
      (∀ i, ∀ᵐ z ∂M.P.toMeasure.prod μ', ∀ A A' : Mat d,
        Book.Ch02.matrixOperatorNorm (Φ i z A) ≤
          Real.exp ((p - 1) * Book.Ch02.matrixOperatorNorm (A - 1)) *
            ((structureFunction M n e e' p L').toReal + cellAvg (pairCells d n L' i.1)
              fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y z.1) ^ p) ∧
        Book.Ch02.matrixOperatorNorm (Φ i z A - Φ i z A') ≤
          p * Real.exp ((p - 2) * (Book.Ch02.matrixOperatorNorm (A - 1) +
              Book.Ch02.matrixOperatorNorm (A - A'))) * Book.Ch02.matrixOperatorNorm (A - A') *
            ((structureFunction M n e e' p L').toReal + cellAvg (pairCells d n L' i.1)
              fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y z.1) ^ p)) →
      Integrable (fun z ↦ (∑ᶠ i, matInner (Φ i z (laggedFactor M hs i z.1))
          (coarseSlope M hs i z.1 - ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) /
            Nat.card (pairIndex d n L' L m)) (M.P.toMeasure.prod μ') ∧
      |∫ z, (∑ᶠ i, matInner (Φ i z (laggedFactor M hs i z.1))
          (coarseSlope M hs i z.1 - ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) /
            Nat.card (pairIndex d n L' L m) ∂M.P.toMeasure.prod μ'| ≤
        C * p * γ * (structureFunction M n e e' p L').toReal

end

end AnomalousScaling.Interfaces
