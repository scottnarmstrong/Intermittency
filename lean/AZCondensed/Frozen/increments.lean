module

import AZCondensed.Provider.increments
public import AZCondensed.Frozen.Defs.incrementStructure
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent

/-! # `increments` (Theorem 9.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

/-- Theorem 9.3 (uniform growth of increments), stated with Theorem 9.2 because both use the same `c` ("take
`c = c(d, c*)` as in Theorem 9.2"). The `AEMeasurable` conjunct is not in the statement of the paper. -/
theorem increments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    (∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
        |Real.log ((structureFunction M n e e' p m).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2))) ∧
    (∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ, ∀ (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1),
      ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
      M.nu ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
        haveI := neZero_of_model M
        let D := incrementStructure M e e' p m r he he' hp hr hrm
        (AEMeasurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
            ⨍⁻ x in rotCube t.2.1 0 (m - 2),
              ENNReal.ofReal (|solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                  (coeffField M.nu m t.1)
                  (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2) e 0
                  (x + r • matVecMul t.2.1 e') -
                solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                  (coeffField M.nu m t.1)
                  (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2) e 0
                  x| ^ p) ∂volume)
          (M.P.toMeasure.prod (haarO d)) ∧
          0 < D ∧ D < ⊤ ∧
          |Real.log D.toReal - growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
            C * p * Real.sqrt γ +
              C / blockLength γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)) ∧
        ∀ m₀ : ℤ, m₀ ≤ m → ∀ hrm₀ : r ≤ (3 : ℝ) ^ (m₀ - 5),
          (3 : ℝ) ^ m₀ / r ≤ 3 ^ 6 →
          let D₀ := incrementStructure M e e' p m₀ r he he' hp hr hrm₀
          |Real.log (D.toReal / D₀.toReal) - Real.log 3 * growthExponent d p * γ * (m - m₀)| ≤
            C * p * Real.sqrt γ + C / blockLength γ * Real.log 3 * growthExponent d p * γ * (m - m₀)) :=
  by exact AZCondensed.Provider.increments d hd cstar hcstar

end

end AZCondensed
