module

public import AnomalousScaling.Frozen.Defs.incrementStructure
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Ext.Increment.Main.Theorem
import AnomalousScaling.Ext.Increment.Recurrence.Assembly

/-!
# Theorem 1.5: the increments

Proof of `AnomalousScaling.increments`: the deduction from the recurrence
(`increments_of_recurrence`) applied to Proposition 14.18 (`inc_recurrence`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

/-- AZ Theorem 1.5 (increments). -/
theorem increments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1),
    ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
    M.nu ^ 2 * γ ≤ Cmol / blockLength κ γ * cstar * r ^ (2 * γ) →
      haveI := neZero_of_model M
      let D := incrementStructure M e e' p m r he he' hp hr hrm
      (AEMeasurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
          ⨍⁻ x in rotCube t.2.1 0 (m - 2),
            ENNReal.ofReal (|TwoLevel.solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                (coeffField M.nu m t.1)
                (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2.1) e 0
                (x + r • matVecMul t.2.1 e') -
              TwoLevel.solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                (coeffField M.nu m t.1)
                (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2.1) e 0
                x| ^ p) ∂volume)
        (M.P.toMeasure.prod (haarO d)) ∧
        0 < D ∧ D < ⊤ ∧
        |Real.log D.toReal - growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
          C * p * Real.sqrt γ +
            C / blockLength κ γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)) ∧
      ∀ m₀ : ℤ, m₀ ≤ m → ∀ hrm₀ : r ≤ (3 : ℝ) ^ (m₀ - 5),
        Real.log ((3 : ℝ) ^ m₀ / r) ≤ 6 * Real.log 3 →
        let D₀ := incrementStructure M e e' p m₀ r he he' hp hr hrm₀
        |Real.log (D.toReal / D₀.toReal) -
            growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / (3 : ℝ) ^ m₀)| ≤
          C * p * Real.sqrt γ +
            C / blockLength κ γ * growthExponent d p * γ *
              Real.log ((3 : ℝ) ^ m / (3 : ℝ) ^ m₀) := by
  exact increments_of_recurrence d hd cstar hcstar κ hκ (inc_recurrence d hd cstar hcstar κ hκ)

end AnomalousScaling.Provider
