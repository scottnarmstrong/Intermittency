module

import AnomalousScaling.Provider.increments
public import AnomalousScaling.Frozen.Defs.incrementStructure
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent

/-!
# Theorem 1.5 (increments)

AZ, `sections/01-introduction.tex:152-165`.

The constants and quantifiers follow `fixed_p_growth` (Theorem 1.3): `c` before `C_mol`, then `C`
and `γ₀`; the law `M` carries `ν = M.nu`. The molecular condition `ν²γ ≤ (C_mol/h) c* r^{2γ}` is
written literally. The first conjunct also gives the joint almost-everywhere measurability of the
spatial average in `(ω, R)`, so that `𝒟_p(m, r)` is an expectation of a measurable quantity. The
last sentence of the theorem ("Consequently, …") is the second conjunct, with the same `C`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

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
              Real.log ((3 : ℝ) ^ m / (3 : ℝ) ^ m₀) :=
  by exact AnomalousScaling.Provider.increments d hd cstar hcstar κ hκ

end

end AnomalousScaling
