module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.incrementStructure
public import AZCondensed.Frozen.Defs.sampleStructure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import AZCondensed.Frozen.Defs.observationMoment
import AZCondensed.Main.Growth.FixedP
import AZCondensed.Main.Increments2.Growth
import AZCondensed.Main.AsUpper.Upper
import AZCondensed.Model.Obs2.Identity
import AZCondensed.Model.Meas.Observation

/-! # The three headline results from the observation-growth lemma -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

private theorem roots_cell_observation_moment_eq {d : ℕ} (M : ABKModel d) (γ cstar : ℝ)
    (_hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (hm : n + 2 ≤ m)
    (he : Book.Ch02.vecNorm e = 1) (he' : e' ≠ 0) (p : ℝ) (hp : 1 ≤ p) :
    observationMoment M n e' none p m z =
      ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m :=
  Model.cell_observation_moment_eq M n m _ e e' p hR hm ⟨z, rfl⟩ he he' hp

/-- Theorem 9.2 from the uniform growth of both observations. -/
theorem fixed_p_growth_of_inputs
    (inc_induction : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
      (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
            C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2))
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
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
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2)) :=
  AZCondensed.fixed_p_growth_of_inputs roots_cell_observation_moment_eq inc_induction
    d hd cstar hcstar

/-- Theorem 9.3 from the same observation-growth statement. -/
theorem increments_of_inputs
    (inc_induction : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
      (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
            C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2))
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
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
  AZCondensed.increments_of_inputs inc_induction (fixed_p_growth_of_inputs inc_induction)
    d hd cstar hcstar

/-- Corollary 9.4 from the same observation-growth statement. -/
theorem as_upper_of_inputs
    (inc_induction : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
      (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
            C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2))
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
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
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
          limsup (fun m : ℤ ↦ ENNReal.log (sampleStructure M n e e' p m ω) /
              (Real.log 3 * (m - n) : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3)) : ℝ) : EReal)) ∧
      ∀ R₀ : Matrix.orthogonalGroup (Fin d) ℝ,
        ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
          ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
            limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal (rotStructure M n e e' p m R₀ ω)) /
                (Real.log 3 * (m - n) : ℝ)) atTop ≤
              ((γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3)) : ℝ) :
                EReal) := by
  refine AZCondensed.as_upper_of_inputs ?_
    roots_cell_observation_moment_eq (fixed_p_growth_of_inputs inc_induction) d hd cstar hcstar
  intro dim M n m z y e' ξ hm hz hy hyz obs he ω
  exact Model.observationVector_dot M n m hm z y e' hz hy hyz obs
    (fun hs ↦ by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he hs, one_pow]) ω ξ

end AZCondensed.Assembly
