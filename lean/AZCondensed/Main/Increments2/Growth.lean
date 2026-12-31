module

public import AZCondensed.Frozen.Defs.incrementStructure
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Growth.Basic.IncrementScales
import AZCondensed.Main.Increments.Growth
import AZCondensed.Model.Meas.Observation

/-! # Haar averaging and growth of the increment structure function -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Increments

noncomputable section

variable {d : ℕ}

private theorem incrementObservation_dot : ∀ {dim : ℕ} (M : ABKModel dim)
    (n m : ℤ) (z y e' ξ : Vec dim) (_hm : n + 2 ≤ m)
    (_hz : ∃ k : Fin dim → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (_hy : ∃ k : Fin dim → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (_hyz : y ∈ cube z (m - 2))
    (obs : Observation dim n)
    (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField dim),
    vecDot (observationVector M n e' obs z m y ω) ξ =
      observationValue n e' obs y
        (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
        (harmonicCubeGrad M z m ω ξ) := by
  intro dim M n m z y e' ξ hm hz hy hyz obs he ω
  exact Model.observationVector_dot M n m hm z y e' hz hy hyz obs
    (fun hs ↦ by rw [← vecNorm_sq_eq_vecNormSq, he hs, one_pow]) ω ξ

/-- Equation (9.16). The increment structure function is the unit-offset integral of the expected
arithmetic mean of the increment-vector moments. -/
theorem incrementStructure_eq_offset_integral (M : ABKModel d) (hI : IsRotationInvariant M)
    (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ) (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    (hp : 2 ≤ p) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)) :
    let n : ℤ := ⌈Real.logb 3 r⌉ + 1
    let hrs := Growth.increment_scales m r hr hrm
    incrementStructure M e e' p m r he he' hp hr hrm =
      ∫⁻ υ : cube (0 : Vec d) 0,
        observationMoment M n e' (some ⟨(r, υ.1), hrs.1, hrs.2.1, υ.2⟩) p m 0
        ∂Measure.comap Subtype.val volume :=
  incrementStructure_eq_offset_integral_of_inputs incrementObservation_dot
    M hI e e' p m r he he' hp hr hrm

variable (inc_induction : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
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

include inc_induction

/-- Equation (9.13). The increment structure function is positive and finite and satisfies the
absolute logarithmic growth bound. -/
theorem incrementStructure_growth_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1),
    ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
    M.nu ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
      let D := incrementStructure M e e' p m r he he' hp hr hrm
      0 < D ∧ D < ⊤ ∧
        |Real.log D.toReal - growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r) :=
  increment_growth_of_inputs incrementObservation_dot inc_induction d hd cstar hcstar

/-- Equation (9.14). The logarithm of the increment structure ratio has the stated uniform drift
relative to any reference scale between five and six triadic steps from `r`. -/
theorem incrementStructure_growth_ratio_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1),
    ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
    M.nu ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
    ∀ m₀ : ℤ, m₀ ≤ m → ∀ hrm₀ : r ≤ (3 : ℝ) ^ (m₀ - 5), (3 : ℝ) ^ m₀ / r ≤ 3 ^ 6 →
      let D := incrementStructure M e e' p m r he he' hp hr hrm
      let D₀ := incrementStructure M e e' p m₀ r he he' hp hr hrm₀
      |Real.log (D.toReal / D₀.toReal) - Real.log 3 * growthExponent d p * γ * (m - m₀)| ≤
        C * p * Real.sqrt γ + C / blockLength γ * Real.log 3 * growthExponent d p * γ * (m - m₀) :=
  increment_growth_ratio_of_inputs incrementObservation_dot inc_induction d hd cstar hcstar

/-- Theorem 9.3. Uniform absolute and relative growth of the increment structure function, with an
order constant that also witnesses the uniform cell-growth statement. -/
theorem _root_.AZCondensed.increments_of_inputs
    (fixed_p_growth : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
      (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2)))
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
  Increments.increments_of_inputs incrementObservation_dot inc_induction fixed_p_growth d hd cstar hcstar

end

end AZCondensed.Increments
