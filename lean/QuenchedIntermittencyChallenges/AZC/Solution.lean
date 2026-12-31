module
public import QuenchedIntermittencyChallenges.Bridge.AZC
import AZCondensed.Frozen.as_upper
import AZCondensed.Frozen.fixed_p_growth
import AZCondensed.Frozen.increments

/-! # Solution of `AZC/Challenge.lean`: the three main theorems from the library `AZCondensed`

The proofs use the bridges and the theorems `AZCondensed.fixed_p_growth`, `AZCondensed.increments` and
`AZCondensed.as_upper`. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace AZC

open Bridge hiding isShellModel_toModel isRotationInvariant_toModel structureFunction_eq ae_sampleStructure ae_rotStructure

/-! ### F. The model and the Dirichlet problem -/

/-- Non-vacuity: the hypotheses of Theorem 1.1 are satisfied by some model -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact Bridge.ae_summable hd hγ hcstar hP

/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  exact Bridge.dirichlet_wellPosed hd hγ hcstar hP

/-! ### G. The main results -/

/-- Theorem 1.1 (uniform growth of cell moments). -/
theorem fixed_p_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ (n : ℤ) (ν : ℝ), 0 < ν → molecularRatio ν γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e e' : Vec d, vnorm e = 1 → e' ≠ 0 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction P ν n e e' p m ∧ structureFunction P ν n e e' p m < ⊤ ∧
      |Real.log ((structureFunction P ν n e e' p m).toReal /
          (structureFunction P ν n e e' p (n + 2)).toReal) -
        Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
        C * p * √γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2)) := by
  obtain ⟨c, hc0, hc1, H⟩ := AZCondensed.fixed_p_growth d hd cstar hcstar
  refine ⟨c, hc0, hc1, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, h1, h2, h3, H⟩ := H lam hlam
  refine ⟨C, γ₀, h1, h2, h3, fun γ hγ hγ₀ p hp hp' P hP hR n ν hν hϱ e e' he he' m hm ↦ ?_⟩
  have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγ₀.trans h3⟩
  rw [structureFunction_eq hd hγ' hcstar.1 hν hP hm, structureFunction_eq hd hγ' hcstar.1 hν hP le_rfl]
  exact H γ hγ hγ₀ p hp hp' (toModel hd hγ' hcstar.1 hν hP) (isShellModel_toModel ..)
    (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) n hϱ e e' he he' m hm

/-- Theorem 1.2 (uniform growth of increments), with the constant `c` of Theorem 1.1: the first conjunct is
Theorem 1.1, the second is Theorem 1.2. It also states that the average behind `𝒟_p(m, r)` is a measurable
function of the environment and the rotation, up to null sets. -/
theorem increments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    (∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (n : ℤ) (ν : ℝ), 0 < ν → molecularRatio ν γ cstar (n + 2) ≤ lam / blockLength γ →
      ∀ e e' : Vec d, vnorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction P ν n e e' p m ∧ structureFunction P ν n e e' p m < ⊤ ∧
        |Real.log ((structureFunction P ν n e e' p m).toReal /
            (structureFunction P ν n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * √γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2))) ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (m : ℤ) (e e' : Vec d), vnorm e = 1 → vnorm e' = 1 →
      ∀ (r ν : ℝ), 0 < r → r ≤ (3 : ℝ) ^ (m - 5) → 0 < ν →
        ν ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
        (AEMeasurable (fun t : Env d × Matrix.orthogonalGroup (Fin d) ℝ ↦
            rotIncrement ν e e' p m r t.2 t.1) (P.prod (haarO d)) ∧
          0 < incrementStructure P ν e e' p m r ∧ incrementStructure P ν e e' p m r < ⊤ ∧
          |Real.log (incrementStructure P ν e e' p m r).toReal -
              growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
            C * p * √γ + C / blockLength γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)) ∧
        ∀ m₀ : ℤ, m₀ ≤ m → r ≤ (3 : ℝ) ^ (m₀ - 5) → (3 : ℝ) ^ m₀ / r ≤ 3 ^ 6 →
          |Real.log ((incrementStructure P ν e e' p m r).toReal /
              (incrementStructure P ν e e' p m₀ r).toReal) -
            Real.log 3 * growthExponent d p * γ * (m - m₀)| ≤
            C * p * √γ + C / blockLength γ * Real.log 3 * growthExponent d p * γ * (m - m₀) := by
  obtain ⟨c, hc0, hc1, H⟩ := AZCondensed.increments d hd cstar hcstar
  refine ⟨c, hc0, hc1, fun lam hlam ↦ ?_⟩
  obtain ⟨⟨C, γ₀, h1, h2, h3, H⟩, C', γ₀', h1', h2', h3', H'⟩ := H lam hlam
  refine ⟨⟨C, γ₀, h1, h2, h3, fun γ hγ hγ₀ p hp hp' P hP hR n ν hν hϱ e e' he he' m hm ↦ ?_⟩,
    C', γ₀', h1', h2', h3', fun γ hγ hγ₀ p hp hp' P hP hR m e e' he he' r ν hr hrm hν hν' ↦ ?_⟩
  · have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγ₀.trans h3⟩
    rw [structureFunction_eq hd hγ' hcstar.1 hν hP hm, structureFunction_eq hd hγ' hcstar.1 hν hP le_rfl]
    exact H γ hγ hγ₀ p hp hp' (toModel hd hγ' hcstar.1 hν hP) (isShellModel_toModel ..)
      (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) n hϱ e e' he he' m hm
  · have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγ₀.trans h3'⟩
    obtain ⟨⟨hA, hD⟩, hm₀⟩ := H' γ hγ hγ₀ p hp hp' (toModel hd hγ' hcstar.1 hν hP)
      (isShellModel_toModel ..) (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) m e e' he he' r hr hrm hν'
    rw [incrementStructure_eq hd hγ' hcstar.1 hν hP he he' hp hr hrm]
    refine ⟨⟨aemeasurable_rotIncrement hd hγ' hcstar.1 hν hP he' hr hrm hA, hD⟩, fun m₀ hm hrm₀ hm' ↦ ?_⟩
    rw [incrementStructure_eq hd hγ' hcstar.1 hν hP he he' hp hr hrm₀]
    exact hm₀ m₀ hm hrm₀ hm'

/-- Corollary 1.3 (almost-sure upper bound), with the constants `c`, `C`, `γ₀` of Theorem 1.1: the first conjunct is
Theorem 1.1, and the other two are the corollary for `S_m(p)` and, for each fixed `R₀ ∈ O(d)`, for `S_{m,R₀}(p)`.
The convention `log 0 = -∞` is that of `ENNReal.log`. -/
theorem as_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (n : ℤ) (ν : ℝ), 0 < ν → molecularRatio ν γ cstar (n + 2) ≤ lam / blockLength γ →
      ∀ e e' : Vec d, vnorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction P ν n e e' p m ∧ structureFunction P ν n e e' p m < ⊤ ∧
        |Real.log ((structureFunction P ν n e e' p m).toReal /
            (structureFunction P ν n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * √γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2))) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ν : ℝ, 0 < ν → ∀ e e' : Vec d, vnorm e = 1 → e' ≠ 0 →
      (∀ᵐ ω ∂P, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ lam / blockLength γ →
          limsup (fun m : ℤ ↦ ENNReal.log (sampleStructure ν n e e' p m ω) /
              (Real.log 3 * (m - n) : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3)) : ℝ) : EReal)) ∧
      ∀ R₀ : Matrix.orthogonalGroup (Fin d) ℝ,
        ∀ᵐ ω ∂P, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
          ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ lam / blockLength γ →
            limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal (rotStructure ν n e e' p m R₀ ω)) /
                (Real.log 3 * (m - n) : ℝ)) atTop ≤
              ((γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3)) : ℝ) : EReal) := by
  obtain ⟨c, hc0, hc1, H⟩ := AZCondensed.as_upper d hd cstar hcstar
  refine ⟨c, hc0, hc1, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, h1, h2, h3, H, H'⟩ := H lam hlam
  refine ⟨C, γ₀, h1, h2, h3, fun γ hγ hγ₀ p hp hp' P hP hR n ν hν hϱ e e' he he' m hm ↦ ?_,
    fun γ hγ hγ₀ P hP hR ν hν e e' he he' ↦ ?_⟩
  · have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγ₀.trans h3⟩
    rw [structureFunction_eq hd hγ' hcstar.1 hν hP hm, structureFunction_eq hd hγ' hcstar.1 hν hP le_rfl]
    exact H γ hγ hγ₀ p hp hp' (toModel hd hγ' hcstar.1 hν hP) (isShellModel_toModel ..)
      (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) n hϱ e e' he he' m hm
  · have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hγ₀.trans h3⟩
    have HM := H' γ hγ hγ₀ (toModel hd hγ' hcstar.1 hν hP) (isShellModel_toModel ..)
      (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) e e' he he'
    refine ⟨?_, fun R₀ ↦ ?_⟩
    · filter_upwards [ae_of_lib hd hγ' hcstar.1 hν hP HM.1, ae_sampleStructure hd hγ' hcstar.1 hν hP]
        with ω h hS p hp hp' n hϱ
      refine (limsup_congr ?_).trans_le (h p hp hp' n hϱ)
      filter_upwards [eventually_ge_atTop (n + 2)] with m hm
      rw [hS n e e' p m hm]
    · filter_upwards [ae_of_lib hd hγ' hcstar.1 hν hP (HM.2 R₀), ae_rotStructure hd hγ' hcstar.1 hν hP]
        with ω h hS p hp hp' n hϱ
      refine (limsup_congr ?_).trans_le (h p hp hp' n hϱ)
      filter_upwards [eventually_ge_atTop (n + 2)] with m hm
      rw [hS n e e' p m R₀ hm]

end AZC

end
end IntermittencyChallenge
end
