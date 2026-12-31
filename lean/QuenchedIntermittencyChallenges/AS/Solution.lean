module
public import QuenchedIntermittencyChallenges.Bridge.AS

/-! # Solution of `Challenge.lean` (AZ): the bridges from the compact vocabulary to the library

The final arguments use the bridge modules and the theorems `AnomalousScaling.fixed_p_growth`,
`AnomalousScaling.as_upper` and
`IntermittentField.NonVacuity.exists_shellModel_isRotationInvariant`. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

theorem compactSpace_orthogonalGroup : CompactSpace (Matrix.orthogonalGroup (Fin d) ℝ) := by
  exact orthogonalGroup_compact

attribute [instance] compactSpace_orthogonalGroup

open Bridge

/-- Non-vacuity: the hypotheses of Theorem 1.1 are satisfied by some model -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact ae_summable hd hγ hcstar hP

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

/-- Theorem 1.1 (uniform growth of the structure function). -/
theorem fixed_p_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ (n : ℤ) (ν : ℝ), 0 < ν → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e e' : Vec d, vnorm e = 1 → e' ≠ 0 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction P ν n e e' p m ∧ structureFunction P ν n e e' p m < ⊤ ∧
      |Real.log ((structureFunction P ν n e e' p m).toReal /
          (structureFunction P ν n e e' p (n + 2)).toReal) -
        Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
        C * p * √γ + C / blockLength κ γ * growthExponent d p * γ * (m - (n + 2)) := by
  obtain ⟨c, hc0, hc1, H⟩ := AnomalousScaling.fixed_p_growth d hd cstar hcstar κ hκ
  refine ⟨c, hc0, hc1, fun Cmol hC ↦ ?_⟩
  obtain ⟨C, γ₀, h1, h2, h3, H⟩ := H Cmol hC
  refine ⟨C, γ₀, h1, h2, h3, fun γ hγ hγ₀ p hp hp' P hP hR n ν hν hϱ e e' he he' m hm ↦ ?_⟩
  have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, by linarith⟩
  rw [structureFunction_eq hd hγ' hcstar.1 hν hP hm, structureFunction_eq hd hγ' hcstar.1 hν hP le_rfl]
  exact H γ hγ hγ₀ p hp hp' (toModel hd hγ' hcstar.1 hν hP) (isShellModel_toModel ..)
    (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) n hϱ e e' he he' m hm

/-- Corollary 1.3 (almost-sure upper bound), with the constants `C`, `c`, `γ₀` of Theorem 1.1:
the first conjunct is Theorem 1.1, and the other two are the corollary for `S_m(p)` and, for each
fixed `R₀ ∈ O(d)`, for `S_{m,R₀}(p)`. The convention `log 0 = -∞` is that of `ENNReal.log`. -/
theorem as_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (n : ℤ) (ν : ℝ), 0 < ν → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ e e' : Vec d, vnorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction P ν n e e' p m ∧ structureFunction P ν n e e' p m < ⊤ ∧
        |Real.log ((structureFunction P ν n e e' p m).toReal /
            (structureFunction P ν n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * √γ + C / blockLength κ γ * growthExponent d p * γ * (m - (n + 2))) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ν : ℝ, 0 < ν → ∀ e e' : Vec d, vnorm e = 1 → e' ≠ 0 →
      (∀ᵐ ω ∂P, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
          limsup (fun m : ℤ ↦ ENNReal.log (sampleStructure ν n e e' p m ω) /
              (Real.log 3 * (m - n) : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / (blockLength κ γ * Real.log 3)) : ℝ) : EReal)) ∧
      ∀ R₀ : Matrix.orthogonalGroup (Fin d) ℝ,
        ∀ᵐ ω ∂P, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
            limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal (rotStructure ν n e e' p m R₀ ω)) /
                (Real.log 3 * (m - n) : ℝ)) atTop ≤
              ((γ * growthExponent d p * (1 + C / (blockLength κ γ * Real.log 3)) : ℝ) :
                EReal) := by
  obtain ⟨c, hc0, hc1, H⟩ := AnomalousScaling.as_upper d hd cstar hcstar κ hκ
  refine ⟨c, hc0, hc1, fun Cmol hC ↦ ?_⟩
  obtain ⟨C, γ₀, h1, h2, h3, H, H'⟩ := H Cmol hC
  refine ⟨C, γ₀, h1, h2, h3, fun γ hγ hγ₀ p hp hp' P hP hR n ν hν hϱ e e' he he' m hm ↦ ?_,
    fun γ hγ hγ₀ P hP hR ν hν e e' he he' ↦ ?_⟩
  · have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, by linarith⟩
    rw [structureFunction_eq hd hγ' hcstar.1 hν hP hm, structureFunction_eq hd hγ' hcstar.1 hν hP le_rfl]
    exact H γ hγ hγ₀ p hp hp' (toModel hd hγ' hcstar.1 hν hP) (isShellModel_toModel ..)
      (isRotationInvariant_toModel hd hγ' hcstar.1 hν hP hR) n hϱ e e' he he' m hm
  · have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, by linarith⟩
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

end
end IntermittencyChallenge
end
