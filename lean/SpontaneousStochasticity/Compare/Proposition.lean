module

public import SpontaneousStochasticity.Compare.Inverse
public import SpontaneousStochasticity.Compare.DerivativeBound
public import SpontaneousStochasticity.Compare.Tail

/-! # The inverse, gradient and tail clauses with common constants -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory EuclideanProjection
open scoped ENNReal NNReal

/-- All three clauses of Proposition (p.comparison.field), conditional on `l.stationary.riesz`
(`Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm`) and its Euclidean form
(`Riesz.euclideanGradientProjectionLpNorm_le_norm64`). The Euclidean constants are the suprema over the common
domain. -/
theorem comparison_field_cond
    (hProjection : ∀ {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (_hd : 2 ≤ d) (_hP : ShellLaw d gamma cstar P) {p : ℝ}, 2 ≤ p →
      ∀ F : ShellGradientL2 P, MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure →
        let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        let C := ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
          eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
            eLpNorm (⇑f.1) (ENNReal.ofReal p) volume
        MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
          eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
            C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure)
    (hEuclidean : ∀ {d : ℕ} (hd : 2 ≤ d) {p : ℝ}, 2 ≤ p → p ≤ 64 →
      (⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
        eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
          eLpNorm (⇑f.1) (ENNReal.ofReal p) volume) ≤ ‖euclideanGradientProjection64 hd‖ₑ)
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (hone : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), psi t = 1) :
    ∃ gamma0 C csg : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧ 0 < csg ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            let K := clippedUpperBlockOperator hP nu m h h0 hd hL.continuous hpsi hzero
            (∀ (sign : ℝ), |sign| = 1 → ∀ (p : ℝ), 2 ≤ p → p ≤ 64 →
              ∀ (H : ShellGradientL2 P), MemLp (⇑H) (ENNReal.ofReal p) P.toMeasure →
                let Cz := ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
                  eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
                    eLpNorm (⇑f.1) (ENNReal.ofReal p) volume
                ∃ V : ShellGradientL2 P, IsComparisonSolution K sign H V ∧
                  MemLp (⇑V) (ENNReal.ofReal p) P.toMeasure ∧
                  lpNorm (⇑V) (ENNReal.ofReal p) P.toMeasure ≤
                    (4 / 3) * Cz.toReal * lpNorm (⇑H) (ENNReal.ofReal p) P.toMeasure ∧
                  (∀ V' : ShellGradientL2 P, IsComparisonSolution K sign H V' → V' = V) ∧
                  ∀ (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}),
                    (∀ y : Vec d, @Measurable _ _ G.1 G.1 (ShellField.translateSequence y)) →
                    shellIndexSigma (Set.Ioc (m + h0) (m + h)) ≤ G.1 →
                    @AEStronglyMeasurable _ _ _ G.1 _ (⇑H) P.toMeasure →
                    @AEStronglyMeasurable _ _ _ G.1 _ (⇑V) P.toMeasure) ∧
            (∀ (sign : ℝ) (hs : |sign| = 1) (e : Vec d), vecNorm e = 1 →
              let F := comparisonCorrector hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
              let G := comparisonGradient hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
              MemLp (⇑F) 64 P.toMeasure ∧ lpNorm (⇑F) 64 P.toMeasure ≤ 1 / 3 ∧
                @AEStronglyMeasurable _ _ _ (shellIndexSigma (Set.Ioc (m + h0) (m + h)))
                  MeasurableSpace.pi (⇑G) P.toMeasure ∧
                (∀ {E : Type*} [MeasurableSpace E] {f : ShellSequence d → E},
                  @Measurable _ _ (shellIndexSigma (Set.Iic m)) _ f →
                    IndepFun (⇑G) f P.toMeasure) ∧
                ∃ Z : Fin d → ShellGradientL2 P,
                  (∀ᵐ j ∂P.toMeasure, ∀ (i k : Fin d) (N : ℕ+),
                    HasWeakPartialDerivOn (triadicCube d N) i
                      (fun x => shellRealization (⇑G) j x k) (fun x => shellRealization (⇑(Z i)) j x k)) ∧
                  eLpNorm (fun j => matrixFrobeniusNorm (fun k i => Z i j k : Mat d)) 32 P.toMeasure ≤
                    ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0)))) ∧
            (∀ p : ℝ, 1 ≤ p → p ≤ 64 →
              let rho := comparisonRadius hd
              let B j := Blocks.normalizedUpperBlock P hP nu m h h0 j 0
              let Y j := matrixFrobeniusNorm (clippedUpperBlock P hP nu m h h0 hd psi j 0 - B j)
              P.toMeasure.real {j | rho / 2 < matrixFrobeniusNorm (B j)} ≤
                Real.exp 1 * Real.exp (-(csg * rho ^ 2 / (c1 * Real.sqrt gamma))) ∧
              Integrable (fun j => Y j ^ p) P.toMeasure ∧
                (∫ j, Y j ^ p ∂P.toMeasure) ^ (1 / p) ≤
                  C * Real.exp (-(csg * rho ^ 2 / (2 * p * c1 * Real.sqrt gamma)))) := by
  obtain ⟨gD, CD, hgD, hgD32, hCD, hD⟩ :=
    comparisonGradient_derivative_bound_cond hProjection hEuclidean d cstar hcstar hd
      hL hpsi hzero
  obtain ⟨gT, csg, CT, hgT, _, hcsg, hCT, hT⟩ := comparison_tail d cstar hcstar
  refine ⟨min gD gT, max CD CT, csg, lt_min hgD hgT, (min_le_left _ _).trans hgD32,
    hCD.trans_le (le_max_left _ _), hcsg, ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 h hh hquarter K
  refine ⟨fun sign hs p hp hp64 H hH => existsUnique_comparison_inverse_cond hProjection hEuclidean
    hP nu m h h0 hd hL.continuous hpsi hzero sign hs p hp hp64 H hH, ?_, ?_⟩
  · intro sign hs e he F G
    have h64 : ∀ {n : ℕ} {g c : ℝ} {P : ProbabilityMeasure (ShellSequence n)}
        (hn : 2 ≤ n) (hP : ShellLaw n g c P) (U : ShellGradientL2 P),
        MemLp (⇑U) 64 P.toMeasure →
          MemLp (⇑(comparisonProjection P U)) 64 P.toMeasure ∧
          eLpNorm (⇑(comparisonProjection P U)) 64 P.toMeasure ≤
            ‖euclideanGradientProjection64 hn‖ₑ * eLpNorm (⇑U) 64 P.toMeasure := by
      intro n g c P hn hP U hU
      have h := hProjection hn hP (p := 64) (by norm_num) U
      have hE := hEuclidean hn (p := 64) (by norm_num) le_rfl
      simp only [ENNReal.ofReal_ofNat] at h hE
      exact ⟨(h hU).1, (h hU).2.trans (by gcongr)⟩
    obtain ⟨hF, hFn⟩ := comparisonCorrector_memLp64_cond h64 hP nu m h h0 hd
      hL.continuous hpsi hzero sign hs e he
    have hG := (comparisonCorrector_measurable_upper hP nu m h h0 hd hL.continuous
      hpsi hzero sign hs e).2
    refine ⟨hF, hFn, hG, ?_, ?_⟩
    · intro E mE f hf
      exact comparisonGradient_indepFun_lower hP nu m h h0 (by omega) hd hL.continuous
        hpsi hzero sign hs e hf
    · obtain ⟨Z, hZ, hZn⟩ := hD gamma hgamma (hsmall.trans (min_le_left _ _)) P hP nu m c1
        hc1 hc1le h0 hh0 hh hquarter sign hs e he
      exact ⟨Z, hZ, hZn.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))⟩
  · intro p hp hp64
    obtain ⟨hprob, hint, hnorm⟩ := hT gamma hgamma (hsmall.trans (min_le_right _ _)) P hP
      nu m c1 hc1 hc1le h0 hh0 hh hquarter hd psi hL.continuous hpsi hone p hp hp64
    exact ⟨hprob, hint, hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩

end SpontaneousStochasticity.Compare
