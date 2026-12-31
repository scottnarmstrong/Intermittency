module

public import SpontaneousStochasticity.Compare.Corrector
public import SpontaneousStochasticity.Compare.Equation
public import SpontaneousStochasticity.Compare.Variance
public import SpontaneousStochasticity.Grad.Realization
public import SpontaneousStochasticity.Compare.CoefficientOperator
public import SpontaneousStochasticity.Compare.DifferenceEquation
public import SpontaneousStochasticity.EuclideanProjection.Extension
import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm
import SpontaneousStochasticity.Compare.Proposition
import SpontaneousStochasticity.Compare.Variance
import SpontaneousStochasticity.Riesz.SharpStationaryBound
import SpontaneousStochasticity.Riesz.EuclideanNormComparison
import SpontaneousStochasticity.Riesz.StationaryLpBound
import SpontaneousStochasticity.Riesz.ProjectedShellMoment

/-! # Comparison estimates, with the stationary Riesz bounds proved -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory EuclideanProjection
open scoped ENNReal NNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem comparisonVariance_eq_norm_sq
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v})
    (m h h0 : ℤ) (e : Vec d) (he : vecNorm e = 1) :
    ‖comparisonProjection P (comparisonUpperForcing hP nu m h h0 e he)‖ ^ 2 =
      comparisonVariance P hP nu m h h0 :=
  comparisonVariance_eq_norm_sq_cond
    Riesz.shellPotentialProjection_shellForcing_norm_sq_eq
    hP nu m h h0 e he

theorem existsUnique_comparison_inverse
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1)
    (p : ℝ) (hp : 2 ≤ p) (hp64 : p ≤ 64)
    (H : ShellGradientL2 P) (hH : MemLp (⇑H) (ENNReal.ofReal p) P.toMeasure) :
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    let C := ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
      eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
        eLpNorm (⇑f.1) (ENNReal.ofReal p) volume
    ∃ V : ShellGradientL2 P, IsComparisonSolution K sign H V ∧
      MemLp (⇑V) (ENNReal.ofReal p) P.toMeasure ∧
      lpNorm (⇑V) (ENNReal.ofReal p) P.toMeasure ≤
        (4 / 3) * C.toReal * lpNorm (⇑H) (ENNReal.ofReal p) P.toMeasure ∧
      (∀ V' : ShellGradientL2 P, IsComparisonSolution K sign H V' → V' = V) ∧
      ∀ (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}),
        (∀ y : Vec d, @Measurable _ _ G.1 G.1 (ShellField.translateSequence y)) →
        shellIndexSigma (Set.Ioc (m + h0) (m + h)) ≤ G.1 →
        @AEStronglyMeasurable _ _ _ G.1 _ (⇑H) P.toMeasure →
        @AEStronglyMeasurable _ _ _ G.1 _ (⇑V) P.toMeasure :=
  existsUnique_comparison_inverse_cond
    (by
      intro d gamma cstar P hd hP p hp F hF
      exact Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm hd hP hp F hF)
    (by
      intro d hd p hp hp64
      exact Riesz.euclideanGradientProjectionLpNorm_le_norm64 hd hp hp64)
    hP nu m h h0 hd hcont hpsi hzero sign hs p hp hp64 H hH

theorem comparisonCorrector_memLp64
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1)
    (e : Vec d) (he : vecNorm e = 1) :
    let F := comparisonCorrector hP nu m h h0 hd hcont hpsi hzero sign hs e
    MemLp (⇑F) 64 P.toMeasure ∧ lpNorm (⇑F) 64 P.toMeasure ≤ 1 / 3 :=
  comparisonCorrector_memLp64_cond
    Riesz.shellPotentialProjection_memLp_eLpNorm_le_norm64
    hP nu m h h0 hd hcont hpsi hzero sign hs e he

theorem comparisonCorrector_difference_eLpNorm_le
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (sign : ℝ) (hs : |sign| = 1) (e : Vec d), vecNorm e = 1 →
              ∀ (i : Fin d) (δ : ℝ), δ ≠ 0 → |δ| < (3 : ℝ) ^ (m + h0) / 2 →
                let F := comparisonCorrector hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
                eLpNorm (⇑(comparisonDifferenceQuotient hP (δ • basisVec i) δ F)) 32 P.toMeasure ≤
                  ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))) :=
  comparisonCorrector_difference_eLpNorm_le_cond
    (by
      intro d gamma cstar P hd hP p hp F hF
      exact Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm hd hP hp F hF)
    (by
      intro d hd p hp hp64
      exact Riesz.euclideanGradientProjectionLpNorm_le_norm64 hd hp hp64)
    d cstar hcstar hd hL hpsi hzero

theorem comparisonGradient_derivative_bound
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (sign : ℝ) (hs : |sign| = 1) (e : Vec d), vecNorm e = 1 →
              let G := comparisonGradient hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
              ∃ Z : Fin d → ShellGradientL2 P,
                (∀ᵐ j ∂P.toMeasure, ∀ (i k : Fin d) (N : ℕ+),
                  HasWeakPartialDerivOn (triadicCube d N) i
                    (fun x => shellRealization (⇑G) j x k) (fun x => shellRealization (⇑(Z i)) j x k)) ∧
                eLpNorm (fun j => matrixFrobeniusNorm (fun k i => Z i j k : Mat d)) 32 P.toMeasure ≤
                  ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))) :=
  comparisonGradient_derivative_bound_cond
    (by
      intro d gamma cstar P hd hP p hp F hF
      exact Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm hd hP hp F hF)
    (by
      intro d hd p hp hp64
      exact Riesz.euclideanGradientProjectionLpNorm_le_norm64 hd hp hp64)
    d cstar hcstar hd hL hpsi hzero

theorem comparison_field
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
                  C * Real.exp (-(csg * rho ^ 2 / (2 * p * c1 * Real.sqrt gamma)))) :=
  comparison_field_cond
    (by
      intro d gamma cstar P hd hP p hp F hF
      exact Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm hd hP hp F hF)
    (by
      intro d hd p hp hp64
      exact Riesz.euclideanGradientProjectionLpNorm_le_norm64 hd hp hp64)
    d cstar hcstar hd hL hpsi hzero hone

end SpontaneousStochasticity.Compare
