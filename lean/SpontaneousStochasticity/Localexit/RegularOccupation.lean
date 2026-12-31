module

public import SpontaneousStochasticity.Localexit.OccupationComparison
import SpontaneousStochasticity.Localexit.RegularCarrier

/-! # The occupation comparison on every regular shell sample -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MeasureTheory
open DivergenceFormProcess.Form SpontaneousStochasticity.Viscous
open scoped BoundedContinuousFunction

/-- All starts in a comparison cube obey the occupation estimate for the
anchored stream, with (w) the unit-Laplacian solution of the same load. -/
theorem localexit_regular_occupationComparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (hd : 2 ≤ d) (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ gamma₀ a₀ C : ℝ, 0 < gamma₀ ∧ 0 < a₀ ∧ 0 < C ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P),
        ∀ (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma₀ →
        ∀ (nu : {v : ℝ // 0 < v}) (eps : ℝ), eps ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        ∀ (j : OmegaReg d gamma) (L : Vec d → PathLaw d), IsViscousPathFamily hg j nu L →
          ∀ y : Vec d, j.1 ∈ localexitComparisonEvent hP nu Creg a₀ y eps →
            ∀ f : openCube y 1 →ᵇ ℝ, ‖f‖ ≤ 1 →
            ∃ (w : H10Function (openCube y 1)) (wRep : Vec d → ℝ),
              Continuous wRep ∧
              wRep =ᵐ[volume.restrict (openCube y 1)] w.toH1Function.toFun ∧
              IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube y 1)
                (extendCubeDatum (openCube y 1) f) w.toH1Function ∧
              ∀ x ∈ openCube y 1,
                |(effectiveDiffusivity P hP 0 nu : ℝ) *
                  (∫ path, cubeOccupation (openCube y 1) 0 f path ∂(L x).toMeasure) -
                    wRep x| ≤ C * eps := by
  obtain ⟨g₀, a₀, C, hg₀, ha₀, hC, hcomp⟩ :=
    localexit_occupationComparison d cstar hcstar hd Creg hCreg
  refine ⟨g₀, a₀, C, hg₀, ha₀, hC, ?_⟩
  intro gamma P hP hg hgamma nu eps heps j L hL y hevent f hf
  let omega := localexitFullSample hg.1 (hg.2.trans_lt (by norm_num)) j
  have he : omega.1.1 = j.1 := localexitFullSample_val _ _ j
  have hr : omega.1.1 ∈ OmegaReg d gamma := he.symm ▸ j.2
  have hej : (⟨omega.1.1, hr⟩ : OmegaReg d gamma) = j := Subtype.ext he
  exact hcomp hP hg hgamma nu eps heps omega hr L (hej.symm ▸ hL) y (he.symm ▸ hevent) f hf

end SpontaneousStochasticity.Localexit
