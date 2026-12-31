module

public import SpontaneousStochasticity.Radial.Comparison

/-! # The radial cutoff-flux estimate for the reinsertion equation -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory FractionalNecas Radial CoarseObservables Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

/-- Apply the radial cutoff comparison to the solution of the centered load
equation on the cube of scale `m + 1`. The scalar solution in the comparison is constructed with the
same load and trace. The cutoff-flux term is normalized as in sections/05-contraction.tex:331, for
either orientation of the cutoff. -/
theorem exists_reinsertion_cutoff_flux_estimate (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hsupp : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {gamma cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (ν : {s : ℝ // 0 < s}) (negative : Bool) (m : ℤ) (z : Vec d),
      let j' := if negative then negateOmegaReg j else j
      let k := m + 1
      let a := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
        (cutoffSampleOfOmegaReg hgamma.1 (translateOmegaReg z j')) (originCube d k)
      let A : CoeffField d := (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hgamma.1 j')).toFun
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      let r := (3 : ℝ) ^ k
      let Q := openCube z r
      ∀ (g : Vec d → Vec d),
      MemVectorL2 Q g →
      MemLp (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z r) →
      MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
        ((necasCubeMeasure z r).prod (volume.restrict Q)) →
      ∀ w : H1Function Q, IsDivFormWeakSolutionOn A Q w g →
      let b := radialPhysicalBudget z k a ν.1 σ w g
      let F := fun x => HilbertVec.ofVec (matVecMul (A x - scalarMatrix σ) (w.grad x))
      (ENNReal.ofReal σ)⁻¹ * ‖(radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Q.indicator F) z‖ₑ ≤ C * b := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hradial⟩ := exists_radial_cutoff_comparison d hd ζ hζ hcs hnn hrad hsupp hmass
  refine ⟨C, hC, ?_⟩
  intro gamma cstar P hP hgamma j ν negative m z j' k a A σ r Q g hg hg₀ hgs w hw b F
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨⟨η, hη⟩, hv⟩ := radial_physical_laplace_replacement z k hσ w hg
  exact (hradial P hP hgamma j ν negative m k z g hg₀ hgs w _ hw hv ⟨η, hη⟩).2.1 rfl

end SpontaneousStochasticity.Reinsert
