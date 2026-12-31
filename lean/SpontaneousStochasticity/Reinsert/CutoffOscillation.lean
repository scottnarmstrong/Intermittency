module

public import SpontaneousStochasticity.Radial.Comparison

/-! # Recovering the correction oscillation from the mollified gradient -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory FractionalNecas Radial CoarseObservables Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

/-- The oscillation estimate at sections/05-contraction.tex:339 and :346
uses the signed cutoff equation on scale (m+3), with its load centered
there, and reads out the oscillation on scale (m+2). -/
theorem exists_reinsertion_cutoff_oscillation_estimate (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hsupp : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {gamma cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (ν : {s : ℝ // 0 < s}) (negative : Bool) (m : ℤ) (z : Vec d),
      let j' := if negative then negateOmegaReg j else j
      let k := m + 3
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
      let rV := (3 : ℝ) ^ (m + 2)
      let V := openCube z rV
      let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator w.toFun
      (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
        eLpNorm (fun x => w.toFun x - volumeAverage V w.toFun) 2 (necasCubeMeasure z rV) ≤
          C * (eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2
            (necasCubeMeasure z rV) + b) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := exists_radial_cutoff_comparison d hd ζ hζ hcs hnn hrad hsupp hmass
  refine ⟨C, hC, ?_⟩
  intro gamma cstar P hP hgamma j ν negative m z j' k a A σ r Q g hg hg₀ hgs w hw b rV V M
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨⟨η, hη⟩, hv⟩ := radial_physical_laplace_replacement z k hσ w hg
  exact ((HC P hP hgamma j ν negative m k z g hg₀ hgs w _ hw hv ⟨η, hη⟩).2.2 rfl).2

end SpontaneousStochasticity.Reinsert
