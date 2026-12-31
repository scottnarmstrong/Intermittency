module

public import SpontaneousStochasticity.Energy.GoodBudget
public import SpontaneousStochasticity.Energy.LocalDefect
public import SpontaneousStochasticity.Energy.LocalLoad
public import SpontaneousStochasticity.Radial.Comparison
public import Mathlib.Analysis.Matrix.Normed
import SpontaneousStochasticity.Radial.PhysicalLaplace

/-! # The two good-cell radial readouts -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory FractionalNecas Radial Interfaces
open Algsuperdiff.Section4.Support Algsuperdiff.Section3.Cutoff
open Gauge CoarseObservables
open scoped ENNReal Convolution Matrix.Norms.Elementwise

/-- Apply the radial cutoff comparison with the actual load on the
physical parent. The two readouts are used at scales m+1 and m+3. -/
theorem block_good_radial_readouts (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hsupp : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {γ cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ω : OmegaReg d γ)
      (ν : {v : ℝ // 0 < v}) (m h h0 k : ℤ) (adjoint : Bool),
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let B := Blocks.normalizedUpperBlock P hP ν m h h0 ω.1
      let A := fun x => Compare.comparisonOrient adjoint
        (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x)
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
      ∀ (w : H1Function Q) {η K L D : ℝ},
      0 ≤ η → η ≤ 1 → 0 ≤ K → 0 ≤ L → 0 ≤ D →
      (∀ x ∈ Q, (Energygood.blockLocalSkew m ω.1).1 x = Blocks.retainedShellSum m ∅ ∅ ω.1 x) →
      Energygood.blockLocalDefect ν σ m k adjoint ω.1 ≤ 2 * η →
      ContDiff ℝ 1 B →
      Energy.blockNormalizedEnergy ν σ Q w.grad ≤ K * D →
      let g := Energygood.blockLocalLoad σ k adjoint B w.toFun
      IsDivFormWeakSolutionOn A Q w g →
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) *
        Blocksetup.blockFractionalSeminorm 0 k g ≤ ENNReal.ofReal (L * η * D) →
      let b := ENNReal.ofReal ((2 * K + 5 * L) * η * D)
      (k = m + 1 →
        let F := fun x => HilbertVec.ofVec (matVecMul (A x - scalarMatrix σ) (w.grad x))
        (ENNReal.ofReal σ)⁻¹ * ‖(radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          Q.indicator F) 0‖ₑ ≤ C * b) ∧
      (k = m + 3 →
        let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2))
        let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator w.toFun
        (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
          eLpNorm (fun x => w.toFun x - volumeAverage V w.toFun) 2
            (necasCubeMeasure 0 ((3 : ℝ) ^ (m + 2))) ≤
          C * (eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i))) 2
            (necasCubeMeasure 0 ((3 : ℝ) ^ (m + 2))) + b)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := exists_radial_cutoff_comparison d hd ζ hζ hcs hnn hrad hsupp hmass
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ω ν m h h0 k adjoint σ B A Q w η K L D hη hη₁ hK hL hD
    heq hdef hB henergy g hsol hsize b
  let j := if adjoint then negateOmegaReg ω else ω
  let a := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
    (cutoffSampleOfOmegaReg hγ.1 (translateOmegaReg 0 j)) (originCube d k)
  let A' := (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hγ.1 j)).toFun
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hA, hdef'⟩ := block_local_defect_radial P hP hγ.1 ω ν m k adjoint heq
  have hA' : A' = A := by
    funext x
    have hc := hA x
    rw [coefficientCutoffCoeffOn_toCoeffField, coefficientCutoff_apply, cutoff_translate_omegaReg,
      add_zero] at hc
    exact hc
  have hw : IsDivFormWeakSolutionOn A' Q w g := hA'.symm ▸ hsol
  obtain ⟨hg, hgn, hgs, hnorm⟩ := block_local_load_memLp k w hσ hB adjoint hsize
  have hbud : radialPhysicalBudget 0 k a ν σ w g ≤ b := by
    refine block_good_radial_budget 0 k a ν.2 hσ hη hη₁ hK hL hD w g ?_ henergy ?_
    · exact hdef'.trans_le hdef
    · rwa [← hnorm]
  have hlap := radial_physical_laplace_replacement 0 k hσ w hg
  dsimp only at hlap
  obtain ⟨ht, hv⟩ := hlap
  obtain ⟨_, hflux, hosc⟩ :=
    HC P hP hγ ω ν adjoint m k 0 g hgn hgs w _ hw hv ht
  change (k = m + 1 → _) at hflux
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hh := hflux hk
    dsimp only at hh ⊢
    change (ENNReal.ofReal σ)⁻¹ * ‖(radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Q.indicator (fun x => HilbertVec.ofVec (matVecMul (A' x - scalarMatrix σ) (w.grad x)))) 0‖ₑ ≤
        C * radialPhysicalBudget 0 k a ν σ w g at hh
    rw [hA'] at hh
    exact hh.trans (by gcongr)
  · exact (hosc hk).2.trans (by gcongr)

end SpontaneousStochasticity.Energy
