module

public import SpontaneousStochasticity.LocalBlock.GoodWindowEnergy
public import SpontaneousStochasticity.LocalBlock.ParentGood
import SpontaneousStochasticity.LocalBlock.NormalizedLoad
import SpontaneousStochasticity.LocalBlock.PhysicalHarmonicComparison
import SpontaneousStochasticity.LocalBlock.CenteredHarmonicBoundary
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The harmonic comparison on the interior of a good parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Pairing
open scoped ENNReal

private theorem localBlock_parentMiddle_subset {d : ℕ} (z : Vec d) (n : ℤ) :
    openCube z ((3 : ℝ) ^ (n + 2)) ⊆ openCube z ((3 : ℝ) ^ (n + 3)) := by
  rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))

/-- The good outer ellipticity and inner defect tests give the
same-trace harmonic comparison on the inner parent. The two estimates
are the (L^2) error and the pointwise oscillation bound used for the
common parent slope. -/
theorem localBlock_parentComparison (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (m n : ℤ) (z : Vec d) (b : Bool) (β δ B : ℝ),
      let σ := effectiveDiffusivity P hP m ν
      let U := openCube z ((3 : ℝ) ^ (n + 3))
      let Q := openCube z ((3 : ℝ) ^ (n + 1))
      let a : CoeffField d := fun y => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) y
      letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1
        (CutoffRegularity.localDepth_isCompact_closure (n + 3) z)
      0 < β → β ≤ 1 / 4 → 0 ≤ δ → δ ≤ 1 → 0 ≤ B → B ≤ 1 →
      ω.1 ∈ localBlock_goodEllipticitySet U (n + 3) z le_rfl m ν σ 40 →
      ω.1 ∈ localBlock_goodDefectSet U (n + 1) z (localBlock_parent_inner_window z n) m ν σ δ →
      ∀ (u : H1Function U) (g : Vec d → Vec d),
        IsDivFormWeakSolutionOn a U u g →
        (∀ y ∈ U, |u.toFun y - volumeAverage U u.toFun| ≤ 54 * (d : ℝ) * (3 : ℝ) ^ n) →
        ContinuousOn g (closure U) →
        ENNReal.ofReal (σ.1⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))) *
            pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g) ≤ ENNReal.ofReal B →
        ∃ v : H1Function Q, IsWeaklyHarmonicOn Q v ∧
          (∀ᵐ y ∂volume.restrict Q, |v.toFun y - volumeAverage U u.toFun| ≤
            54 * (d : ℝ) * (3 : ℝ) ^ n) ∧
          (3 : ℝ) ^ (-n) * normalizedL2On Q (fun y => u.toFun y - v.toFun y) ≤ C * (δ + B) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cf, hCf, hfrac⟩ := localBlock_normalizedFractionalLoad d
  obtain ⟨Ce, hCe, henergy⟩ := localBlock_goodWindowEnergy d
  obtain ⟨Cr, hCr, hradial⟩ := localBlock_physicalHarmonicComparison d hd
  let K := Ce * (40 : ℝ) ^ (9 / 5 : ℝ) * (2 * d + Cf)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := 3 * Cr * (K + 2 * Cf)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν ω m n z b β δ B σ U Q a hβ hβ₁ hδ hδ₁ hB hB₁ he hd₀
    u g hu hOsc hg hload
  let j := n + 3
  let k := n + 1
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure j z)
  have hQ : Q ⊆ U := localBlock_parent_inner_window z n
  let hDom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ k)
  let w := u.restrict hDom.isOpen hQ
  obtain ⟨hWL, hFL⟩ := hfrac n j le_rfl β σ.1 B hβ hβ₁ σ.2 hB z U g le_rfl hg hload
  obtain ⟨hWQ, hFQ⟩ := hfrac n k (by dsimp only [k]; omega) β σ.1 B hβ hβ₁ σ.2 hB z U g hQ hg hload
  have hM : openCube z ((3 : ℝ) ^ (j - 1)) ⊆ U := by
    rw [show j - 1 = n + 2 by dsimp only [j]; omega]
    exact localBlock_parentMiddle_subset z n
  have hOsc' (x : Vec d) (hx : x ∈ U) :
      |u.toFun x - volumeAverage U u.toFun| ≤ (3 : ℝ) ^ j * (2 * d) := by
    refine (hOsc x hx).trans_eq ?_
    dsimp only [j]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
    ring
  have hh := henergy hP hγ ν ω m j z z b 40 (2 * d) (Cf * B)
    (by norm_num) (by positivity) (mul_nonneg hCf hB) he hM u g hu hOsc' hWL hFL
  have hk : j - 2 = k := by dsimp only [j, k]; omega
  rw [hk] at hh
  have hK' : Interfaces.Common.blockNormalizedEnergy ν.1 σ.1 Q w.grad ≤ K := by
    have hh' := mul_le_mul_of_nonneg_left hB₁ hCf
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hh'.trans_eq (mul_one _))) (by positivity))
  let ω' := Gauge.cutoffSampleOfOmegaReg hγ
    (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
  let M := cutoffABKModel P hP ν
  let S := originCube d k
  let q := (coefficientCutoffTriadicCoeffFamily M m ω').coeffOn S
  have ha (x : Vec d) : q.toCoeffField (x - z) = a x :=
    (localBlock_cutoffFamily_coeffOn hP hγ ν ω m k z b x).1
  have hs : ∀ᵐ x ∂normalizedCubeMeasure S, symmPart (q.toCoeffField x) = scalarMatrix ν.1 :=
    Filter.Eventually.of_forall fun x => (localBlock_cutoffFamily_coeffOn hP hγ ν ω m k z b x).2
  have hd' := (localBlock_cutoffFamily_defect M m ω' S σ.1).trans_le
    (localBlock_goodDefect_cutoff hP hγ U k z hQ m ν ω δ hd₀ b)
  have hw : IsDivFormWeakSolutionOn (fun x => q.toCoeffField (x - z)) Q w g := by
    have hh := isDivFormWeakSolutionOn_restrict hDom.isOpen hQ hu
    intro t
    simpa only [ha] using hh t
  obtain ⟨v, hv, htrace, herror⟩ := hradial k z q ν.1 σ.1 δ K (Cf * B) ν.2 σ.2 hδ hδ₁ hK
    (mul_nonneg hCf hB) hs hd' w g hw hK' hWQ hFQ
  refine ⟨v, hv, ?_, ?_⟩
  · exact localBlock_ae_oscillation_le_harmonicReplacement hDom v w
      (volumeAverage U u.toFun) _ hv htrace
      ((ae_restrict_mem hDom.isOpen.measurableSet).mono fun x hx => hOsc x (hQ hx))
  · have hscale : (3 : ℝ) ^ (-n) = 3 * ((3 : ℝ) ^ k)⁻¹ := by
      calc
        _ = (3 : ℝ) ^ (1 + -k) := by
          congr 1
          dsimp only [k]
          omega
        _ = _ := by rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, zpow_neg]
    rw [hscale, mul_assoc]
    refine (mul_le_mul_of_nonneg_left herror (by norm_num)).trans ?_
    dsimp only [C]
    nlinarith only [mul_nonneg (mul_nonneg hCr hK) hB, mul_nonneg (mul_nonneg hCr hCf) hδ]

end SpontaneousStochasticity.LocalBlock
