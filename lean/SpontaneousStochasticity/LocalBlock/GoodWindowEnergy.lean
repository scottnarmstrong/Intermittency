module

public import SpontaneousStochasticity.LocalBlock.GoodCutoffData
public import SpontaneousStochasticity.LocalBlock.WindowEnergy
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest

/-! # The energy readout of the parent ellipticity test -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- On a raw good ellipticity event, control the signed lower-cutoff
energy inside a patch. The input bounds refer to the oscillation and
fractional load on the same larger window. -/
theorem localBlock_goodWindowEnergy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (m j : ℤ) (z x : Vec d) (b : Bool) (T U₀ F₀ : ℝ),
      let σ := effectiveDiffusivity P hP m ν
      let S := originCube d j
      let Q := openCube z ((3 : ℝ) ^ j)
      let U := openCube x ((3 : ℝ) ^ (j - 2))
      let a : CoeffField d := fun y => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) y
      letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
        (CutoffRegularity.localDepth_isCompact_closure j z)
      0 ≤ T → 0 ≤ U₀ → 0 ≤ F₀ →
      ω.1 ∈ localBlock_goodEllipticitySet Q j z le_rfl m ν σ T →
      openCube x ((3 : ℝ) ^ (j - 1)) ⊆ Q →
      ∀ (w : H1Function Q) (g : Vec d → Vec d),
        IsDivFormWeakSolutionOn a Q w g →
        (∀ y ∈ Q, |w.toFun y - volumeAverage Q w.toFun| ≤ (3 : ℝ) ^ j * U₀) →
        MemCubeEuclideanFullWsp S ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
          (fun y => g (y + z)) →
        ENNReal.ofReal (σ.1⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) *
            cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
              (fun y => g (y + z)) ≤ ENNReal.ofReal F₀ →
        Interfaces.Common.blockNormalizedEnergy ν.1 σ.1 U w.grad ≤
          C * T ^ (9 / 5 : ℝ) * (U₀ + F₀) := by
  obtain ⟨C, hC, h⟩ := localBlock_windowEnergy (d := d)
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν ω m j z x b T U₀ F₀ σ S Q U a hT hU₀ hF₀ hgood hsub w g hw hOsc hg hFg
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure j z)
  let ω' := Gauge.cutoffSampleOfOmegaReg hγ
    (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
  let A := coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω'
  obtain ⟨hUpper, hLower⟩ := localBlock_goodEllipticity_cutoff hP hγ Q j z le_rfl m ν ω T hgood b
  have he (y : Vec d) : (A.coeffOn S).toCoeffField (y - z) = a y :=
    (localBlock_cutoffFamily_coeffOn hP hγ ν ω m j z b y).1
  have hsym : ∀ᵐ y ∂volume.restrict U,
      symmPart ((A.coeffOn S).toCoeffField (y - z)) = scalarMatrix ν.1 :=
    Filter.Eventually.of_forall fun y => (localBlock_cutoffFamily_coeffOn hP hγ ν ω m j z b (y - z)).2
  have hw' : IsDivFormWeakSolutionOn (fun y => (A.coeffOn S).toCoeffField (y - z)) Q w g := by
    intro t
    simpa only [he] using hw t
  have hest := h j z x A ν.1 σ.1 T ν.2.le σ.2 hT hUpper hLower hsub hsym w g hg hw'
  have hv : volume Q = ENNReal.ofReal (((3 : ℝ) ^ j) ^ d) :=
    Classical.volume_openCube_side z (by positivity)
  have hv₀ : 0 < volume Q := by rw [hv, ENNReal.ofReal_pos]; positivity
  have hvfin : volume Q ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hvfin.lt_top⟩
  have hQ : MeasurableSet Q := by
    dsimp only [Q]
    rw [Classical.openCube_eq_supBall z (by positivity)]
    exact measurableSet_ball
  have hvalue : ((3 : ℝ) ^ j)⁻¹ * normalizedL2On Q
      (fun y => w.toFun y - volumeAverage Q w.toFun) ≤ U₀ := by
    have hh := normalizedL2On_le_of_ae_abs_le hv₀ hvfin (by positivity)
      (w.memL2.sub (memLp_const (volumeAverage Q w.toFun)))
      ((ae_restrict_mem hQ).mono fun y hy => hOsc y hy)
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by field_simp)
  have hσ : 0 < σ.1 := σ.2
  have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFg
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hF₀] at hf
  exact hest.trans (mul_le_mul_of_nonneg_left (add_le_add hvalue hf) (by positivity))

end SpontaneousStochasticity.LocalBlock
