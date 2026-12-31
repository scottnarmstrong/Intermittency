module

public import SpontaneousStochasticity.LocalBlock.GoodCutoffData
public import SpontaneousStochasticity.LocalBlock.ChildGood
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.LocalBlock.WindowEnergy
import SpontaneousStochasticity.LocalBlock.PatchNorm
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-! # Energy of the harmonic Dirichlet remainder in the fine windows -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem localBlock_zeroFractionalKernel {d : ℕ} (j : ℤ) :
    let Q := originCube d j
    let s : FractionalOrder := ⟨3 / 8, by norm_num⟩
    MemCubeEuclideanFullWsp Q s FiniteLpExponent.two (0 : Vec d → Vec d) ∧
      cubeEuclideanWspESeminorm Q s FiniteLpExponent.two (0 : Vec d → Vec d) = 0 := by
  intro Q s
  have hz : cubeEuclideanWspKernel s FiniteLpExponent.two (0 : Vec d → Vec d) = 0 := by
    funext p
    simp [cubeEuclideanWspKernel_apply]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have heq : (fun _ : Vec d => HilbertVec.ofVec (0 : Vec d)) = 0 := by
      funext x
      exact WithLp.toLp_zero 2
    change MemLp (fun _ : Vec d => HilbertVec.ofVec (0 : Vec d)) _ _
    rw [heq]
    exact MemLp.zero
  · unfold MemCubeEuclideanWsp
    rw [hz]
    exact MemLp.zero
  · unfold cubeEuclideanWspESeminorm
    rw [hz, eLpNorm_zero]

/-- At every fine window meeting the child, the homogeneous remainder's
normalized energy is controlled by its value norm on the child
Dirichlet cube. The dimension factor is exactly the square-root volume
cost of the fine restriction. -/
theorem localBlock_homogeneousChildEnergy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (m k : ℤ) (hk : 2 ≤ k) (z : Vec d) (b : Bool) (Creg δ : ℝ),
      let σ := effectiveDiffusivity P hP m ν
      let j := m + k + 2
      let Q := openCube z ((3 : ℝ) ^ j)
      let A : CoeffField d := fun y => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) y
      ω.1 ∈ localBlock_childGood hP ν Creg δ 40 m k hk z →
      ∀ η : H1Function Q, IsDivFormWeakSolutionOn A Q η 0 →
      ∀ y : Vec d,
        (openCube y ((3 : ℝ) ^ m) ∩ openCube z ((3 : ℝ) ^ (m + k))).Nonempty →
        Interfaces.Common.blockNormalizedEnergy ν.1 σ.1 (openCube y ((3 : ℝ) ^ (m + 2))) η.grad ≤
          C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) *
            ((3 : ℝ) ^ (-(m + k)) * normalizedL2On Q η.toFun) := by
  obtain ⟨C, hC, henergy⟩ := localBlock_windowEnergy (d := d)
  let C₀ := C * (40 : ℝ) ^ (9 / 5 : ℝ)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro γ cstar P hP hγ ν ω m k hk z b Creg δ σ j Q A hgood η hη y hy
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure j z)
  have ht : ω.1 ∈ localBlock_goodEllipticitySet Q j z le_rfl m ν σ 40 := hgood.1.2
  obtain ⟨hUpper, hLower⟩ := localBlock_goodEllipticity_cutoff hP hγ Q j z le_rfl m ν ω 40 ht b
  let S := originCube d j
  let ω' := Gauge.cutoffSampleOfOmegaReg hγ
    (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
  let a := coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω'
  have he (y : Vec d) : (a.coeffOn S).toCoeffField (y - z) = A y :=
    (localBlock_cutoffFamily_coeffOn hP hγ ν ω m j z b y).1
  have hη' : IsDivFormWeakSolutionOn (fun y => (a.coeffOn S).toCoeffField (y - z)) Q η 0 := by
    intro t
    simpa only [he] using hη t
  obtain ⟨p, hp, hcover⟩ := localBlock_childEnergyPatches (d := d) m k hk z
  let U (i : Fin d → Fin 3) := openCube (p i) ((3 : ℝ) ^ (m + k))
  let V := openCube y ((3 : ℝ) ^ (m + 2))
  have hV : V ⊆ Q := localBlock_fineNeighbor_window_subset m k hk z y hy
  have hj₁ : j - 1 = m + k + 1 := by dsimp only [j]; omega
  have hj₂ : j - 2 = m + k := by dsimp only [j]; omega
  have hU (i : Fin d → Fin 3) : U i ⊆ Q := by
    refine Set.Subset.trans ?_ (hp i)
    dsimp only [U]
    rw [Classical.openCube_eq_supBall (p i) (by positivity),
      Classical.openCube_eq_supBall (p i) (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hvol : volume Q = ENNReal.ofReal (((3 : ℝ) ^ j) ^ d) :=
    Classical.volume_openCube_side z (by positivity)
  have hv₀ : 0 < volume Q := by rw [hvol, ENNReal.ofReal_pos]; positivity
  have hvfin : volume Q ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hvfin.lt_top⟩
  have hcent : normalizedL2On Q (fun x => η.toFun x - volumeAverage Q η.toFun) ≤ normalizedL2On Q η.toFun := by
    simpa only [sub_zero] using normalizedL2On_sub_average_le_sub_const hv₀ hvfin
      (η.memL2.integrable (by norm_num)) η.memL2.integrable_sq 0
  let f := fun x => Real.sqrt (ν.1 / σ.1) * euclideanNorm (η.grad x)
  have hnorm (W : Set (Vec d)) : normalizedL2On W f =
      Interfaces.Common.blockNormalizedEnergy ν.1 σ.1 W η.grad := by
    dsimp only [f, Interfaces.Common.blockNormalizedEnergy]
    rw [normalizedL2On_const_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [euclideanNorm_eq_norm_ofVec]
  have hg : MemLp f 2 (volume.restrict Q) := by
    dsimp only [f]
    simp only [euclideanNorm_eq_norm_ofVec]
    exact (((HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp' η.grad_memVectorL2).norm.const_mul _)
  let K := C₀ * ((3 : ℝ) ^ (-(m + k)) * normalizedL2On Q η.toFun)
  have hK : 0 ≤ K := mul_nonneg hC₀.le (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))
  have hpatch (i : Fin d → Fin 3) : normalizedL2On (U i) f ≤ K := by
    have hsym : ∀ᵐ x ∂volume.restrict (openCube (p i) ((3 : ℝ) ^ (j - 2))),
        symmPart ((a.coeffOn S).toCoeffField (x - z)) = scalarMatrix ν.1 :=
      Filter.Eventually.of_forall fun x => (localBlock_cutoffFamily_coeffOn hP hγ ν ω m j z b (x - z)).2
    have hp' : openCube (p i) ((3 : ℝ) ^ (j - 1)) ⊆ Q := by rw [hj₁]; exact hp i
    have hzero := localBlock_zeroFractionalKernel (d := d) j
    have hb := henergy j z (p i) a ν.1 σ.1 40 ν.2.le σ.2 (by norm_num)
      hUpper hLower hp' hsym η 0 hzero.1 hη'
    change _ ≤ C₀ * (((3 : ℝ) ^ j)⁻¹ *
      normalizedL2On Q (fun x => η.toFun x - volumeAverage Q η.toFun) +
        σ.1⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ)) *
          (cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two (0 : Vec d → Vec d)).toReal) at hb
    rw [hzero.2, ENNReal.toReal_zero, mul_zero, add_zero, hj₂] at hb
    rw [hnorm]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    rw [← zpow_neg]
    exact mul_le_mul
      (zpow_le_zpow_right₀ (by norm_num) (by dsimp only [j]; omega))
      hcent (normalizedL2On_nonneg _ _) (by positivity)
  have hpNorm := localBlock_patchNorm_le m k hk y p f K hK (hcover y hy)
    (fun i => hg.mono_measure (Measure.restrict_mono_set _ (hU i)))
    (hg.mono_measure (Measure.restrict_mono_set _ hV)) hpatch
  change normalizedL2On V f ≤ _ at hpNorm
  rw [hnorm] at hpNorm
  exact hpNorm.trans_eq (by dsimp only [K]; ring)

end SpontaneousStochasticity.LocalBlock
