module

public import SpontaneousStochasticity.Reinsert.Close.PhysicalCaccioppoli
public import SpontaneousStochasticity.Reinsert.Close.CutoffCaccioppoliMoments
public import SpontaneousStochasticity.Reinsert.Close.JointFields
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Blocks.CutoffMoments
import Mathlib.MeasureTheory.Integral.Prod
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Book.Ch04.CoeffFamily

/-! # The order-eight energy readout of the forced cutoff equation -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory Interfaces Grad Blocks
open Gauge Radial FractionalNecas Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_caccioppoli_cutoff_family_eq {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (ν : {v : ℝ // 0 < v}) (m : ℤ)
    (z : Vec d) (ω : OmegaReg d γ) (Q : TriadicCube d) (x : Vec d) :
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP m
    let a := Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω.1)
    (a.coeffOn Q).toCoeffField x = coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) (x + z) ∧
      symmPart ((a.coeffOn Q).toCoeffField x) = scalarMatrix ν.1 := by
  intro hκ a
  let k := retainedShellSum m ∅ ∅ (ShellField.translateSequence z ω.1) x
  have he : (a.coeffOn Q).toCoeffField x = ν.1 • (1 : Mat d) + k := by
    unfold a Defect.finiteRangeCoeffFamily
    rw [Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
      Ch04.coeffOnOfAEEllipticOn_toCoeffField]
    rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [coefficientCutoff_apply, ← retainedShellSum_eq_abk_cutoff hg]
    exact congrArg (ν.1 • (1 : Mat d) + ·) ((retainedShellSum_translate m ∅ ∅ ω.1 z x))
  · have hs : k.transpose = -k := retainedShellSum_skew m ∅ ∅ _ x
    rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, hs]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, scalarMatrix]
    ring

/-- Under the cutoff equation, the actual stationary correction energy
has its order-eight moment from the order-ten oscillation and load.
The constants apply on the regular law in either orientation. -/
theorem exists_reinsertion_first_energy_readout (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (adjoint : Bool),
    let j := m + 2
    let U := openCube z ((3 : ℝ) ^ j)
    let Q := openCube z ((3 : ℝ) ^ m)
    let η := necasCubeMeasure z ((3 : ℝ) ^ j)
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let A ω := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    ∀ (w : OmegaReg d γ → H1Function U) (g v : OmegaReg d γ → Vec d → Vec d),
    Measurable (Function.uncurry v) →
    let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    (∀ᵐ ω ∂μ, IsDivFormWeakSolutionOn (A ω) U (w ω) (g ω) ∧
      (w ω).grad =ᵐ[volume.restrict U] v ω) →
    (∀ᵐ ω ∂μ, MemLp (fun x => HilbertVec.ofVec (g ω x)) 2 η ∧
      MemLp (cubeEuclideanWspKernel s FiniteLpExponent.two (g ω)) 2 (η.prod (volume.restrict U))) →
    let O (ω : OmegaReg d γ) := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (w ω).toFun
    let L (ω : OmegaReg d γ) := (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (3 / 8 * (j : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two (g ω)) 2 (η.prod (volume.restrict U))
    MemLp O 10 μ → MemLp L 10 μ →
    let D (ω : OmegaReg d γ) := Energy.blockNormalizedEnergy ν.1 σ Q (v ω)
    MemLp D 8 μ ∧ eLpNorm D 8 μ ≤ ENNReal.ofReal C * (eLpNorm O 10 μ + eLpNorm L 10 μ) := by
  obtain ⟨C₀, hC₀, HE⟩ := exists_reinsertion_physical_caccioppoli d
  obtain ⟨C₁, γ₀, hC₁, hg₀, h32, HC⟩ := exists_reinsertion_cutoff_caccioppoli_moment d cstar hcstar
  refine ⟨C₀ * C₁, γ₀, mul_nonneg hC₀ hC₁.le, hg₀, h32, ?_⟩
  intro γ hg hγ P hP ν m z adjoint j U Q η μ T σ A w g v hv s hW hF O L hO hL D
  let a₀ (ω : ShellSequence d) := Defect.finiteRangeCoeffFamily
    (retainedShellSum_cutoff_isStationarySkewField hP m) ν (ShellField.translateSequence z ω)
  let a (ω : OmegaReg d γ) := a₀ (T ω).1
  let Q₀ := originCube d j
  let M₀ (ω : ShellSequence d) := 1 + relativeCoarseEllipticity Q₀ (a₀ ω) (1 / 32)
    (effectiveDiffusivity P hP m ν)
  let S₀ (ω : ShellSequence d) := M₀ ω ^ 2
  let M (ω : OmegaReg d γ) := M₀ (T ω).1
  let S (ω : OmegaReg d γ) := ENNReal.ofReal (S₀ (T ω).1)
  have hpres := reinsertion_regular_orientation_preserving P hP adjoint
  obtain ⟨hS₀, hS₀n⟩ := HC γ hg hγ P hP ν m z
  have hS₀' : MemLp S₀ 40 P.toMeasure := hS₀
  obtain ⟨hSr, hSrn⟩ := reinsertion_ofReal_moment (hS₀'.comp_measurePreserving hpres)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hSn : eLpNorm S 40 μ ≤ ENNReal.ofReal C₁ :=
    hSrn.trans_le ((eLpNorm_comp_measurePreserving hS₀'.aestronglyMeasurable hpres).trans_le hS₀n)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hm : Measurable (fun ω => ∫ x in Q, ‖HilbertVec.ofVec (v ω x)‖ ^ 2) :=
    (((HilbertVec.ofVecL d).continuous.measurable.comp hv).norm.pow_const (2 : ℕ)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  have hD : AEMeasurable D μ := by
    change AEMeasurable (fun ω => Real.sqrt (ν.1 / σ) * Real.sqrt ((volume Q).toReal⁻¹ *
      ∫ x in Q, ‖HilbertVec.ofVec (v ω x)‖ ^ 2)) μ
    exact (hm.const_mul _ |>.sqrt |>.const_mul _).aemeasurable
  have hD0 (ω : OmegaReg d γ) : 0 ≤ D ω :=
    mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hO0 (ω : OmegaReg d γ) : 0 ≤ O ω :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  obtain ⟨hOp, hOn⟩ := reinsertion_ofReal_moment hO (Filter.Eventually.of_forall hO0)
  have hQU : Q ⊆ U := by
    change openCube z ((3 : ℝ) ^ m) ⊆ openCube z ((3 : ℝ) ^ j)
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (D ω) ≤ ENNReal.ofReal C₀ * S ω * (ENNReal.ofReal (O ω) + L ω) := by
    filter_upwards [hW, hF] with ω ⟨hw, hG⟩ ⟨hLω, hKω⟩
    have hc (x : Vec d) := reinsertion_caccioppoli_cutoff_family_eq hP hg ν m z (T ω) Q₀ x
    obtain ⟨hM, hU, hℓ⟩ := reinsertion_cutoff_caccioppoli_caps Q₀ (a ω) (effectiveDiffusivity P hP m ν)
    have H := HE m z (a ω) (A ω) ν.1 σ ν.2.le hσ (fun x => (hc x).1) (fun x => (hc x).2)
      (M ω) hM hU hℓ (w ω) (g ω) hw hLω hKω
    have he : D ω = Energy.blockNormalizedEnergy ν.1 σ Q (w ω).grad := by
      have hh := hG.filter_mono (ae_mono (Measure.restrict_mono_set volume hQU))
      unfold D Energy.blockNormalizedEnergy normalizedL2On volumeAverage
      rw [integral_congr_ae (hh.symm.mono fun _ he' => congrArg (fun x => ‖HilbertVec.ofVec x‖ ^ 2) he')]
    simpa only [he] using H
  obtain ⟨hp, hn⟩ := reinsertion_first_energy_moment S (fun ω => ENNReal.ofReal (O ω)) L D
    (ENNReal.ofReal C₀) ENNReal.ofReal_lt_top hSr hOp hL hD (Filter.Eventually.of_forall hD0) hpt
  refine ⟨hp, hn.trans ?_⟩
  rw [hOn, ENNReal.ofReal_mul hC₀]
  exact mul_le_mul_left (mul_le_mul_right hSn _) _

end SpontaneousStochasticity.Reinsert
