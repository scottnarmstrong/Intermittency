module

public import SpontaneousStochasticity.Omit.BoxAverage
public import SpontaneousStochasticity.Omit.LocalFluxBound
public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Diffstat.Gradients
public import Homogenization.PDE.Harmonic
import SpontaneousStochasticity.Omit.BoxFlux
import Homogenization.Internal.Ch02.Adapters
import SpontaneousStochasticity.Omit.LocalRealization
import SpontaneousStochasticity.Composite.BlockGauges
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The physical box residual as a stationary observable -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.BadEvents
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Blocks Grad Diffstat CoarseObservables
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem omission_origin_center (d : ℕ) (n : ℤ) :
    cubeBasePoint (originCube d n) = 0 := by
  funext i
  change ((0 : ℤ) : ℝ) * (3 : ℝ) ^ n = 0
  simp

private theorem omission_origin_box {d : ℕ} (n : ℤ) :
    openCubeSet (originCube d n) = openCube (0 : Vec d) ((3 : ℝ) ^ n) := by
  rw [Composite.composite_openCubeSet_eq]
  rw [omission_origin_center]
  rfl

/-- The box average of the full gradient is its slope plus the averaged correction. -/
theorem omissionBoxFullGradient_toVec_ae (hP : ShellLaw d gamma cstar P)
    (n : ℤ) (e : Vec d) (F : ShellGradientL2 P) :
    ∀ᵐ ω ∂P.toMeasure, (HilbertVec.ofVec e + omissionBoxAverage hP n F ω).toVec =
      volumeAverageVec (openCube (0 : Vec d) ((3 : ℝ) ^ n))
        (fun x => e + (shellRealization F ω x).toVec) := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have hs : 0 < (3 : ℝ) ^ n := by positivity
  have hQ : volume Q = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) := Classical.volume_openCube_side _ hs
  have hv : (volume Q).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hQ.trans_ne (ENNReal.ofReal_pos.mpr (pow_pos hs d)).ne')
      (hQ.trans_ne ENNReal.ofReal_ne_top)).ne'
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (hQ.trans_ne ENNReal.ofReal_ne_top)
  filter_upwards [omissionBoxAverage_toVec_ae hP n F, ae_memLp_two_shellRealization hP
    (Lp.stronglyMeasurable F).measurable (Lp.memLp F) (volume.restrict Q)] with ω he hω
  have hi := ((HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' hω).integrable
    (by norm_num)
  change e + (omissionBoxAverage hP n F ω).toVec = _
  rw [he]
  funext i
  have hm : Integrable (fun x => (shellRealization F ω x).toVec i) (volume.restrict Q) :=
    (ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hi
  change e i + (volume Q).toReal⁻¹ * (∫ x in Q, (shellRealization F ω x).toVec i) =
    (volume Q).toReal⁻¹ * (∫ x in Q, e i + (shellRealization F ω x).toVec i)
  rw [integral_add (integrable_const _) hm, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_add]
  field_simp

private theorem omission_box_true_flux_ae (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν : ℝ) (n : ℤ) (e : Vec d) (F J : ShellGradientL2 P)
    (hJ : (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) :
    ∀ᵐ ω ∂P.toMeasure, (omissionBoxAverage hP n J ω).toVec =
      volumeAverageVec (openCube (0 : Vec d) ((3 : ℝ) ^ n)) (fun x =>
        matVecMul (ν • (1 : Mat d) + κ ω x) (e + (shellRealization F ω x).toVec)) := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have hQ : volume Q = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (hQ.trans_ne ENNReal.ofReal_ne_top)
  filter_upwards [omissionBoxAverage_toVec_ae hP n J,
    ae_ae_shellRealization_congr hP hJ] with ω hb hω
  rw [hb]
  funext i
  unfold volumeAverageVec volumeAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hω] with x hx
  rw [hx]
  change ((shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    (ShellField.translateSequence x ω)).toVec) i = _
  rw [shellSkewFlux_toVec, hκ.2.2.2.1, zero_add]
  rfl

/-- The normalized centered flux residual, expressed using the stationary
box averages of the original flux and gradient. -/
@[expose] noncomputable def omissionBoxResidual (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ n : ℤ) (e : Vec d)
    (F J : ShellGradientL2 P) (ω : ShellSequence d) : HilbertVec d :=
  let σ := (effectiveDiffusivity P hP m ν : ℝ)
  let G := HilbertVec.ofVec e + omissionBoxAverage hP n F ω
  σ⁻¹ • omissionBoxAverage hP n J ω -
    shellSkewOperator (normalizedUpperBlock P hP ν m h h₀) ω G - G

/-- On the regular event, the stationary observable is exactly the
physical recentered residual used in the response lemma. -/
theorem omissionBoxResidual_toVec_ae (hP : ShellLaw d gamma cstar P)
    (hg : 0 < gamma) (ν : {v : ℝ // 0 < v}) (m h h₀ n : ℤ)
    (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (e : Vec d) {ρ : ℝ}
    (hκ : IsStationarySkewField P (fun ω x =>
      retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ)
    (J : ShellGradientL2 P)
    (hJ : let F := stationaryCorrection hP hκ ν e
      (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
        shellSkewFlux ν (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x)
          (fun ω => HilbertVec.ofVec e + F ω)) :
    let F := stationaryCorrection hP hκ ν e
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let Q := originCube d n
    ∀ᵐ ω ∂P.toMeasure, ∃ u : H1Function (openCubeSet Q),
      u.grad = (fun x => e + (shellRealization F ω x).toVec) ∧
      IsAHarmonicGradient (fun x => ν.1 • (1 : Mat d) +
        retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) (openCubeSet Q) u.grad ∧
      (omissionBoxResidual hP ν m h h₀ n e F J ω).toVec =
        σ⁻¹ • (averageVec (cubeDomain Q) (fun x => matVecMul
          ((omissionCenteredCoeffOn ν m h h₀ ω Q).toCoeffField x) (u.grad x)) -
            σ • averageVec (cubeDomain Q) u.grad) := by
  intro F σ Q
  let κ : ShellSequence d → Vec d → Mat d := fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
  have hr : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hr, omissionBoxFullGradient_toVec_ae hP n e F,
    omission_box_true_flux_ae hP hκ ν.1 n e F J hJ,
    ae_omission_stationary_gradient_on_boxes hP hκ ν e] with ω hω hG hΦ hu
  obtain ⟨v, hv⟩ := hu
  obtain ⟨u, _, hu, hH⟩ := hv Q
  refine ⟨u, hu, hH, ?_⟩
  let j : OmegaReg d gamma := ⟨ω, hω⟩
  let a := omissionCenteredCoeffOn ν m h h₀ ω Q
  let A := coefficientCutoff ν.1 m (Gauge.cutoffSampleOfOmegaReg hg j)
  let B := normalizedUpperBlock P hP ν m h h₀ ω
  let U := openCubeSet Q
  have hU : U = openCube (0 : Vec d) ((3 : ℝ) ^ n) := omission_origin_box n
  have hz : cubeBasePoint Q = 0 := omission_origin_center d n
  have hscale (x : Vec d) : σ • B x = finiteShellIncrement ω (m + h₀) (m + h) x := by
    change σ • (σ⁻¹ • _) = _
    rw [smul_smul, mul_inv_cancel₀ (effectiveDiffusivity P hP m ν).2.ne', one_smul]
  have ha (x : Vec d) : a.toCoeffField x = A x + σ • (B x - B 0) := by
    rw [omissionCenteredCoeffOn_apply hg ν m h h₀ hh₀ hh j Q, hz, smul_sub, hscale, hscale]
  have hneutral (x : Vec d) : ν.1 • (1 : Mat d) + κ ω x = A x + σ • B x := by
    rw [← neutralBlockCoefficient_eq_retained hg ν.1 m h h₀ hh₀ hh j x]
    exact neutralBlockCoefficient_eq_normalized P hP ν hg m h h₀ j x
  have hi : ∀ i, IntegrableOn (fun y => u.grad y i) U := by
    intro i
    let : IsFiniteMeasure (volume.restrict U) :=
      (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    exact (u.gradMemL2 i).integrable (by norm_num)
  have hf : ∀ i, IntegrableOn (fun y => matVecMul (A y + σ • (B y - B 0)) (u.grad y) i) U := by
    intro i
    let : IsFiniteMeasure (volume.restrict U) :=
      (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    have haEll : IsAEEllipticFieldOn a.lam a.Lam U a.toCoeffField :=
      ⟨a.measurableSet, a.aeStronglyMeasurable, a.aeElliptic⟩
    have hh := haEll.memVectorL2_matVecMul u.grad_memVectorL2
    change Integrable _ (volumeMeasureOn U)
    simpa only [ha] using (hh.eval i).integrable (by norm_num)
  have hid := omission_box_flux_identity A B 0 u.grad 0 0 σ n
    (by rwa [← hU]) (by rwa [← hU])
  dsimp only at hid
  simp only [Pi.zero_apply, sub_zero, matVecMul_zero, add_zero] at hid
  rw [← hU] at hG hΦ hid
  change u.grad = (fun x => e + (shellRealization F ω x).toVec) at hu
  rw [← hu] at hG
  have hflux : (omissionBoxAverage hP n J ω).toVec =
      volumeAverageVec U (fun x => matVecMul (A x + σ • B x) (u.grad x)) := by
    refine hΦ.trans (congrArg (volumeAverageVec U) ?_)
    funext x
    rw [congrFun hu x]
    exact congrArg (fun M => matVecMul M (e + (shellRealization F ω x).toVec)) (hneutral x)
  simp_rw [← ha] at hid
  change σ⁻¹ • (omissionBoxAverage hP n J ω).toVec -
    (shellSkewOperator (normalizedUpperBlock P hP ν m h h₀) ω
      (HilbertVec.ofVec e + omissionBoxAverage hP n F ω)).toVec -
      (HilbertVec.ofVec e + omissionBoxAverage hP n F ω).toVec = _
  rw [show (shellSkewOperator (normalizedUpperBlock P hP ν m h h₀) ω
      (HilbertVec.ofVec e + omissionBoxAverage hP n F ω)).toVec =
    matVecMul (B 0) ((HilbertVec.ofVec e + omissionBoxAverage hP n F ω).toVec) from rfl, hG, hflux, hid]
  change _ = σ⁻¹ • (volumeAverageVec U (fun x => matVecMul (a.toCoeffField x) (u.grad x)) -
    σ • volumeAverageVec U u.grad)
  rw [show matVecMul (σ • (1 : Mat d)) (volumeAverageVec U u.grad) =
      σ • volumeAverageVec U u.grad by simp [smul_matVecMul, matVecMul_one],
    smul_matVecMul, smul_add, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (effectiveDiffusivity P hP m ν).2.ne', one_smul, one_smul]
  abel

end SpontaneousStochasticity.Omit
