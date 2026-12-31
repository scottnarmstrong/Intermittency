module

public import SpontaneousStochasticity.Reinsert.CutoffFluxEstimate
import Mathlib.MeasureTheory.Integral.Prod
import Homogenization.Ambient.CoefficientFieldHilbert
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The order-ten normalized cutoff flux from the radial budget -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Radial FractionalNecas
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support Gauge CoarseObservables
open scoped ENNReal Convolution Matrix.Norms.Elementwise

/-- Averaging a product of jointly measurable matrix and vector fields. -/
theorem reinsertion_flux_integral_measurable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (Q : Set (Vec d)) {A : Ω → CoeffField d} (hA : Measurable (Function.uncurry A))
    {v : Ω → Vec d → Vec d} (hv : Measurable (Function.uncurry v)) {k : Vec d → ℝ} (hk : Measurable k) :
    Measurable (fun ω => ∫ x in Q, k x • HilbertVec.ofVec (matVecMul (A ω x) (v ω x))) := by
  let L (p : Ω × Vec d) := matToHilbertOperator d (A p.1 p.2)
  have hL : Measurable L := (matToHilbertOperator d).continuous.measurable.comp hA
  have hc : Continuous (fun p : (HilbertVec d →L[ℝ] HilbertVec d) × HilbertVec d => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hf : Measurable (Function.uncurry (fun ω x => k x •
      matToHilbertOperator d (A ω x) (HilbertVec.ofVec (v ω x)))) :=
    (hk.comp measurable_snd).smul (hc.measurable.comp
      (hL.prodMk ((HilbertVec.ofVecL d).continuous.measurable.comp hv)))
  have he (ω : Ω) (x : Vec d) : matToHilbertOperator d (A ω x) (HilbertVec.ofVec (v ω x)) =
      HilbertVec.ofVec (matVecMul (A ω x) (v ω x)) := by
    rw [matToHilbertOperator_apply]
    rfl
  simp_rw [← he]
  exact (hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict Q)).measurable

/-- The order-ten normalized flux defect in sections/05-contraction.tex:331
is controlled by the order-ten moment of the physical radial budget. -/
theorem exists_reinsertion_first_cutoff_flux_moment (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {γ cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (ν : {v : ℝ // 0 < v})
      (negative : Bool) (m : ℤ) (z : Vec d),
      let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
      let T : OmegaReg d γ → OmegaReg d γ := fun ω => if negative then negateOmegaReg ω else ω
      let k := m + 1
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      let r := (3 : ℝ) ^ k
      let Q := openCube z r
      let a := fun ω => coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
        (cutoffSampleOfOmegaReg hγ.1 (translateOmegaReg z (T ω))) (originCube d k)
      let A : OmegaReg d γ → CoeffField d :=
        fun ω => coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hγ.1 (T ω))
      Measurable (Function.uncurry A) →
      ∀ (w : OmegaReg d γ → H1Function Q) (g v : OmegaReg d γ → Vec d → Vec d),
      Measurable (Function.uncurry v) →
      (∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volume.restrict Q] v ω) →
      (∀ᵐ ω ∂μ, MemVectorL2 Q (g ω) ∧
        MemLp (fun x => HilbertVec.ofVec (g ω x)) 2 (necasCubeMeasure z r) ∧
        MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two (g ω)) 2
          ((necasCubeMeasure z r).prod (volume.restrict Q)) ∧
        IsDivFormWeakSolutionOn (A ω) Q (w ω) (g ω)) →
      let b := fun ω => radialPhysicalBudget z k (a ω) ν.1 σ (w ω) (g ω)
      MemLp b 10 μ →
      let R₂ := fun ω => σ⁻¹ • (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Q.indicator (fun x => HilbertVec.ofVec (matVecMul (A ω x - scalarMatrix σ) (v ω x)))) z
      MemLp R₂ 10 μ ∧ eLpNorm R₂ 10 μ ≤ C * eLpNorm b 10 μ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := exists_reinsertion_cutoff_flux_estimate d hd ζ hζ hζc hζn hζr hζs hζmass
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν negative m z μ T k σ r Q a A hA w g v hv hw hg b hb R₂
  let J (ω : OmegaReg d γ) (x : Vec d) := A ω x - scalarMatrix σ
  have hJ : Measurable (Function.uncurry J) := hA.sub_const _
  have hk : Measurable (fun x => radialMollifier ζ m (z - x)) := by
    change Measurable (fun x => (((3 : ℝ) ^ m) ^ d)⁻¹ * ζ (((3 : ℝ) ^ m)⁻¹ • (z - x)))
    exact (hζ.continuous.measurable.comp
      ((measurable_const.sub measurable_id).const_smul (((3 : ℝ) ^ m)⁻¹))).const_mul _
  have hQ : MeasurableSet Q := by
    change MeasurableSet (openCube z r)
    rw [Classical.openCube_eq_supBall z (by dsimp only [r]; positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hconv (f : Vec d → HilbertVec d) :
      (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator f) z =
        ∫ x in Q, radialMollifier ζ m (z - x) • f x := by
    rw [convolution_lsmul_swap, ← integral_indicator hQ]
    congr 1
    funext x
    by_cases hx : x ∈ Q
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, smul_zero]
  have hR : Measurable R₂ := by
    have H := reinsertion_flux_integral_measurable Q hJ hv hk
    have he : R₂ = fun ω => σ⁻¹ • ∫ x in Q, radialMollifier ζ m (z - x) •
        HilbertVec.ofVec (matVecMul (J ω x) (v ω x)) := funext fun ω =>
      congrArg (σ⁻¹ • ·) (hconv _)
    rw [he]
    exact H.const_smul σ⁻¹
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hbound : ∀ᵐ ω ∂μ, ‖R₂ ω‖ₑ ≤ C * ‖b ω‖ₑ := by
    filter_upwards [hw, hg] with ω hwω ⟨hg₀, hg₂, hgs, hgW⟩
    have hr₂ := HC P hP hγ ω ν negative m z (g ω) hg₀ hg₂ hgs (w ω) hgW
    have he : (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Q.indicator (fun x => HilbertVec.ofVec (matVecMul (J ω x) (v ω x)))) z =
        (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Q.indicator (fun x => HilbertVec.ofVec (matVecMul (J ω x) ((w ω).grad x)))) z := by
      rw [hconv, hconv]
      exact integral_congr_ae (hwω.symm.mono fun x hx =>
        congrArg (fun q => radialMollifier ζ m (z - x) • HilbertVec.ofVec (matVecMul (J ω x) q)) hx)
    change ‖σ⁻¹ • _‖ₑ ≤ _
    rw [enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hσ.le), ENNReal.ofReal_inv_of_pos hσ, he,
      enorm_eq_self]
    exact hr₂
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 10 hR.aestronglyMeasurable hbound
  exact ⟨memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top hC hb.eLpNorm_lt_top)), hn⟩

end SpontaneousStochasticity.Reinsert
