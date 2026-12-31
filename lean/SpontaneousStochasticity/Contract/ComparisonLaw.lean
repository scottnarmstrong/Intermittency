module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.Book.Ch05.Theorems.Section57.UniformEllipticityBridge
import SpontaneousStochasticity.Grad.SkewCoefficientSymmetry
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
import Algsuperdiff.Section3.Annealed.RestrictionBridge
import Homogenization.Book.Ch05.Theorems.Section54.GoodScale.ScalarBounds
import Homogenization.Probability.RegCoeffField.EllipticSupport

/-! # Uniform ellipticity of spatially rescaled comparison laws -/

public section

namespace SpontaneousStochasticity.Contract

open Homogenization Homogenization.Book MeasureTheory ProbabilityTheory Grad Blocks
open scoped Matrix.Norms.Elementwise Pointwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
variable {κ : ShellSequence d → Vec d → Mat d} {ρ ν : ℝ}

private theorem contraction_restriction_comap_le
    (hk : IsStationarySkewField P κ ρ) (ν : ℝ) (k : ℤ)
    (U : Set (Vec d)) (hU : MeasurableSet U) :
    let r : ℝ := ((3 : ℝ) ^ k)⁻¹
    let A := fun ω => dilateReg k (skewRegCoeff ν (shellSkewContinuous hk.2.1 ω))
    MeasurableSpace.comap A (RestrictionSigmaR U hU) ≤ skewRestrictionSigma κ (r • U) := by
  intro r A
  let m := skewRestrictionSigma κ (r • U)
  rw [RestrictionSigmaR, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change @Measurable _ _ m _ (restrictReg U hU ∘ A)
  have heval (x : U) (i j : Fin d) : @Measurable _ _ m _ (fun ω => A ω x i j) := by
    let y : ↥(r • U) := ⟨r • (x : Vec d), x, x.2, rfl⟩
    have hm : @Measurable _ _ m MeasurableSpace.pi
        (fun (ω : ShellSequence d) (x : ↥(r • U)) => κ ω x) :=
      measurable_iff_comap_le.mpr le_rfl
    have hv : @Measurable _ _ m _ (fun ω => κ ω (r • (x : Vec d))) :=
      (measurable_pi_apply y).comp hm
    have hκ : @Measurable _ _ m _ (fun ω => κ ω (r • (x : Vec d)) i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hv)
    change @Measurable _ _ m _ (fun ω => ((ν • (1 : Mat d)) i j + κ ω (r • (x : Vec d)) i j))
    exact measurable_const.add hκ
  apply measurable_into_regCoeffField'
  · intro x i j
    by_cases hx : x ∈ U
    · simpa only [Function.comp_apply, restrictReg_apply_entry, Set.indicator_of_mem hx]
        using heval ⟨x, hx⟩ i j
    · simp only [Function.comp_apply, restrictReg_apply_entry, Set.indicator_of_notMem hx]
      exact measurable_const
  · intro i j φ hφ
    have hcont (ω : ShellSequence d) : Continuous (fun x : U => A ω x i j) := by
      have h := (hk.2.1 ω).comp (continuous_const_smul r)
      exact (continuous_const.add ((continuous_apply j).comp ((continuous_apply i).comp h))).comp
        continuous_subtype_val
    have hjoint := measurable_uncurry_of_continuous_of_measurable
      (u := fun x : U => fun ω => A ω x i j) hcont (fun x => heval x i j)
    have hprod := (hjoint.comp measurable_swap).mul
      ((hφ.1.comp measurable_subtype_coe).comp measurable_snd)
    have he (ω : ShellSequence d) :
        entryTestR i j φ (restrictReg U hU (A ω)) =
          ∫ x : U, A ω x i j * φ x ∂volume.comap Subtype.val := by
      unfold entryTestR
      simp only [restrictReg_apply_entry, ← Set.indicator_mul_left, integral_indicator hU]
      exact (integral_subtype_comap hU (fun x => A ω x i j * φ x)).symm
    have : SigmaFinite (volume.comap (Subtype.val : U → Vec d)) :=
      SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by rw [map_comap_subtype_coe hU]; infer_instance)
    simpa only [Function.comp_apply, he, Pi.mul_apply, Function.uncurry_apply_pair,
      Prod.swap_prod_mk] using hprod.stronglyMeasurable.integral_prod_right'.measurable

private theorem contraction_dilated_unitRange
    (hk : IsStationarySkewField P κ ρ) (ν : ℝ) (k : ℤ)
    (hrange : ρ ≤ ((3 : ℝ) ^ k)⁻¹) :
    Ch04.RestrictionUnitRangeDependentLaw (Measure.map (dilateReg k) (shellSkewCoeffLaw P ν hk)) := by
  intro U V hU hV hUV
  let r : ℝ := ((3 : ℝ) ^ k)⁻¹
  have hr : 0 < r := by dsimp only [r]; positivity
  let A := fun ω => dilateReg k (skewRegCoeff ν (shellSkewContinuous hk.2.1 ω))
  have hm : Measurable (fun ω => skewRegCoeff ν (shellSkewContinuous hk.2.1 ω)) :=
    (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hk)
  have hA : Measurable A := (measurable_dilateReg k).comp hm
  rw [shellSkewCoeffLaw, Measure.map_map (measurable_dilateReg k) hm]
  apply (Algsuperdiff.Probability.indep_comap_iff_indep_map hA.aemeasurable
    (restrictionSigmaR_le U hU) (restrictionSigmaR_le V hV)).mp
  have hI := hk.2.2.2.2.2.2.2 (r • U) (r • V)
    (hU.const_smul_of_ne_zero hr.ne') (hV.const_smul_of_ne_zero hr.ne') (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hnorm : ‖x - y‖ ≤ Ch02.vecNorm (x - y) := by
        rw [pi_norm_le_iff_of_nonneg (Ch02.vecNorm_nonneg _)]
        intro i
        simpa only [Ch02.vecNorm] using PiLp.norm_apply_le
          (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) i
      have hone : 1 ≤ Ch02.vecNorm (x - y) :=
        ((dist_eq_norm x y ▸ hUV hx hy) : 1 ≤ ‖x - y‖).trans hnorm
      rw [← smul_sub, Ch05.Section54.GoodScale.vecNorm_smul, abs_of_pos hr]
      exact hrange.trans (le_mul_of_one_le_right hr.le hone))
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hI (contraction_restriction_comap_le hk ν k U hU))
    (contraction_restriction_comap_le hk ν k V hV)

/-- Dilating a bounded stationary skew law past its dependence range gives a
unit-range, uniformly elliptic law for the Chapter 5 convergence theorem. -/
theorem contraction_dilated_comparison_law
    (hP : ShellLaw d gamma cstar P) (hk : IsStationarySkewField P κ ρ)
    (hν : 0 < ν) (k : ℤ) (hrange : ρ ≤ ((3 : ℝ) ^ k)⁻¹)
    (K : ℝ) (hK : ∀ ω x, ‖κ ω x‖ ≤ K) :
    let μ := Measure.map (dilateReg k) (shellSkewCoeffLaw P ν hk)
    let Λ := ((d : ℝ) * (d : ℝ) * (ν + K) ^ 2 + ν ^ 2) / ν
    Ch04.RestrictionLawCarrier μ ∧ Ch04.RestrictionStructuralLaw μ ∧
      Ch05.Section57.UniformEllipticityBounds μ ν Λ := by
  intro μ Λ
  let r : ℝ := ((3 : ℝ) ^ k)⁻¹
  let A := fun ω => dilateReg k (skewRegCoeff ν (shellSkewContinuous hk.2.1 ω))
  have hm : Measurable (fun ω => skewRegCoeff ν (shellSkewContinuous hk.2.1 ω)) :=
    (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hk)
  have hA : Measurable A := (measurable_dilateReg k).comp hm
  have hmap : μ = P.toMeasure.map A := Measure.map_map (measurable_dilateReg k) hm
  have hprob : IsProbabilityMeasure μ := hmap ▸
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hΛ : ν ≤ Λ := by
    apply (le_div_iff₀ hν).2
    have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg d))
      (sq_nonneg (ν + K))
    linarith only [hh]
  have hUE : Ch05.Section57.UniformEllipticityBounds μ ν Λ := by
    refine ⟨hν, hΛ, ?_⟩
    simp only [Ch04.AEEllipticOn]
    rw [hmap, ae_map_iff hA.aemeasurable (measurableSet_forall_openCubeSet_isAEEllipticFieldOn ν Λ)]
    refine Filter.Eventually.of_forall fun ω Q => ?_
    apply (isAEEllipticFieldOn_carrier_iff (isOpen_openCubeSet Q).measurableSet ν Λ (A ω)).2
    exact Filter.Eventually.of_forall fun x =>
      CoarseObservables.cutoff_ellipticMatrix ν hν K (κ ω (r • x))
        (hk.2.2.1 ω (r • x)) (hK ω (r • x))
  refine ⟨⟨hprob, hUE.toAELocallyUniformlyEllipticLaw⟩, ⟨?_, ?_, ?_, ?_⟩, hUE⟩
  · intro z
    have he : translateReg (intVecToRealVec z) ∘ dilateReg k =
        dilateReg k ∘ translateReg (r • intVecToRealVec z) := by
      funext a
      apply RegCoeffField.ext
      intro x
      simp only [Function.comp_apply, translateReg_apply, dilateReg_apply, smul_add, r]
    dsimp only [μ]
    rw [Measure.map_map (measurable_translateReg _) (measurable_dilateReg k), he,
      ← Measure.map_map (measurable_dilateReg k) (measurable_translateReg _),
      shellSkewCoeffLaw_stationary hP ν hk]
  · exact contraction_dilated_unitRange hk ν k hrange
  · intro R hR
    have he : rotateReg R hR ∘ dilateReg k = dilateReg k ∘ rotateReg R hR := by
      funext a
      apply RegCoeffField.ext
      intro x
      simp only [Function.comp_apply, rotateReg_apply, dilateReg_apply, matVecMul_smul]
    dsimp only [μ]
    rw [Measure.map_map (measurable_rotateReg R hR) (measurable_dilateReg k), he,
      ← Measure.map_map (measurable_dilateReg k) (measurable_rotateReg R hR),
      shellSkewCoeffLaw_isotropic ν hk R hR]
  · change Measure.map adjointReg μ = μ
    have he : adjointReg (d := d) ∘ dilateReg k = dilateReg k ∘ adjointReg := by
      funext a
      apply RegCoeffField.ext
      intro x
      simp only [Function.comp_apply, adjointReg_apply, dilateReg_apply]
    dsimp only [μ]
    rw [Measure.map_map measurable_adjointReg (measurable_dilateReg k), he,
      ← Measure.map_map (measurable_dilateReg k) measurable_adjointReg,
      shellSkewCoeffLaw_adjoint ν hk]

end SpontaneousStochasticity.Contract
