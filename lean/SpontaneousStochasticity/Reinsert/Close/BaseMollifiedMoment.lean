module

public import SpontaneousStochasticity.Reinsert.MollifiedGradient
import SpontaneousStochasticity.Energy.KernelSupport
public import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Integral.Prod

/-! # The order-32 bound for the actual mollified gradient -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Radial MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

private theorem reinsertion_origin_grad_integral_eq {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (m : ℤ)
    (u : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ m))) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator u.toFun
    (∫ y in Q, radialMollifier ζ m (-y) • HilbertVec.ofVec (u.grad y)) =
      HilbertVec.ofVec (fun i => (fderiv ℝ M 0) (basisVec i)) := by
  intro Q M
  have ⟨hk, hkc, _⟩ := Energy.block_mollifier_origin_support m hζ hζc hζs
  have hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hker : MemLp (fun y => radialMollifier ζ m (-y)) ∞ (volume.restrict Q) :=
    hk.continuous.memLp_top_of_hasCompactSupport hkc _
  have hg := (HilbertVec.ofVecL d).comp_memLp' u.grad_memVectorL2
  have hmem : MemLp (fun y => radialMollifier ζ m (-y) • HilbertVec.ofVec (u.grad y)) 2
      (volume.restrict Q) := hker.smul hg
  have hi := hmem.integrable (by norm_num)
  apply PiLp.ext
  intro i
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  change L (∫ y in Q, radialMollifier ζ m (-y) • HilbertVec.ofVec (u.grad y)) = _
  rw [← L.integral_comp_comm hi]
  have H := reinsertion_radial_fderiv_eq_gradient_pairing ζ hζ hζc hζs m 0 i u
  change (∫ y in Q, radialMollifier ζ m (-y) * u.grad y i) =
    (fderiv ℝ M 0) (basisVec i)
  simpa only [zero_sub] using H.symm

/-- Testing the convolution derivative with the radial kernel transfers an
order-32 normalized oscillation bound to the averaged gradient at the origin,
as at sections/05-contraction.tex:329. -/
theorem exists_reinsertion_base_mollified_moment {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      (m : ℤ),
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      ∀ (u : Ω → H1Function Q) (g : Ω → Vec d → Vec d),
        Measurable (Function.uncurry g) →
        (∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volume.restrict Q] g ω) →
        let O := fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation Q (u ω).toFun
        MemLp O 32 μ →
        let V := fun ω => ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec (g ω y)
        MemLp V 32 μ ∧ eLpNorm V 32 μ ≤ ENNReal.ofReal C * eLpNorm O 32 μ := by
  obtain ⟨C, hC, HC⟩ := exists_reinsertion_mollified_gradient_bound ζ hζ hζc hζs
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ m Q u g hg hu O hO V
  have ⟨hk, _, hks⟩ := Energy.block_mollifier_origin_support m hζ hζc hζs
  have hkMeas : Measurable (fun y => radialMollifier ζ m (-y)) := hk.continuous.measurable
  have hgMeas : Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x))) :=
    (HilbertVec.ofVecL d).continuous.measurable.comp hg
  have hf : Measurable (Function.uncurry (fun ω x =>
      radialMollifier ζ m (-x) • HilbertVec.ofVec (g ω x))) :=
    (hkMeas.comp measurable_snd).smul hgMeas
  have hV : Measurable V := hf.stronglyMeasurable.integral_prod_right.measurable
  have hbound : ∀ᵐ ω ∂μ, ‖V ω‖ₑ ≤ ENNReal.ofReal C * ‖O ω‖ₑ := by
    filter_upwards [hu] with ω hw
    have hv : V ω = ∫ y in Q, radialMollifier ζ m (-y) • HilbertVec.ofVec ((u ω).grad y) := by
      have hset : (∫ y in Q, radialMollifier ζ m (-y) • HilbertVec.ofVec (g ω y)) = V ω :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (fun y hy => by
        have hzero : radialMollifier ζ m (-y) = 0 := by
          by_contra hn
          exact hy (hks (subset_tsupport (f := fun x => radialMollifier ζ m (-x)) hn))
        rw [hzero, zero_smul])
      rw [← hset]
      exact integral_congr_ae (hw.symm.mono fun y hy =>
        congrArg (fun a => radialMollifier ζ m (-y) • HilbertVec.ofVec a) hy)
    have hvb : ‖V ω‖ ≤ C * O ω := by
      rw [hv, reinsertion_origin_grad_integral_eq ζ hζ hζc hζs m (u ω)]
      simpa only [O, mul_assoc, Classical.normalizedCubeOscillation] using HC m 0 (u ω)
    have hO0 : 0 ≤ O ω :=
      mul_nonneg (by positivity) (normalizedL2On_nonneg Q _)
    rw [← ofReal_norm, Real.enorm_eq_ofReal hO0, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hvb
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 32 hV.aestronglyMeasurable hbound
  exact ⟨memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hO.eLpNorm_lt_top)), hn⟩

end SpontaneousStochasticity.Reinsert
