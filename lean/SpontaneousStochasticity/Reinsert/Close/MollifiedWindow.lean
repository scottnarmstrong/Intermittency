module

public import SpontaneousStochasticity.Reinsert.Close.FirstMollifiedSymmetry
public import SpontaneousStochasticity.Energy.MollifiedReadout
public import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Reinsert.StationaryWindowMoment
import SpontaneousStochasticity.Reinsert.Close.JointFields
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-! # The spatial order-two norm of a mollified correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Radial FractionalNecas Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Convolution

/-- The spatial window on the inner observation cube inherits the
probability moment at the origin on a common event. Here the local
potential may be selected on a separate sample carrier. -/
theorem reinsertion_mollified_window_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Ω → ShellSequence d) (hT : MeasurePreserving T μ P.toMeasure)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (m : ℤ)
    (F F₀ : ShellGradientL2 P) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
    let θ := necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ (m + 2))
    let W (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (-y) •
      (shellRealization F ω y - shellRealization F₀ ω y)
    MemLp W p P.toMeasure →
    ∀ w : Ω → H1Function Q,
      (∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volume.restrict Q] fun y =>
        (shellRealization F (T ω) y).toVec - (shellRealization F₀ (T ω) y).toVec) →
    let M ω := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator (w ω).toFun
    let N (ω : Ω) := eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ (M ω) x) (basisVec i))) 2 θ
    MemLp N p μ ∧ eLpNorm N p μ ≤ eLpNorm W p P.toMeasure := by
  intro Q θ W hW w hw M N
  let r := (3 : ℝ) ^ (m + 2)
  let V := openCube (0 : Vec d) r
  have hr : 0 < r := by dsimp only [r]; positivity
  have hθ : θ = ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict V :=
    necas_cube_measure_eq_restrict _ hr
  let : IsProbabilityMeasure θ := ⟨by
    rw [hθ, Measure.smul_apply, Measure.restrict_apply_univ, Classical.volume_openCube_side _ hr,
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩
  let f (ω : ShellSequence d) := F ω - F₀ ω
  have hf : Measurable f :=
    (Lp.stronglyMeasurable F).measurable.sub (Lp.stronglyMeasurable F₀).measurable
  have hks : Measurable (fun y => radialMollifier ζ m (-y)) :=
    (Energy.block_mollifier_origin_support m hζ hζc hζs).1.continuous.measurable
  have hm : Measurable (fun p : ShellSequence d × Vec d =>
      radialMollifier ζ m (-p.2) • shellRealization f p.1 p.2) :=
    (hks.comp measurable_snd).smul (measurable_shellRealization hf)
  have hWm : Measurable W := hm.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨hL, hLn⟩ := reinsertion_stationary_window_moment hP hWm θ hp hpt hW
  have hθV : ∀ᵐ x ∂θ, x ∈ V := by
    rw [hθ]
    apply Measure.ae_smul_measure_le _
    apply ae_restrict_mem
    change MeasurableSet (openCube (0 : Vec d) r)
    rw [Classical.openCube_eq_supBall 0 hr]
    exact Metric.isOpen_ball.measurableSet
  let N₀ (ω : ShellSequence d) := eLpNorm (shellRealization W ω) 2 θ
  have he : N =ᵐ[μ] N₀ ∘ T := by
    filter_upwards [hw] with ω hω
    apply eLpNorm_congr_ae
    filter_upwards [hθV] with x hx
    rw [Energy.block_mollified_gradient_readout m hζ hζc hζs (w ω) x hx]
    have hs := Energy.block_mollifier_buffered_support (ζ := ζ) m hζs hx
    have hz (y : Vec d) (hy : y ∉ Q) : radialMollifier ζ m (x - y) = 0 := by
      by_contra hf'
      exact hy (hs (subset_tsupport (f := fun z => radialMollifier ζ m (x - z)) hf'))
    have hX (y : Vec d) : HilbertVec.ofVec
          ((shellRealization F (T ω) y).toVec - (shellRealization F₀ (T ω) y).toVec) =
        shellRealization f (T ω) y := by
      change (HilbertVec.ofVecL d) (_ - _) = _
      rw [map_sub]
      exact congrArg₂ (· - ·)
        (HilbertVec.ofVec_toVec (shellRealization F (T ω) y))
        (HilbertVec.ofVec_toVec (shellRealization F₀ (T ω) y))
    change (∫ y, radialMollifier ζ m (x - y) • HilbertVec.ofVec ((w ω).grad y)) =
      shellRealization W (T ω) x
    have hTrans := reinsertion_mollified_translate ζ m f x (T ω)
    change (∫ y, radialMollifier ζ m (x - y) • shellRealization f (T ω) y) =
      shellRealization W (T ω) x at hTrans
    rw [← hTrans]
    calc
      _ = ∫ y in Q, radialMollifier ζ m (x - y) • HilbertVec.ofVec ((w ω).grad y) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)
          (fun y hy => by rw [hz y hy, zero_smul])).symm
      _ = ∫ y in Q, radialMollifier ζ m (x - y) • shellRealization f (T ω) y := by
        apply integral_congr_ae
        filter_upwards [hω] with y hy
        rw [hy, hX]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)
        (fun y hy => by rw [hz y hy, zero_smul])
  exact ⟨(hL.comp_measurePreserving hT).ae_eq he.symm,
    (eLpNorm_congr_ae he).trans_le
      ((eLpNorm_comp_measurePreserving hL.aestronglyMeasurable hT).trans_le hLn)⟩

end SpontaneousStochasticity.Reinsert
