module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! # Multiplication on probability-space (L^2) by a bounded operator field -/

public section

namespace SpontaneousStochasticity.Gain

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω}

private theorem memLp_comparison_operator_apply {K : Ω → H →L[ℝ] H}
    (hK : StronglyMeasurable K) {C : ℝ} (hC : ∀ ω, ‖K ω‖ ≤ C) (f : Lp H 2 μ) :
    MemLp (fun ω => K ω (f ω)) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := C) ?_ (Eventually.of_forall fun ω => ?_)
  · exact ((ContinuousLinearMap.id ℝ (H →L[ℝ] H)).continuous₂
      |>.comp_stronglyMeasurable (hK.prodMk (Lp.stronglyMeasurable f))).aestronglyMeasurable
  · exact ((K ω).le_opNorm (f ω)).trans (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _))

/-- The (L^2) operator induced by a uniformly bounded measurable operator field. -/
noncomputable def comparisonBoundedMultiplier {K : Ω → H →L[ℝ] H}
    (hK : StronglyMeasurable K) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ ω, ‖K ω‖ ≤ C) :
    Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  let v (f : Lp H 2 μ) := memLp_comparison_operator_apply hK hC f
  let L : Lp H 2 μ →ₗ[ℝ] Lp H 2 μ :=
    { toFun := fun f => (v f).toLp (fun ω => K ω (f ω))
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (v (f + g)), Lp.coeFn_add f g, Lp.coeFn_add
          ((v f).toLp _) ((v g).toLp _), MemLp.coeFn_toLp (v f), MemLp.coeFn_toLp (v g)]
          with ω hfg hsum hadd hf hg
        rw [hfg, hsum, hadd]
        simp only [Pi.add_apply, hf, hg, map_add]
      map_smul' := fun r f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (v (r • f)), Lp.coeFn_smul r f,
          Lp.coeFn_smul r ((v f).toLp _), MemLp.coeFn_toLp (v f)] with ω hrf hsmul hmul hf
        simp only [RingHom.id_apply, hrf, hsmul, hmul, Pi.smul_apply, hf, map_smul] }
  L.mkContinuous C fun f => by
    change ‖(v f).toLp (fun ω => K ω (f ω))‖ ≤ C * ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def f]
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2)
      (g := fun ω => f ω) ((v f).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ((K ω).le_opNorm (f ω)).trans
        (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)))
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top f)) h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀] using hh

/-- The bounded multiplier agrees almost everywhere with the pointwise action. -/
theorem comparisonBoundedMultiplier_ae {K : Ω → H →L[ℝ] H}
    (hK : StronglyMeasurable K) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ ω, ‖K ω‖ ≤ C) (f : Lp H 2 μ) :
    ((comparisonBoundedMultiplier hK hC₀ hC f : Lp H 2 μ) : Ω → H) =ᵐ[μ]
      fun ω => K ω (f ω) := by
  unfold comparisonBoundedMultiplier
  exact MemLp.coeFn_toLp (memLp_comparison_operator_apply hK hC f)

/-- A uniform pointwise bound also bounds the operator norm of the multiplier. -/
theorem norm_comparisonBoundedMultiplier_le {K : Ω → H →L[ℝ] H}
    (hK : StronglyMeasurable K) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ ω, ‖K ω‖ ≤ C) :
    ‖comparisonBoundedMultiplier (μ := μ) hK hC₀ hC‖ ≤ C := by
  unfold comparisonBoundedMultiplier
  exact LinearMap.mkContinuous_norm_le _ hC₀ _

end SpontaneousStochasticity.Gain
