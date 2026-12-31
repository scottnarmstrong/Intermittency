module

public import SpontaneousStochasticity.Gaussian.Tail.Energy
import SpontaneousStochasticity.Gaussian.Tail.PartialMoment
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! # Exponential moment of the matrix sheet energy

The finite sums use disjoint coordinate blocks for the ordered matrix entries.
Their moments multiply, and Fatou's lemma passes the bound to the box limit.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

variable {d : ℕ}

private def tailEntryNoise (p : Fin d × Fin d) (ω : GaussianNoiseIndex d → ℝ)
    (r : gaussianBasisIndex d) : ℝ :=
  ω (p.1, p.2, r)

private theorem measurable_tailEntryNoise (p : Fin d × Fin d) :
    Measurable (tailEntryNoise p) :=
  Measurable.of_eval fun r => measurable_pi_apply (p.1, p.2, r)

private theorem map_tailEntryNoise (p : Fin d × Fin d) :
    (noiseLaw (GaussianNoiseIndex d)).map (tailEntryNoise p) = noiseLaw (gaussianBasisIndex d) := by
  unfold noiseLaw tailEntryNoise
  exact Measure.map_infinitePi_infinitePi_of_inj
    (f := fun r : gaussianBasisIndex d => (p.1, p.2, r))
    (fun _ _ h => congrArg (fun q : GaussianNoiseIndex d => q.2.2) h)

private theorem iIndepFun_tailEntryNoise (d : ℕ) :
    iIndepFun (tailEntryNoise (d := d)) (noiseLaw (GaussianNoiseIndex d)) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_tailEntryNoise]
  simp_rw [map_tailEntryNoise]
  let e : (Fin d × Fin d) × gaussianBasisIndex d → GaussianNoiseIndex d :=
    fun p => (p.1.1, p.1.2, p.2)
  let c := MeasurableEquiv.curry (Fin d × Fin d) (gaussianBasisIndex d) ℝ
  have he : Function.Injective e := (Equiv.prodAssoc (Fin d) (Fin d) (gaussianBasisIndex d)).injective
  change (noiseLaw (GaussianNoiseIndex d)).map (c ∘ fun ω q => ω (e q)) = _
  rw [← Measure.map_map c.measurable (Measurable.of_eval fun q => measurable_pi_apply (e q))]
  unfold noiseLaw
  rw [Measure.map_infinitePi_infinitePi_of_inj he]
  exact Measure.infinitePi_map_curry (fun _ _ => gaussianReal 0 1)

private noncomputable def tailExpPartial (s : Finset (gaussianBasisIndex d))
    (p : Fin d × Fin d) (ω : GaussianNoiseIndex d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (gaussianSheetEnergyRate d *
    ‖gaussianSheetPartial (gaussianTailRadius d) p.1 p.2 s ω‖ ^ 2))

private theorem measurable_tailExpPartial (s : Finset (gaussianBasisIndex d))
    (p : Fin d × Fin d) : Measurable (tailExpPartial s p) :=
  (measurable_const.mul
    ((continuous_gaussianSheetPartial (gaussianTailRadius d) p.1 p.2 s).measurable.norm.pow_const 2)
  ).exp.ennreal_ofReal

private theorem lintegral_tailExpPartial (s : Finset (gaussianBasisIndex d)) (p : Fin d × Fin d) :
    ∫⁻ ω, tailExpPartial s p ω ∂noiseLaw (GaussianNoiseIndex d) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  let f (z : gaussianBasisIndex d → ℝ) :=
    ENNReal.ofReal (Real.exp (gaussianSheetEnergyRate d *
      ‖gaussianSheetEntryPartial (gaussianTailRadius d) s z‖ ^ 2))
  have hf : Measurable f := (measurable_const.mul
    ((continuous_gaussianSheetEntryPartial (gaussianTailRadius d) s).measurable.norm.pow_const 2)
    ).exp.ennreal_ofReal
  change (∫⁻ ω, f (tailEntryNoise p ω) ∂noiseLaw (GaussianNoiseIndex d)) ≤ _
  rw [← lintegral_map hf (measurable_tailEntryNoise p), map_tailEntryNoise]
  exact lintegral_exp_sq_gaussianSheetEntryPartial d s

private theorem iIndepFun_tailExpPartial (s : Finset (gaussianBasisIndex d)) :
    iIndepFun (tailExpPartial s) (noiseLaw (GaussianNoiseIndex d)) := by
  let f (z : gaussianBasisIndex d → ℝ) :=
    ENNReal.ofReal (Real.exp (gaussianSheetEnergyRate d *
      ‖gaussianSheetEntryPartial (gaussianTailRadius d) s z‖ ^ 2))
  have hf : Measurable f := (measurable_const.mul
    ((continuous_gaussianSheetEntryPartial (gaussianTailRadius d) s).measurable.norm.pow_const 2)
    ).exp.ennreal_ofReal
  exact (iIndepFun_tailEntryNoise d).comp (fun _ => f) (fun _ => hf)

private noncomputable def tailPartialMoment (s : Finset (gaussianBasisIndex d))
    (ω : GaussianNoiseIndex d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (gaussianSheetEnergyRate d * ∑ p : Fin d × Fin d,
    ‖gaussianSheetPartial (gaussianTailRadius d) p.1 p.2 s ω‖ ^ 2))

private theorem tailPartialMoment_eq_prod (s : Finset (gaussianBasisIndex d))
    (ω : GaussianNoiseIndex d → ℝ) :
    tailPartialMoment s ω = ∏ p : Fin d × Fin d, tailExpPartial s p ω := by
  unfold tailPartialMoment tailExpPartial
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

private theorem lintegral_tailPartialMoment (s : Finset (gaussianBasisIndex d)) :
    ∫⁻ ω, tailPartialMoment s ω ∂noiseLaw (GaussianNoiseIndex d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) ^ 2 / 2)) := by
  simp_rw [tailPartialMoment_eq_prod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_tailExpPartial s)
    (measurable_tailExpPartial s)]
  calc
    _ ≤ ∏ _p : Fin d × Fin d, ENNReal.ofReal (Real.sqrt 2) :=
      Finset.prod_le_prod fun p _ => lintegral_tailExpPartial s p
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2
      push_cast
      ring

/-- Exponential moment of the limiting ordered-entry sheet energy. -/
theorem lintegral_exp_sheetNorm_le (d : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (gaussianSheetEnergyRate d * gaussianSheetEnergy d ω))
      ∂noiseLaw (GaussianNoiseIndex d) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) ^ 2 / 2)) := by
  let μ := noiseLaw (GaussianNoiseIndex d)
  let f n := tailPartialMoment (gaussianSheetSubsequencePrefix d n)
  have hmeas (n : ℕ) : Measurable (f n) := by
    have he : f n = fun ω => ∏ p : Fin d × Fin d, tailExpPartial
        (gaussianSheetSubsequencePrefix d n) p ω :=
      funext (tailPartialMoment_eq_prod (gaussianSheetSubsequencePrefix d n))
    rw [he]
    exact Finset.measurable_prod _ fun p _ => measurable_tailExpPartial _ p
  have he : (fun ω => ENNReal.ofReal (Real.exp (gaussianSheetEnergyRate d * gaussianSheetEnergy d ω))) =ᵐ[μ]
      fun ω => liminf (fun n => f n ω) atTop := by
    filter_upwards [ae_mem_gaussianSheetGood d] with ω hω
    have ht : Tendsto (fun n => ∑ p : Fin d × Fin d, ‖gaussianSheetPartial
        (gaussianTailRadius d) p.1 p.2 (gaussianSheetSubsequencePrefix d n) ω‖ ^ 2)
        atTop (𝓝 (gaussianSheetEnergy d ω)) :=
      tendsto_finsetSum _ fun p _ => (hω (gaussianTailRadius d) p.1 p.2).norm.pow 2
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        (ht.const_mul (gaussianSheetEnergyRate d)))).liminf_eq.symm
  rw [lintegral_congr_ae he]
  exact (lintegral_liminf_le hmeas).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall fun n =>
      lintegral_tailPartialMoment (gaussianSheetSubsequencePrefix d n)).frequently)

end SpontaneousStochasticity.Gaussian
