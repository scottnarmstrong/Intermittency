module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The Gaussian shift

For a jointly Gaussian vector `(ℓ, Z)` with `ℓ` centred, weighting by `exp ℓ` shifts `Z` by its covariance
with `ℓ`: `E[e^ℓ G(Z)] = e^{Var ℓ / 2} E[G(Z + Cov(ℓ, Z))]`. The proof decomposes `Z` into a
multiple of `ℓ` and a part independent of `ℓ`, and uses the shift of a Gaussian law on `ℝ`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos.Comparisons

/-- The exponential tilt of a centred Gaussian law on `ℝ` is its translate. -/
private theorem gaussianReal_map_add_eq {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).map (· + (v : ℝ)) =
      (gaussianReal 0 v).withDensity fun x => ENNReal.ofReal (Real.exp (x - v / 2)) := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc (√(2 * Real.pi * v))⁻¹, ← Real.exp_add]
  congr 2
  have : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  field_simp
  ring

private theorem integral_prod_tilt {v : ℝ≥0} (hv : v ≠ 0) {F : Type*} [MeasurableSpace F]
    {ρ : Measure F} [IsProbabilityMeasure ρ] {g : ℝ × F → ℝ} (hg : Measurable g) :
    ∫ p, g (p.1 + v, p.2) ∂(gaussianReal 0 v).prod ρ =
      ∫ p, Real.exp (p.1 - v / 2) * g p ∂(gaussianReal 0 v).prod ρ := by
  have h1 : ((gaussianReal 0 v).prod ρ).map (Prod.map (· + (v : ℝ)) id) =
      ((gaussianReal 0 v).prod ρ).withDensity
        fun p => ENNReal.ofReal (Real.exp (p.1 - v / 2)) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      gaussianReal_map_add_eq hv, prod_withDensity_left (by fun_prop)]
  have h2 := integral_map (μ := (gaussianReal 0 v).prod ρ)
    (φ := Prod.map (· + (v : ℝ)) id) (by fun_prop) hg.aestronglyMeasurable
  rw [h1, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
  refine h2.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- **Gaussian shift**: `E[e^ℓ G(Z)] = e^{v/2} E[G(Z + m)]` for a jointly Gaussian vector `(ℓ, Z)`
with `E[ℓ] = 0`, `E[ℓ²] = v` and `E[ℓ Z_i] = m_i`. -/
theorem integral_exp_mul_gaussian_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] {l : Ω → ℝ} {Z : ι → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω => (l ω, fun i => Z i ω)) P)
    (hl : ∫ ω, l ω ∂P = 0) {v : ℝ} {m : ι → ℝ}
    (hv : ∫ ω, l ω * l ω ∂P = v) (hm : ∀ i, ∫ ω, l ω * Z i ω ∂P = m i)
    {G : (ι → ℝ) → ℝ} (hGm : Measurable G) :
    ∫ ω, Real.exp (l ω) * G (fun i => Z i ω) ∂P =
      Real.exp (v / 2) * ∫ ω, G (fun i => Z i ω + m i) ∂P := by
  have hP := hG.isProbabilityMeasure
  have hl2 : MemLp l 2 P := hG.fst.memLp_two
  have hZ2 (i : ι) : MemLp (Z i) 2 P := (hG.snd.eval i).memLp_two
  have hv0 : 0 ≤ v := by
    rw [← hv]; exact integral_nonneg fun ω => mul_self_nonneg _
  rcases hv0.eq_or_lt with h0 | hvpos
  · have hl0 : l =ᵐ[P] 0 := by
      have h := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (l ω))
        (hl2.integrable_mul hl2)).1 (hv.trans h0.symm)
      filter_upwards [h] with ω hω
      exact mul_self_eq_zero.1 hω
    have hm0 (i : ι) : m i = 0 := by
      rw [← hm, integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
      filter_upwards [hl0] with ω hω
      rw [hω, Pi.zero_apply, zero_mul]
    simp only [hm0, add_zero, ← h0, zero_div, Real.exp_zero, one_mul]
    refine integral_congr_ae ?_
    filter_upwards [hl0] with ω hω
    rw [hω, Pi.zero_apply, Real.exp_zero, one_mul]
  · lift v to ℝ≥0 using hv0
    have hv' : v ≠ 0 := NNReal.coe_ne_zero.1 hvpos.ne'
    let R (i : ι) (ω : Ω) : ℝ := Z i ω - m i / v * l ω
    let L : ℝ × (ι → ℝ) →L[ℝ] (Unit → ℝ) × (ι → ℝ) :=
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).prod
        (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) - (m i / v) • ContinuousLinearMap.fst ℝ ℝ (ι → ℝ))
    have hGR : HasGaussianLaw (fun ω => ((fun _ : Unit => l ω), fun i => R i ω)) P :=
      hG.map L
    have hind : IndepFun l (fun ω i => R i ω) P := by
      have h := hGR.indepFun_of_covariance_eval (X := fun _ => l) (Y := R) fun _ i => by
        have hR2 : MemLp (R i) 2 P := (hZ2 i).sub (hl2.const_mul _)
        have h1 : ∫ ω, l ω * R i ω ∂P = 0 := by
          have e : (fun ω => l ω * R i ω) = fun ω => l ω * Z i ω - m i / v * (l ω * l ω) := by
            funext ω; simp only [R]; ring
          have i1 : Integrable (fun ω => l ω * Z i ω) P := hl2.integrable_mul (hZ2 i)
          have i2 : Integrable (fun ω => l ω * l ω) P := hl2.integrable_mul hl2
          rw [e, integral_sub i1 (i2.const_mul _), hm, integral_const_mul, hv,
            div_mul_cancel₀ _ hvpos.ne', sub_self]
        rw [covariance_eq_sub hl2 hR2, hl, zero_mul, sub_zero]
        exact h1
      exact h.comp (φ := fun f : Unit → ℝ => f ()) (measurable_pi_apply ()) measurable_id
    have hlm : P.map l = gaussianReal 0 v := by
      rw [hG.fst.map_eq_gaussianReal, hl]
      congr 1
      rw [variance_eq_sub hl2, hl]
      have : ∫ ω, (l ^ 2) ω ∂P = v := by
        rw [← hv]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => sq _)
      rw [this]; simp
    have hRm : AEMeasurable (fun ω i => R i ω) P := hGR.snd.aemeasurable
    have := (Measure.isProbabilityMeasure_map_iff hRm).2 hP
    have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hG.fst.aemeasurable hRm).1 hind
    rw [hlm] at hlaw
    let g (p : ℝ × (ι → ℝ)) : ℝ := G fun i => p.2 i + m i / v * p.1
    have hg : Measurable g := hGm.comp (by fun_prop)
    have h := integral_prod_tilt (ρ := P.map fun ω i => R i ω) hv' hg
    have hpair : AEMeasurable (fun ω => (l ω, fun i => R i ω)) P :=
      hG.fst.aemeasurable.prodMk hRm
    have m1 : Measurable fun p : ℝ × (ι → ℝ) => g (p.1 + v, p.2) :=
      hg.comp ((measurable_fst.add_const _).prodMk measurable_snd)
    have m2 : Measurable fun p : ℝ × (ι → ℝ) => Real.exp (p.1 - v / 2) * g p :=
      (by fun_prop : Measurable fun p : ℝ × (ι → ℝ) => Real.exp (p.1 - v / 2)).mul hg
    rw [← hlaw, integral_map hpair m1.aestronglyMeasurable,
      integral_map hpair m2.aestronglyMeasurable] at h
    have e1 (ω : Ω) : g (l ω + v, fun i => R i ω) = G fun i => Z i ω + m i := by
      refine congrArg G (funext fun i => ?_)
      have := hvpos.ne'
      simp only [R]
      field_simp
      ring
    have e2 (ω : Ω) : g (l ω, fun i => R i ω) = G fun i => Z i ω :=
      congrArg G (funext fun i => by simp only [R]; ring)
    simp only [e1, e2] at h
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only []
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

end MatrixChaos.Comparisons
