module

public import LagrangianIntermittency.Cubes.Oscillation.Product
public import LagrangianIntermittency.Cubes.Oscillation.Holder
import IntermittentField.Genealogy.Descent.Average

/-! # Minkowski and Hölder in `L^r(ℙ ⊗ avg_Q)` (Proposition 4.3, Step 3) -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

private theorem liosc_norm_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] {f : I → Ω → ℝ} (hf : ∀ y, Measurable (f y))
    (hf₀ : ∀ y ω, 0 ≤ f y ω) {e a : ℝ} (he : 0 < e) (ha : 0 ≤ a)
    (h : (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω ^ e) ∂μ) ≤ ENNReal.ofReal (a ^ e)) :
    (∫⁻ z, ENNReal.ofReal (f z.2 z.1 ^ e) ∂μ.prod (liosc_unif I)) ^ (1 / e) ≤ ENNReal.ofReal a := by
  rw [← liosc_lintegral_cellAvg_prod μ I (fun y ω ↦ f y ω ^ e)
    (fun y ↦ (Real.continuous_rpow_const he.le).measurable.comp (hf y))
    fun y ω ↦ Real.rpow_nonneg (hf₀ y ω) _]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha _) (by positivity), one_div,
    Real.rpow_rpow_inv ha he.ne']

/-- If `U ≤ ∑ wᵢ Aᵢ Fᵢ`, then the `L^r(ℙ ⊗ avg)` norm of `U` is at most `L a b` when the `Aᵢ` and `Fᵢ`
have norms at most `a` in `L^p` and `b` in `L^q`, `1/r = 1/p + 1/q`. -/
theorem liosc_assemble {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] {ι : Type*} (s : Finset ι) {w : ι → ℝ} {L : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hL : ∑ i ∈ s, w i ≤ L)
    {A F : ι → I → Ω → ℝ} (hAm : ∀ i ∈ s, ∀ y, Measurable (A i y))
    (hFm : ∀ i ∈ s, ∀ y, Measurable (F i y)) (hA₀ : ∀ i ∈ s, ∀ y ω, 0 ≤ A i y ω)
    (hF₀ : ∀ i ∈ s, ∀ y ω, 0 ≤ F i y ω) {U : I → Ω → ℝ} (hU₀ : ∀ y ω, 0 ≤ U y ω)
    (hU : ∀ y ω, U y ω ≤ ∑ i ∈ s, w i * (A i y ω * F i y ω))
    {r p q a b : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (hq : 0 < q) (hpq : 1 / r = 1 / p + 1 / q)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i ∈ s, (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ A i y ω ^ p) ∂μ) ≤
      ENNReal.ofReal (a ^ p))
    (hF : ∀ i ∈ s, (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ F i y ω ^ q) ∂μ) ≤
      ENNReal.ofReal (b ^ q)) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ U y ω ^ r) ∂μ) ^ (1 / r) ≤
      ENNReal.ofReal (L * (a * b)) := by
  have hr0 : 0 < r := by linarith
  have hS₀ (y : I) (ω : Ω) : 0 ≤ ∑ i ∈ s, w i * (A i y ω * F i y ω) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (mul_nonneg (hA₀ i hi y ω) (hF₀ i hi y ω))
  have hSm (y : I) : Measurable fun ω ↦ ∑ i ∈ s, w i * (A i y ω * F i y ω) :=
    Finset.measurable_sum _ fun i hi ↦ ((hAm i hi y).mul (hFm i hi y)).const_mul _
  have hpow {f : I → Ω → ℝ} (hf : ∀ y, Measurable (f y)) (hf₀ : ∀ y ω, 0 ≤ f y ω) {e : ℝ}
      (he : 0 < e) (y : I) : Measurable fun ω ↦ f y ω ^ e :=
    (Real.continuous_rpow_const he.le).measurable.comp (hf y)
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
    (IntermittentField.gndesc_cellAvg_mono I.toFinite fun y ↦ Real.rpow_le_rpow (hU₀ y ω) (hU y ω) hr0.le))
    (by positivity)).trans ?_
  rw [liosc_lintegral_cellAvg_prod μ I (fun y ω ↦ (∑ i ∈ s, w i * (A i y ω * F i y ω)) ^ r)
    (hpow hSm hS₀ hr0) fun y ω ↦ Real.rpow_nonneg (hS₀ y ω) _]
  have hz {f : ι → I → Ω → ℝ} (hf : ∀ i ∈ s, ∀ y, Measurable (f i y)) (i : ι) (hi : i ∈ s) :
      Measurable fun z : Ω × I ↦ f i z.2 z.1 :=
    measurable_from_prod_countable_left (f := fun z : Ω × I ↦ f i z.2 z.1) (hf i hi)
  have key := liosc_lnorm_le_sum (μ.prod (liosc_unif I)) hr hp hq hpq s (w := w)
    (W := fun i z ↦ A i z.2 z.1) (G := fun i z ↦ F i z.2 z.1) hw (hz hAm) (hz hFm)
    (fun i hi z ↦ hA₀ i hi _ _) (fun i hi z ↦ hF₀ i hi _ _)
    (A := fun _ ↦ ENNReal.ofReal a) (B := fun _ ↦ ENNReal.ofReal b) ?_ ?_
  · refine key.trans ?_
    calc _ = ENNReal.ofReal (∑ i ∈ s, w i * (a * b)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hw i hi) (mul_nonneg ha hb)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ENNReal.ofReal_mul (hw i hi), ENNReal.ofReal_mul ha]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hL (mul_nonneg ha hb))
  · exact fun i hi ↦ liosc_norm_prod μ I (hAm i hi) (hA₀ i hi) hp ha (hA i hi)
  · exact fun i hi ↦ liosc_norm_prod μ I (hFm i hi) (hF₀ i hi) hq hb (hF i hi)

end LagrangianIntermittency
