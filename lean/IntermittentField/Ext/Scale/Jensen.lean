module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AnomalousScaling.Frozen.Defs.latticePt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Integral
import IntermittentField.Genealogy.Descent.Average

/-!
# Jensen's inequality for the mean matrix

If a random matrix `B` has mean `b I` with `b ≥ 0`, then `E |Bᵗ e'|^p ≥ b^p` for every unit vector `e'` and every
`p ≥ 1`: `|Bᵗ e'| ≥ e'ᵗ B e'`, whose mean is `b`, and `x ↦ x^p` is convex.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Finset
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- Jensen for the lower integral: `(E Y)^p ≤ E X^p` if `0 ≤ E Y`, `Y ≤ X` and `X ≥ 0`, on a probability space. -/
theorem scale_rpow_integral_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hX : AEMeasurable X μ)
    (hX0 : ∀ ω, 0 ≤ X ω) (hY : Integrable Y μ) (hXY : ∀ ω, Y ω ≤ X ω) (hY0 : 0 ≤ ∫ ω, Y ω ∂μ) :
    ENNReal.ofReal ((∫ ω, Y ω ∂μ) ^ p) ≤ ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hXp : AEMeasurable (fun ω ↦ X ω ^ p) μ := hX.pow_const p
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ = ⊤
  · rw [hfin]
    exact le_top
  have hI : Integrable (fun ω ↦ X ω ^ p) μ := by
    refine ⟨hXp.aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hX0 _) p)]
      using lt_top_iff_ne_top.2 hfin
  have hXi : Integrable X μ := by
    refine (hI.add (integrable_const (1 : ℝ))).mono' hX.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hX0 ω), Pi.add_apply]
    by_cases h1 : X ω ≤ 1
    · linarith [Real.rpow_nonneg (hX0 ω) p]
    · have := Real.self_le_rpow_of_one_le (not_le.1 h1).le hp
      linarith
  have hJ := (convexOn_rpow hp).map_integral_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)
    isClosed_Ici (Filter.Eventually.of_forall hX0) hXi hI
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (hX0 ω) p)]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hY0 (integral_mono hY hXi hXY) hp0.le).trans hJ)

/-- A random matrix with mean `b I`, `b ≥ 0`, has `E |Bᵗ e'|^p ≥ b^p` for a unit vector `e'` and `p ≥ 1`. -/
theorem scale_mean_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {B : Ω → Mat d} {b : ℝ} {e' : Vec d} (he : vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p)
    (hb : 0 ≤ b) (hB : Integrable B μ) (hmean : ∫ ω, B ω ∂μ = b • (1 : Mat d)) :
    ENNReal.ofReal (b ^ p) ≤
      ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (matTranspose (B ω)) e') ^ p) ∂μ := by
  have hent : ∀ i j, Integrable (fun ω ↦ B ω i j) μ := fun i j ↦ (hB.eval i).eval j
  have hint : ∀ j, Integrable (fun ω ↦ ∑ i, e' i * B ω i j * e' j) μ := fun j ↦
    integrable_finsetSum _ fun i _ ↦ ((hent i j).const_mul (e' i)).mul_const (e' j)
  have hval : ∀ i j, ∫ ω, B ω i j ∂μ = b * (1 : Mat d) i j := fun i j ↦ by
    rw [← eval_integral (fun k ↦ (hB.eval i).eval k) j, ← eval_integral (fun k ↦ hB.eval k) i]
    exact (congrArg (fun A : Mat d ↦ A i j) hmean).trans (by simp)
  have h1 : ∑ j, e' j * e' j = 1 := by
    have := vecNorm_sq_eq_vecNormSq e'
    rw [he] at this
    simpa [vecNormSq, vecDot] using this.symm
  set Y : Ω → ℝ := fun ω ↦ ∑ j, ∑ i, e' i * B ω i j * e' j with hYd
  have hYi : Integrable Y μ := integrable_finsetSum _ fun j _ ↦ hint j
  have hYm : ∫ ω, Y ω ∂μ = b := by
    simp only [hYd]
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    have hij : ∀ i j, ∫ ω, e' i * B ω i j * e' j ∂μ = e' i * (b * (1 : Mat d) i j) * e' j :=
      fun i j ↦ by rw [integral_mul_const, integral_const_mul, hval]
    simp_rw [integral_finsetSum _ fun i _ ↦ ((hent i _).const_mul (e' i)).mul_const (e' _), hij]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    refine Eq.trans ?_ ((congrArg (b * ·) h1).trans (mul_one b))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hYX : ∀ ω, Y ω ≤ vecNorm (matVecMul (matTranspose (B ω)) e') := fun ω ↦ by
    set v : Vec d := matVecMul (matTranspose (B ω)) e' with hv
    have hY' : Y ω = ∑ j, v j * e' j := by
      simp only [hYd, hv, matVecMul, matTranspose, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v e'
    rw [show ∑ j, e' j ^ 2 = 1 by simpa [sq] using h1, mul_one] at hcs
    have hvn : ∑ j, v j ^ 2 = vecNorm v ^ 2 := by
      rw [vecNorm_sq_eq_vecNormSq]
      simp [vecNormSq, vecDot, sq]
    rw [hvn] at hcs
    rw [hY']
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hcs (vecNorm_nonneg v))
  have hX : AEMeasurable (fun ω ↦ vecNorm (matVecMul (matTranspose (B ω)) e')) μ :=
    (gndesc_continuous_vecNorm_transpose e').measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ (hent i j).aemeasurable)
  have := scale_rpow_integral_le_lintegral hp hX (fun ω ↦ vecNorm_nonneg _) hYi hYX (hYm ▸ hb)
  rwa [hYm] at this

end IntermittentField
