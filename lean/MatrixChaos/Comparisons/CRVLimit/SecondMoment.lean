module

public import MatrixChaos.Comparisons.CRVTwoPoint.Model
public import MatrixChaos.Frozen.Defs.IsCRVField
public import MatrixChaos.Frozen.Defs.crvMass
import MatrixChaos.Comparisons.CRV.Mass
import MatrixChaos.Comparisons.CRV.Trace
import MatrixChaos.Comparisons.CRVTwoPoint.Main
import MatrixChaos.Comparisons.CRVTwoPoint.Tilt
import MatrixChaos.Triadic.Mart.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Prod

/-! # The second moment of `μ^ε(A)` as a double integral

By Fubini's theorem, `E[tr(μ^ε(A)²)] = ∬_{A × A} F(K_ε(0), K_ε(x - y)) dx dy`, where
`F = crvTwoPoint d θ`, for every Borel set `A` of finite volume. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {θ : ℝ}
  {k : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}

private theorem measurable_exp_entry (h : IsCRVField P X θ k) (i j : Fin d) :
    Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) => NormedSpace.exp (X q.1 q.2) i j := by
  have hm : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => NormedSpace.exp M i j :=
    Triadic.continuous_matrixExp.matrix_elem i j
  exact hm.measurable.comp h.measurable

private theorem exp_transpose (h : IsCRVField P X θ k) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (NormedSpace.exp (X ω x))ᵀ = NormedSpace.exp (X ω x) := by
  rw [← Matrix.exp_transpose, h.symm]

private theorem entry_sq_le (h : IsCRVField P X θ k) (i j : Fin d) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : NormedSpace.exp (X ω x) i j ^ 2 ≤
      (NormedSpace.exp (X ω x) * NormedSpace.exp (X ω x)).trace := by
  rw [← pow_two, trace_sq_eq_sum_of_transpose_eq (exp_transpose h ω x)]
  exact (Finset.single_le_sum (f := fun j => NormedSpace.exp (X ω x) i j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, NormedSpace.exp (X ω x) i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable [IsProbabilityMeasure P]

/-- `tr(e^{X(x)} e^{X(x)})` is integrable in `(ω, x)`. -/
private theorem integrable_trace (h : IsCRVField P X θ k) (hd : 2 ≤ d)
    (hθ : θ ∈ Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) (hA : volume A ≠ ⊤) :
    Integrable (fun q : Ω × EuclideanSpace ℝ (Fin d) =>
      (NormedSpace.exp (X q.1 q.2) * NormedSpace.exp (X q.1 q.2)).trace)
      (P.prod (volume.restrict A)) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA
  have hm : Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) =>
      (NormedSpace.exp (X q.1 q.2) * NormedSpace.exp (X q.1 q.2)).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_exp_entry h i j).mul (measurable_exp_entry h j i)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun x =>
    (h.isCRVPair x x).integrable_trace_exp_mul_exp hd hθ, ?_⟩
  refine (integrable_const (crvTwoPoint d θ (k 0) (k 0) *
    ((d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (X ω 0)).trace ∂P) ^ 2)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 := h.integral_trace_exp_mul_exp hd hθ x x
  rw [sub_self] at h1
  simp only [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact (Real.norm_of_nonneg (trace_exp_mul_exp_nonneg (h.symm ω x) (h.symm ω x))).symm

/-- The integrand of the double integral is integrable in `(ω, x, y)`. -/
private theorem integrable_entries (h : IsCRVField P X θ k) (hd : 2 ≤ d)
    (hθ : θ ∈ Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) (hA : volume A ≠ ⊤) (i j : Fin d) :
    Integrable (fun q : Ω × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      NormedSpace.exp (X q.1 q.2.1) i j * NormedSpace.exp (X q.1 q.2.2) j i)
      (P.prod ((volume.restrict A).prod (volume.restrict A))) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA
  have ht := integrable_trace h hd hθ hA
  have m1 : MeasurePreserving
      (fun q : (Ω × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) => (q.1.1, q.1.2, q.2))
      ((P.prod (volume.restrict A)).prod (volume.restrict A))
      (P.prod ((volume.restrict A).prod (volume.restrict A))) :=
    measurePreserving_prodAssoc _ _ _
  have i1 : Integrable (fun q : Ω × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (NormedSpace.exp (X q.1 q.2.1) * NormedSpace.exp (X q.1 q.2.1)).trace)
      (P.prod ((volume.restrict A).prod (volume.restrict A))) :=
    (m1.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).1
      (ht.comp_fst (volume.restrict A))
  have m2 : MeasurePreserving
      (Prod.map id Prod.swap :
        Ω × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _)
      (P.prod ((volume.restrict A).prod (volume.restrict A)))
      (P.prod ((volume.restrict A).prod (volume.restrict A))) :=
    (MeasurePreserving.id P).prod Measure.measurePreserving_swap
  have i2 := m2.integrable_comp_of_integrable i1
  refine (i1.add i2).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · exact (((measurable_exp_entry h i j).comp (by fun_prop :
        Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (q.1, q.2.1))).mul ((measurable_exp_entry h j i).comp (by fun_prop :
        Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (q.1, q.2.2)))).aestronglyMeasurable
  · have h1 := entry_sq_le h i j q.1 q.2.1
    have h2 := entry_sq_le h j i q.1 q.2.2
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (add_le_add h1 h2)
    rw [abs_mul, ← sq_abs (NormedSpace.exp (X q.1 q.2.1) i j),
      ← sq_abs (NormedSpace.exp (X q.1 q.2.2) j i)]
    have h3 := two_mul_le_add_sq |NormedSpace.exp (X q.1 q.2.1) i j|
      |NormedSpace.exp (X q.1 q.2.2) j i|
    have h4 := mul_nonneg (abs_nonneg (NormedSpace.exp (X q.1 q.2.1) i j))
      (abs_nonneg (NormedSpace.exp (X q.1 q.2.2) j i))
    linarith

/-- **Fubini**: `E[tr(μ^ε(A)²)] = ∬_{A × A} F(K_ε(0), K_ε(x - y)) dx dy`, with an integrable
integrand. -/
theorem lintegral_trace_crvMass_sq (h : IsCRVField P X θ k) (hd : 2 ≤ d)
    (hθ : θ ∈ Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) (hA : volume A ≠ ⊤) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      crvTwoPoint d θ (k 0) (k (p.1 - p.2))) (A ×ˢ A) ∧
    ∫⁻ ω, ENNReal.ofReal ((crvMass P X A ω ^ 2).trace) ∂P =
      ENNReal.ofReal (∫ p in A ×ˢ A, crvTwoPoint d θ (k 0) (k (p.1 - p.2))) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA
  set c : ℝ := (d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (X ω 0)).trace ∂P with hc
  have hc0 : 0 < c := mul_pos (by positivity) ((h.isCRVPair 0 0).integral_trace_exp_pos hd hθ)
  have hent := integrable_entries h hd hθ hA
  have hμ : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).restrict
      (A ×ˢ A) = (volume.restrict A).prod (volume.restrict A) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [IntegrableOn, hμ]
  set μ₂ := (volume.restrict A).prod (volume.restrict A)
  -- the integrand, summed over the entries
  have hF : ∀ᵐ p ∂μ₂, ∑ i, ∑ j,
      ∫ ω, NormedSpace.exp (X ω p.1) i j * NormedSpace.exp (X ω p.2) j i ∂P =
        crvTwoPoint d θ (k 0) (k (p.1 - p.2)) * c ^ 2 := by
    have h1 : ∀ᵐ p ∂μ₂, ∀ i j, Integrable (fun ω =>
        NormedSpace.exp (X ω p.1) i j * NormedSpace.exp (X ω p.2) j i) P :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hent i j).prod_left_ae
    filter_upwards [h1] with p hp
    rw [← h.integral_trace_exp_mul_exp hd hθ p.1 p.2]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hp i j]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hp i j).symm
  have hsum : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ∑ i, ∑ j, ∫ ω, NormedSpace.exp (X ω p.1) i j * NormedSpace.exp (X ω p.2) j i ∂P) μ₂ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hent i j).integral_prod_right
  have htr (ω : Ω) : (crvMass P X A ω ^ 2).trace = (c⁻¹) ^ 2 * ∑ i, ∑ j,
      ∫ p, NormedSpace.exp (X ω p.1) i j * NormedSpace.exp (X ω p.2) j i ∂μ₂ := by
    simp only [pow_two, Matrix.trace, diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [integral_prod_mul (fun x => NormedSpace.exp (X ω x) i j)
      (fun y => NormedSpace.exp (X ω y) j i)]
    simp only [crvMass, matrixIntegral, Matrix.smul_apply, of_apply, smul_eq_mul, ← hc]
    ring
  have hint : Integrable (fun ω => (crvMass P X A ω ^ 2).trace) P := by
    simp only [htr]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hent i j).integral_prod_left).const_mul _
  have hval : ∫ ω, (crvMass P X A ω ^ 2).trace ∂P =
      ∫ p, crvTwoPoint d θ (k 0) (k (p.1 - p.2)) ∂μ₂ := by
    simp only [htr]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hent i j).integral_prod_left]
    have h2 : ∑ i, ∫ ω, ∑ j, ∫ p, NormedSpace.exp (X ω p.1) i j *
        NormedSpace.exp (X ω p.2) j i ∂μ₂ ∂P =
        ∫ p, crvTwoPoint d θ (k 0) (k (p.1 - p.2)) * c ^ 2 ∂μ₂ := by
      rw [← integral_congr_ae hF, integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (hent i j).integral_prod_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hent i j).integral_prod_left,
        integral_finsetSum _ fun j _ => (hent i j).integral_prod_right]
      exact Finset.sum_congr rfl fun j _ => integral_integral_swap (hent i j)
    rw [h2, integral_mul_const]
    field_simp
  refine ⟨((hsum.congr hF).mul_const ((c ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun p =>
    mul_inv_cancel_right₀ (pow_ne_zero 2 hc0.ne') _), ?_⟩
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => ?_)]
  change 0 ≤ (crvMass P X A ω ^ 2).trace
  rw [trace_sq_eq_sum_of_transpose_eq (crvMass_transpose P h.symm A ω)]
  positivity

end MatrixChaos.Comparisons
