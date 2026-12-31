module

public import MatrixChaos.Frozen.Defs.IsSymPosRadon
public import MatrixChaos.Frozen.Defs.symRadonApply
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Elementary facts on `Sym₊`-valued Radon measures

For `IsSymPosRadon ν dens` (the measure `𝓜(dx) = dens x ν(dx)`): the entries of the density are
bounded by one, so `f • dens` is entrywise integrable whenever `f` is; the trace of `∫ f d𝓜` is
`∫ f dν`; the quadratic forms of `∫ f d𝓜` are the integrals of those of the density.
-/

public section

open MeasureTheory Matrix

namespace MatrixChaos

variable {d : ℕ} {α : Type*} [MeasurableSpace α]

/-- The entries of a positive semidefinite real matrix are bounded by its trace. -/
theorem posSemidef_abs_apply_le_trace {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (i j : Fin d) : |M i j| ≤ M.trace := by
  have hsym : M j i = M i j := by simpa using hM.1.apply i j
  have hdiag : ∀ k, M k k ≤ M.trace := fun k =>
    Finset.single_le_sum (f := fun l => M l l) (fun l _ => hM.diag_nonneg) (Finset.mem_univ k)
  have hq : ∀ s : ℝ, 0 ≤ M i i + s * M i j + s * M j i + s * s * M j j := by
    intro s
    have h := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j s)
    simp only [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
      mulVec_single, Pi.smul_apply, col_apply, op_smul_eq_smul, smul_eq_mul, one_mul] at h
    linarith
  have h1 := hq 1
  have h2 := hq (-1)
  rw [abs_le]
  constructor <;> linarith [hdiag i, hdiag j]

variable {ν : Measure (EuclideanSpace ℝ (Fin d))}
  {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The entries of the density of a `Sym₊`-valued Radon measure are bounded by one. -/
theorem IsSymPosRadon.abs_apply_le_one (h : IsSymPosRadon ν dens)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : |dens x i j| ≤ 1 :=
  (posSemidef_abs_apply_le_trace (h.posSemidef x) i j).trans_eq (h.trace_eq_one x)

/-- The entries of the density are measurable. -/
theorem IsSymPosRadon.measurable_apply (h : IsSymPosRadon ν dens) (i j : Fin d) :
    Measurable fun x => dens x i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h.measurable)

/-- `f • dens` is entrywise integrable for every integrable `f`. -/
theorem IsSymPosRadon.integrable_mul_apply (h : IsSymPosRadon ν dens)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f μ) (i j : Fin d) : Integrable (fun x => f x * dens x i j) μ :=
  hf.mul_bdd (c := 1) (h.measurable_apply i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => h.abs_apply_le_one x i j)

/-- The trace of `∫ f d𝓜` is `∫ f dν`. -/
theorem IsSymPosRadon.trace_matrixIntegral_smul (h : IsSymPosRadon ν dens)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f μ) :
    (matrixIntegral μ fun x => f x • dens x).trace = ∫ x, f x ∂μ := by
  change ∑ i, ∫ x, f x * dens x i i ∂μ = _
  rw [← integral_finsetSum _ fun i _ => h.integrable_mul_apply hf i i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ∑ i, f x * dens x i i = f x
  rw [← Finset.mul_sum]
  exact (congrArg (f x * ·) (h.trace_eq_one x)).trans (mul_one _)

/-- The quadratic forms of `∫ f d𝓜` are the integrals of those of the density. -/
theorem IsSymPosRadon.dotProduct_matrixIntegral_smul_mulVec (h : IsSymPosRadon ν dens)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f μ) (e : Fin d → ℝ) :
    e ⬝ᵥ (matrixIntegral μ (fun x => f x • dens x) *ᵥ e) =
      ∫ x, f x * (e ⬝ᵥ (dens x *ᵥ e)) ∂μ := by
  have hint : ∀ i j, Integrable (fun x => e i * (f x * dens x i j * e j)) μ := fun i j =>
    ((h.integrable_mul_apply hf i j).mul_const _).const_mul _
  have hexp : ∀ x, f x * (e ⬝ᵥ (dens x *ᵥ e)) = ∑ i, ∑ j, e i * (f x * dens x i j * e j) := by
    intro x
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  change e i * ∑ j, (∫ x, f x * dens x i j ∂μ) * e j = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, integral_mul_const]

/-- `∫ f d𝓜` is positive semidefinite for `f ≥ 0`. -/
theorem IsSymPosRadon.posSemidef_matrixIntegral_smul (h : IsSymPosRadon ν dens)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x) :
    (matrixIntegral μ fun x => f x • dens x).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j => ?_) fun e => ?_
  · change star (∫ x, f x * dens x j i ∂μ) = ∫ x, f x * dens x i j ∂μ
    rw [star_trivial]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact congrArg (f x * ·) (by simpa using (h.posSemidef x).1.apply i j)
  · rw [star_trivial, h.dotProduct_matrixIntegral_smul_mulVec hf]
    exact integral_nonneg fun x => mul_nonneg (h0 x)
      (by simpa using (h.posSemidef x).dotProduct_mulVec_nonneg e)

/-- `𝓜(A) = ∫ 1_A d𝓜`. -/
theorem symRadonApply_eq_matrixIntegral_indicator {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    symRadonApply ν dens A = matrixIntegral ν fun x => A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x • dens x := by
  ext i j
  change ∫ x in A, dens x i j ∂ν = ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x * dens x i j ∂ν
  rw [← integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

private lemma integrable_indicator_one {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hfin : ν A ≠ ⊤) : Integrable (A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ν :=
  (integrable_indicator_iff hA).2 (integrableOn_const hfin)

/-- `tr 𝓜(A) = ν(A)` for a set of finite mass. -/
theorem IsSymPosRadon.trace_symRadonApply (h : IsSymPosRadon ν dens)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hfin : ν A ≠ ⊤) :
    (symRadonApply ν dens A).trace = ν.real A := by
  rw [symRadonApply_eq_matrixIntegral_indicator hA,
    h.trace_matrixIntegral_smul (integrable_indicator_one hA hfin), integral_indicator_one hA]

/-- `𝓜(A)` is positive semidefinite for a set of finite mass. -/
theorem IsSymPosRadon.posSemidef_symRadonApply (h : IsSymPosRadon ν dens)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hfin : ν A ≠ ⊤) :
    (symRadonApply ν dens A).PosSemidef := by
  rw [symRadonApply_eq_matrixIntegral_indicator hA]
  exact h.posSemidef_matrixIntegral_smul (integrable_indicator_one hA hfin)
    fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x

end MatrixChaos
