module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MatrixChaos.Frozen.matrixIntegral_sepChaos_mul_transpose
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.Defs.frobNorm
import Mathlib.MeasureTheory.Integral.Prod

/-! # Second moments of a jointly measurable version of the separable chaos

Source: *Matrix multiplicative chaos*, (e.sep.twopoint) with `B = Id`,
`sections/01-statements.tex:353-363`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- A bounded Borel function with bounded support is Lebesgue integrable. -/
theorem sepMart_integrable_test {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) :
    Integrable f := by
  obtain ⟨C, hC⟩ := hfb
  exact (integrableOn_iff_integrable_of_support_subset subset_rfl).1 <|
    Measure.integrableOn_of_bounded hfs.measure_lt_top.ne hfm.aestronglyMeasurable
      (M := C) (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC x))

/-- Joint measurability in `(x, ω)` of the entries of a jointly measurable version. -/
theorem sepMart_measurable_entry (hE' : IsJointVersion hX β E') (t : ℝ≥0) (i j : Fin d) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω => E' t p.2 p.1 i j :=
  (((hE'.1 t).comp measurable_swap).eval (a := i)).eval

/-- The entries of a version are square integrable. -/
theorem sepMart_memLp_entry (hE' : IsJointVersion hX β E') (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : MemLp (fun ω => E' t ω x i j) 2 P :=
  ((sepChaos_spec hX β t x).1.1 i j).ae_eq <| (hE'.2 t x).mono fun ω hω => by
    simp only [hω]

/-- (e.sep.twopoint) with `B = Id`, traced, for a version of the chaos. -/
theorem sepMart_integral_pairing (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ i, ∑ j, ∫ ω, E' t ω x i j * E' t ω y i j ∂P =
      d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ t x y) := by
  have h := matrixIntegral_sepChaos_mul_transpose hd hS hΩ hne hk₀ hk₀1 hX β t x y 1
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hsym : symTracelessPart (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
    rw [symTracelessPart, transpose_one, trace_one, Fintype.card_fin, div_self hd0, one_smul,
      ← two_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ), smul_smul]
    norm_num
  have hskew : skewPart (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
    rw [skewPart, transpose_one, sub_self, smul_zero]
  rw [hsym, hskew, trace_one, Fintype.card_fin, div_self hd0, one_mul, smul_zero, smul_zero,
    add_zero, add_zero] at h
  have hrow (i : Fin d) : ∑ j, ∫ ω, E' t ω x i j * E' t ω y i j ∂P =
      Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ t x y) := by
    have he : ∫ ω, (sepChaos hX β t x ω * (1 : Matrix (Fin d) (Fin d) ℝ) *
        (sepChaos hX β t y ω)ᵀ : Matrix (Fin d) (Fin d) ℝ) i i ∂P =
        Real.exp (β ^ 2 * muI σS2 σΩ2 * kernelK k₀ t x y) := by
      have := congrFun (congrFun h.2 i) i
      simpa only [matrixIntegral, of_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one] using this
    rw [← integral_finsetSum (f := fun j ω => E' t ω x i j * E' t ω y i j) _ fun j _ =>
      (sepMart_memLp_entry hE' t x i j).integrable_mul (sepMart_memLp_entry hE' t y i j)]
    refine (integral_congr_ae ?_).trans he
    filter_upwards [hE'.2 t x, hE'.2 t y] with ω hx hy
    simp only [mul_one, Matrix.mul_apply, transpose_apply, hx, hy]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The second moment of an entry is bounded uniformly in the space variable. -/
theorem sepMart_integral_sq_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∫ ω, E' t ω x i j ^ 2 ∂P ≤ d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t) := by
  have hK : kernelK k₀ t x x = t := by
    simp [kernelK, hk₀1]
  have h := sepMart_integral_pairing hd hS hΩ hne hk₀ hk₀1 hE' t x x
  rw [hK] at h
  simp only [← pow_two] at h
  refine le_trans ?_ h.le
  have hnn (a b : Fin d) : 0 ≤ ∫ ω, E' t ω x a b ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  exact (Finset.single_le_sum (fun b _ => hnn i b) (Finset.mem_univ j)).trans <|
    Finset.single_le_sum (f := fun a => ∑ b, ∫ ω, E' t ω x a b ^ 2 ∂P)
      (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ i)

end MatrixChaos.Separable
