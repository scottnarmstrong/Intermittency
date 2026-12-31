module

public import IntermittentField.Second.Frac.Comparison
public import IntermittentField.Signed.Dual.Calculus
import MatrixChaos.Common.Euler.MomentsQ.Increment
import IntermittentField.Inviscid.Negative.Cells

/-!
# The matrix field `𝟙_D f eᵀ` and the `L²` bound of the dual norm

The dual norm tested with `Φ e` (as in `secondVariation_rate`) is the dual norm of the matrix field
`𝟙_D f eᵀ` (`sofrac_pairing_eq`); for an `L²(D)` field `f` it is at most `‖f‖_{L²(D)}`
(`sofrac_le_L2`, `sections/10-second.tex:11`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal Matrix

variable {d : ℕ}

/-- The functional `Φ ↦ ∫ 𝟙_D f · Φ e` is the pairing with the matrix field `𝟙_D f eᵀ`. -/
theorem sofrac_pairing_eq (f : Vec d → Vec d) (e : Vec d) (Φ : Fin d → Fin d → TestFunction
    (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e) =
      funPairing (testMatrix Φ) fun x ↦
        Matrix.vecMulVec ((cube (0 : Vec d) 0).indicator f (WithLp.ofLp x)) e := by
  unfold funPairing
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [frob_eq_sum_entries, dotProduct, Matrix.mulVec, testMatrix, Matrix.of_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The entries of `𝟙_D f eᵀ` are in `L²(ℝ^d)` for `f ∈ L²(D)`. -/
theorem sofrac_field_memLp {f : Vec d → Vec d} (hf : MemVectorL2 (cube (0 : Vec d) 0) f) (e : Vec d)
    (i j : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      Matrix.vecMulVec ((cube (0 : Vec d) 0).indicator f (WithLp.ofLp x)) e i j) 2 := by
  have h1 : MemLp ((cube (0 : Vec d) 0).indicator fun y ↦ f y i) 2 volume :=
    (memLp_indicator_iff_restrict ivneg_measurableSet_cube).2 (memLp_pi_iff.1 hf i)
  have h2 := (h1.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d))).mul_const (e j)
  refine h2.ae_eq (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Matrix.vecMulVec_apply, hx]

/-- The entries of `𝟙_D f eᵀ` are integrable for `f ∈ L²(D)`. -/
theorem sofrac_field_integrable {f : Vec d → Vec d} (hf : MemVectorL2 (cube (0 : Vec d) 0) f)
    (e : Vec d) (i j : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Matrix.vecMulVec ((cube (0 : Vec d) 0).indicator f (WithLp.ofLp x)) e i j) := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, sofrac_volume_cube]; exact ENNReal.one_lt_top⟩
  have h1 : Integrable ((cube (0 : Vec d) 0).indicator fun y ↦ f y i) volume :=
    (integrable_indicator_iff ivneg_measurableSet_cube).2
      ((memLp_pi_iff.1 hf i).integrable (by norm_num))
  have h2 := (((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
    sofrac_measurableEmbedding_ofLp).2 h1).mul_const (e j)
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Matrix.vecMulVec_apply, hx]

/-- `L²(D) ⊂ (H^{1/4}(D))^*`: `‖𝟙_D f‖_{H^{-1/4}(ℝ^d)} ≤ ‖f‖_{L²(D)}` for the dual norm tested with
`Φ e`, `e` a unit vector (10:11). -/
theorem sofrac_le_L2 {f : Vec d → Vec d} (hf : MemVectorL2 (cube (0 : Vec d) 0) f) {e : Vec d}
    (he : e ⬝ᵥ e = 1) :
    sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) ≤
      (∫⁻ x in cube (0 : Vec d) 0, ENNReal.ofReal (vecNormSq (f x))) ^ (1 / 2 : ℝ) := by
  simp only [sofrac_pairing_eq]
  refine (sgdual_le_L2 (by norm_num) (sofrac_field_memLp hf e)).trans (le_of_eq ?_)
  congr 1
  have hn : ∑ j, e j ^ 2 = 1 := by simpa [dotProduct, sq] using he
  have hm i : AEMeasurable (fun y ↦ ‖f y i‖ₑ ^ 2) (volume.restrict (cube (0 : Vec d) 0)) :=
    ((memLp_pi_iff.1 hf i).aestronglyMeasurable.aemeasurable.enorm).pow_const 2
  have hpt : ∀ y, ENNReal.ofReal (vecNormSq (f y)) = ∑ i, ‖f y i‖ₑ ^ 2 := fun y => by
    rw [vecNormSq, vecDot, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_self_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, sq]
  simp_rw [hpt]
  rw [lintegral_finsetSum' _ fun i _ => hm i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : ∀ j, ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖(Matrix.vecMulVec
      ((cube (0 : Vec d) 0).indicator f (WithLp.ofLp x)) e i j : ℝ)‖ₑ ^ 2 =
      ENNReal.ofReal (e j ^ 2) * ∫⁻ a in cube (0 : Vec d) 0, ‖f a i‖ₑ ^ 2 := fun j => by
    have h1 : ∀ x : EuclideanSpace ℝ (Fin d), ‖(Matrix.vecMulVec
        ((cube (0 : Vec d) 0).indicator f (WithLp.ofLp x)) e i j : ℝ)‖ₑ ^ 2 =
        ENNReal.ofReal (e j ^ 2) * (cube (0 : Vec d) 0).indicator (fun y ↦ ‖f y i‖ₑ ^ 2)
          (WithLp.ofLp x) := fun x => by
      by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0
      · simp only [Set.indicator_of_mem hx, Matrix.vecMulVec_apply, enorm_mul, mul_pow]
        rw [mul_comm]
        congr 1
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      · simp [Set.indicator_of_notMem hx]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      (PiLp.volume_preserving_ofLp (Fin d)).lintegral_comp_emb sofrac_measurableEmbedding_ofLp
        ((cube (0 : Vec d) 0).indicator fun y ↦ ‖f y i‖ₑ ^ 2),
      lintegral_indicator ivneg_measurableSet_cube]
  simp_rw [hj, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg (e j), hn,
    ENNReal.ofReal_one, one_mul]

end IntermittentField
