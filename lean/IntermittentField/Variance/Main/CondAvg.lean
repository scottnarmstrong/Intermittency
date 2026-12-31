module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
import IntermittentField.Variance.Fresh.Variance
import IntermittentField.Variance.Main.Cond

/-! # The conditional variance of an average with finite range of dependence

`06-genealogy.tex:180`. If `U = (U_i)` is independent of `T = (T_i)`, the `U_i` are independent unless
`near i j` (and every `i` has few near indices), and `A_i` are bounded by `S`, then the average of
`A_i(U_i, T_i)` differs from its conditional expectation given `T` by a mean square at most `p S²`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace IntermittentField

theorem crvar2_cond_avg {Ω ι E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace E] [MeasurableSpace F] [Fintype ι] [Nonempty ι]
    {U : Ω → ι → E} {T : Ω → ι → F} (hU : ∀ i, AEMeasurable (fun ω ↦ U ω i) μ)
    (hT : ∀ i, AEMeasurable (fun ω ↦ T ω i) μ) (hind : IndepFun U T μ) {A : ι → E → F → ℝ}
    (hA : ∀ i, Measurable (Function.uncurry (A i))) {S p : ℝ} (hS : ∀ i u t, |A i u t| ≤ S)
    (near : ι → ι → Prop) [DecidableRel near]
    (hp : ∀ i, ((univ.filter (near i)).card : ℝ) ≤ Fintype.card ι * p)
    (hfar : ∀ i j, ¬ near i j → IndepFun (fun ω ↦ U ω i) (fun ω ↦ U ω j) μ) :
    ∫ ω, ((∑ i, A i (U ω i) (T ω i)) / Fintype.card ι -
        (∑ i, ∫ ω', A i (U ω' i) (T ω i) ∂μ) / Fintype.card ι) ^ 2 ∂μ ≤ p * S ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let Φ : (ι → E) → (ι → F) → ℝ := fun u t ↦ (∑ i, A i (u i) (t i)) / Fintype.card ι
  have hΦ : Measurable (Function.uncurry Φ) := by
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const _
    have : Measurable fun z : (ι → E) × (ι → F) ↦ (z.1 i, z.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (hA i).comp this
  have hΦS (u t) : |Φ u t| ≤ S := by
    simp only [Φ, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hS i _ _).trans_eq
      (by simp [mul_comm]))
  have hUa : AEMeasurable U μ := aemeasurable_pi_iff.2 hU
  have hTa : AEMeasurable T μ := aemeasurable_pi_iff.2 hT
  have hint (i : ι) (t : F) : Integrable (fun ω ↦ A i (U ω i) t) μ :=
    Integrable.of_bound (((hA i).of_uncurry_right.comp_aemeasurable (hU i)).aestronglyMeasurable) S
      (.of_forall fun ω ↦ by simpa using hS i _ t)
  have key := crvar2_integral_sq_sub_le hUa hTa hind hΦ hΦS (B := p * S ^ 2) fun t ↦ by
    have hf (i : ι) : MemLp (fun ω ↦ A i (U ω i) (t i)) 2 μ :=
      MemLp.of_bound (((hA i).of_uncurry_right.comp_aemeasurable (hU i)).aestronglyMeasurable) S
        (.of_forall fun ω ↦ by simpa using hS i _ _)
    refine Variance.variance_average_le_of_range hf (B := S ^ 2) (sq_nonneg _) (fun i ↦ ?_) near hp
      fun i j h ↦ (hfar i j h).comp (hA i).of_uncurry_right (hA j).of_uncurry_right
    refine (variance_le_expectation_sq (hf i).aestronglyMeasurable).trans ?_
    calc ∫ ω, (A i (U ω i) (t i)) ^ 2 ∂μ ≤ ∫ _ω, S ^ 2 ∂μ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
            (.of_forall fun ω ↦ by
              have := pow_le_pow_left₀ (abs_nonneg _) (hS i (U ω i) (t i)) 2
              simpa only [sq_abs] using this)
      _ = S ^ 2 := by simp
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun ω ↦ ?_)) key
  simp only [Φ]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ hint i (T ω i)]

end IntermittentField
