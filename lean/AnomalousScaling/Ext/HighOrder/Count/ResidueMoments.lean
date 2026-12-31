module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration

/-! # Exponential moments of sums of columns independent within residue classes -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace AnomalousScaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem count_exp_rpow (x p : ℝ) :
    ENNReal.ofReal (Real.exp x) ^ p = ENNReal.ofReal (Real.exp (x * p)) := by
  rw [Real.exp_mul]
  exact (ENNReal.ofReal_rpow_of_pos (Real.exp_pos _))

private theorem count_residue_finite_moment {Z : ℤ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hind : ∀ b : ℤ, iIndepFun (fun (j : ℤ) ↦ Z (j * 3 + b)) μ)
    {t : ℝ} {D : ℤ → ℝ}
    (hm : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * t * Z i ω)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (D i))) (S : Finset ℤ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, Z i ω)) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((∑ i ∈ S, D i) / 3)) := by
  classical
  let R := Finset.Icc (0 : ℤ) 2
  let S' (b : ℤ) := S.filter fun i ↦ i % 3 = b
  let F (b : ℤ) (ω : Ω) := ENNReal.ofReal (Real.exp (3 * t * ∑ i ∈ S' b, Z i ω))
  have hpart (g : ℤ → ℝ) : ∑ b ∈ R, ∑ i ∈ S' b, g i = ∑ i ∈ S, g i :=
    Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_Icc.mpr
      ⟨Int.emod_nonneg i (by decide), by have := Int.emod_lt_of_pos i (by decide : (0 : ℤ) < 3); omega⟩) g
  have hF (b : ℤ) : Measurable (F b) := by
    exact ((Finset.measurable_sum _ fun i _ ↦ hZ i).const_mul _).exp.ennreal_ofReal
  have hprod (c : ℝ) (g : ℤ → ℝ) :
      ∏ b ∈ R, ENNReal.ofReal (Real.exp ((∑ i ∈ S' b, g i) * c)) =
        ENNReal.ofReal (Real.exp ((∑ i ∈ S, g i) * c)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
      ← Finset.sum_mul, hpart]
  have hb (b : ℤ) : (∫⁻ ω, F b ω ∂μ) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ S' b, D i)) := by
    let X (i : ℤ) (ω : Ω) := ENNReal.ofReal (Real.exp (3 * t * Z i ω))
    have hx (i : ℤ) : Measurable (X i) := ((hZ i).const_mul _).exp.ennreal_ofReal
    have hi : iIndepFun (fun i : S' b ↦ X i) μ := by
      have inj : Function.Injective (fun i : S' b ↦ (i : ℤ) / 3) := by
        intro i j hij
        have hi := (Finset.mem_filter.mp i.property).2
        have hj := (Finset.mem_filter.mp j.property).2
        apply Subtype.ext
        dsimp only at hij
        omega
      have hh := ((hind b).precomp inj).comp
        (fun _ z ↦ ENNReal.ofReal (Real.exp (3 * t * z)))
        (fun _ ↦ (measurable_id.const_mul _).exp.ennreal_ofReal)
      have he (i : S' b) : (i : ℤ) / 3 * 3 + b = i := by
        have hi := (Finset.mem_filter.mp i.property).2
        omega
      simpa only [X, Function.comp_def, he] using hh
    calc
      _ = ∫⁻ ω, ∏ i ∈ (S' b).attach, X i ω ∂μ := by
        apply lintegral_congr
        intro ω
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
          ← Finset.mul_sum, Finset.sum_attach (S' b) (fun i ↦ Z i ω)]
      _ = ∏ i ∈ (S' b).attach, ∫⁻ ω, X i ω ∂μ :=
        lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi (fun i ↦ hx i)
      _ ≤ ∏ i ∈ (S' b).attach, ENNReal.ofReal (Real.exp (D i)) :=
        Finset.prod_le_prod fun i _ ↦ hm i
      _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.sum_attach (S' b) D]
  calc
    _ = ∫⁻ ω, ∏ b ∈ R, F b ω ^ (1 / 3 : ℝ) ∂μ := by
      apply lintegral_congr
      intro ω
      simp only [F, count_exp_rpow]
      have he (y : ℝ) : 3 * t * y * (1 / 3) = y * t := by ring
      rw [Finset.prod_congr rfl (fun b _ ↦ congrArg _ (congrArg _ (he _))), hprod]
      rw [mul_comm]
    _ ≤ ∏ b ∈ R, (∫⁻ ω, F b ω ∂μ) ^ (1 / 3 : ℝ) :=
      ENNReal.lintegral_prod_norm_pow_le R (fun b _ ↦ (hF b).aemeasurable)
        (by norm_num [R, Int.card_Icc]) (fun _ _ ↦ by norm_num)
    _ ≤ ∏ b ∈ R, ENNReal.ofReal (Real.exp (∑ i ∈ S' b, D i)) ^ (1 / 3 : ℝ) :=
      Finset.prod_le_prod fun b _ ↦ ENNReal.rpow_le_rpow (hb b) (by norm_num)
    _ = _ := by simp_rw [count_exp_rpow]; rw [hprod, one_div, ← div_eq_mul_inv]

/-- Hölder over the three residue classes, followed by independence within each class. -/
theorem count_residue_exp_moment {Z : ℤ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hZ₀ : ∀ i ω, 0 ≤ Z i ω)
    (hind : ∀ b : ℤ, iIndepFun (fun (j : ℤ) ↦ Z (j * 3 + b)) μ)
    {t : ℝ} (ht : 0 ≤ t) {D : ℤ → ℝ} (hD : ∀ i, 0 ≤ D i) (hs : Summable D)
    (hm : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * t * Z i ω)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (D i))) :
    (0 < t → ∀ᵐ ω ∂μ, Summable (fun i ↦ Z i ω)) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑' i : ℤ, Z i ω)) ∂μ) ≤
        ENNReal.ofReal (Real.exp ((∑' i : ℤ, D i) / 3)) := by
  let F (S : Finset ℤ) (ω : Ω) := ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, Z i ω))
  have hF (S : Finset ℤ) : Measurable (F S) :=
    ((Finset.measurable_sum _ fun i _ ↦ hZ i).const_mul _).exp.ennreal_ofReal
  have hmono : Monotone F := fun _ _ h ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ ↦ hZ₀ i ω)) ht))
  have hsup : (∫⁻ ω, ⨆ S, F S ω ∂μ) ≤
      ENNReal.ofReal (Real.exp ((∑' i : ℤ, D i) / 3)) := by
    rw [lintegral_iSup_directed_of_measurable hF hmono.directed_le]
    refine iSup_le fun S ↦ (count_residue_finite_moment hZ hind hm S).trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (Summable.sum_le_tsum _ (fun i _ ↦ hD i) hs) (by norm_num)))
  have hae (ht' : 0 < t) : ∀ᵐ ω ∂μ, Summable (fun i ↦ Z i ω) := by
    filter_upwards [ae_lt_top (Measurable.iSup hF) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup)] with ω hω
    refine summable_of_sum_le (c := (⨆ S, F S ω).toReal / t) (fun i ↦ hZ₀ i ω) fun S ↦ ?_
    have h := (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (le_iSup (fun S ↦ F S ω) S)
    apply (le_div_iff₀ ht').2
    have hex := Real.add_one_le_exp (t * ∑ i ∈ S, Z i ω)
    linarith only [h, hex]
  refine ⟨hae, ?_⟩
  refine (lintegral_mono (g := fun ω ↦ ⨆ S, F S ω) fun ω ↦ ?_).trans hsup
  by_cases h : Summable (fun i ↦ Z i ω)
  · apply le_of_tendsto
      ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
        continuous_id))).continuousAt.tendsto.comp h.hasSum)
    exact Eventually.of_forall fun S ↦ le_iSup (fun S ↦ F S ω) S
  · rw [tsum_eq_zero_of_not_summable h]
    exact (show _ ≤ F ∅ ω by simp [F]).trans (le_iSup (fun S ↦ F S ω) ∅)

end AnomalousScaling
