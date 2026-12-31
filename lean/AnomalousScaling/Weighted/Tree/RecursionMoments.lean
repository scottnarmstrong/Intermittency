module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import AnomalousScaling.Weighted.Recursion.ChildMoment
import AnomalousScaling.Weighted.Tree.ConditionalSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Ring

/-!
# Minkowski across the child averages and conditional moments

The finite and conditional (L^p) triangle inequalities for the terms of
the one-level recursion, AZ `sections/08-weighted.tex:618–621`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Minkowski for a normalized finite average of sums. -/
theorem tree_rpow_average_sum_le {ι J : Type*} (s : Finset J) (t : Finset ι)
    {p : ℝ} (hp : 1 ≤ p) (F : ι → J → ℝ≥0∞) :
    ((∑ j ∈ s, (∑ i ∈ t, F i j) ^ p) / s.card) ^ (1 / p) ≤
      ∑ i ∈ t, ((∑ j ∈ s, F i j ^ p) / s.card) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp0,
      Finset.sum_const_zero, ENNReal.zero_div, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), le_rfl]
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      have h := ENNReal.Lp_add_le s (F i) (fun j ↦ ∑ k ∈ t, F k j) hp
      have h' := (ENNReal.div_le_div_right h ((s.card : ℝ≥0∞) ^ (1 / p)))
      simp only [← ENNReal.div_rpow_of_nonneg _ _ hr, ENNReal.add_div] at h' ⊢
      exact h'.trans (add_le_add_right ih _)

/-- Conditioning a bound by weighted roots of child averages gives the same
bound with each child observable replaced by its conditional expectation. -/
theorem tree_conditional_combination_of_one_le {Ω ι J : Type*} {m g : MeasurableSpace Ω}
    {μ : @Measure Ω m} [IsFiniteMeasure μ] (hg : g ≤ m)
    (s : Finset J) (t : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    {L : Ω → ℝ≥0∞} (F : ι → J → Ω → ℝ≥0∞) (c : ι → Ω → ℝ≥0∞)
    (hF : ∀ i ∈ t, ∀ j ∈ s, AEMeasurable (F i j) μ)
    (hc : ∀ i ∈ t, Measurable[g] (c i))
    (hL : ∀ᵐ ω ∂μ, L ω ^ (1 / p) ≤
      ∑ i ∈ t, c i ω * ((∑ j ∈ s, F i j ω) / s.card) ^ (1 / p)) :
    ∀ᵐ ω ∂μ, μ⁻[L | g] ω ^ (1 / p) ≤
      ∑ i ∈ t, c i ω * ((∑ j ∈ s, μ⁻[F i j | g] ω) / s.card) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let A (i : ι) (ω : Ω) : ℝ≥0∞ := (∑ j ∈ s, F i j ω) / s.card
  let H (i : ι) (ω : Ω) : ℝ≥0∞ := c i ω ^ p * A i ω
  have hA i hi : AEMeasurable (A i) μ :=
    (Finset.aemeasurable_fun_sum _ (hF i hi)).div_const _
  have hH i hi : AEMeasurable (H i) μ :=
    (((hc i hi).mono hg le_rfl).pow_const p).aemeasurable.mul (hA i hi)
  have he (i : ι) (ω : Ω) : H i ω ^ (1 / p) = c i ω * A i ω ^ (1 / p) := by
    dsimp only [H]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
      one_div, ENNReal.rpow_rpow_inv hp0.ne']
  have hdom : ∀ᵐ ω ∂μ, L ω ^ (1 / p) ≤ ∑ i ∈ t, H i ω ^ (1 / p) :=
    hL.mono fun ω h ↦ by simpa only [he, A] using h
  have hpull (i : t) :
      ∀ᵐ ω ∂μ, μ⁻[H i | g] ω ^ (1 / p) =
        c i ω * ((∑ j ∈ s, μ⁻[F i j | g] ω) / s.card) ^ (1 / p) := by
    filter_upwards [tree_condLExp_rpow_mul hp0 hg (hc i i.2) (hA i i.2),
      tree_condLExp_average (g := g) s (hF i i.2)] with ω h₁ h₂
    exact h₁.trans (congrArg (fun x : ℝ≥0∞ ↦ c i ω * x ^ (1 / p)) h₂)
  filter_upwards [tree_condLExp_rpow_le_of_le_sum_of_one_le hp hg t hH hdom, ae_all_iff.2 hpull]
    with ω h hsum
  exact h.trans_eq (Finset.sum_congr rfl fun i hi ↦ hsum ⟨i, hi⟩)

open AnomalousScaling.Root Algsuperdiff.Frozen.Assumptions Homogenization

/-- The order specialization of `tree_conditional_combination_of_one_le`. -/
theorem tree_conditional_combination {Ω ι J : Type*} {m g : MeasurableSpace Ω}
    {μ : @Measure Ω m} [IsFiniteMeasure μ] (hg : g ≤ m)
    (s : Finset J) (t : Finset ι) {p : ℝ} (hp : 1 < p)
    {L : Ω → ℝ≥0∞} (F : ι → J → Ω → ℝ≥0∞) (c : ι → Ω → ℝ≥0∞)
    (hF : ∀ i ∈ t, ∀ j ∈ s, AEMeasurable (F i j) μ)
    (hc : ∀ i ∈ t, Measurable[g] (c i))
    (hL : ∀ᵐ ω ∂μ, L ω ^ (1 / p) ≤
      ∑ i ∈ t, c i ω * ((∑ j ∈ s, F i j ω) / s.card) ^ (1 / p)) :
    ∀ᵐ ω ∂μ, μ⁻[L | g] ω ^ (1 / p) ≤
      ∑ i ∈ t, c i ω * ((∑ j ∈ s, μ⁻[F i j | g] ω) / s.card) ^ (1 / p) :=
  tree_conditional_combination_of_one_le hg s t hp.le F c hF hc hL


/-- The recursion weight split into the three factors of Lemma `l.wt.split`. -/
theorem tree_recursionWeight_split {d : ℕ} [NeZero d] {h : ℕ} (w : Window d)
    (z : Fin d → ℤ) (ν : ℝ) (σ : ℤ → ℝ) (γ cstar cT cb ε : ℝ) (hε : 0 ≤ ε)
    (top : ℤ) (ω : ℤ → ShellField d) :
    let v := childWindow h w z
    let θ := thetaOne cT cstar γ h
    let Q := childWeight ν γ σ cb θ h v
    let Ch := ENNReal.ofReal (badConstant d h)
    ENNReal.ofReal (recursionWeight ν σ γ cstar cT cb ε h top w v ω) =
      (ENNReal.ofReal ε + Ch * (if θ < windowShellSum γ top w ω then 1 else 0)) * Q 0 ω +
        Ch * Q 1 ω + Q 2 ω := by
  classical
  intro v θ Q Ch
  have he : v.scale + (h : ℤ) = w.scale := sub_add_cancel _ _
  have hCh := (badConstant_pos d h).le
  let I₀ : ℝ := if θ < windowShellSum γ top w ω then 1 else 0
  let I₁ : ℝ := if θ / 2 < windowShellSum γ w.scale v ω then 1 else 0
  let I₂ : ℝ := if ω ∈ badEvent ν σ cb h v then 1 else 0
  have hI₀ : 0 ≤ I₀ := by dsimp only [I₀]; split_ifs <;> norm_num
  have hI₁ : 0 ≤ I₁ := by dsimp only [I₁]; split_ifs <;> norm_num
  have hI₂ : 0 ≤ I₂ := by dsimp only [I₂]; split_ifs <;> norm_num
  have h₀ : ENNReal.ofReal I₀ = if θ < windowShellSum γ top w ω then 1 else 0 := by
    dsimp only [I₀]; split_ifs <;> simp only [ENNReal.ofReal_zero, ENNReal.ofReal_one]
  have h₁ : Q 1 ω = ENNReal.ofReal I₁ := by
    simp only [Q, childWeight, Matrix.cons_val_one, Matrix.cons_val_zero, he, Set.indicator, Set.mem_ofPred_eq, I₁]
    split_ifs <;> simp only [ENNReal.ofReal_zero, ENNReal.ofReal_one]
  have h₂ : Q 2 ω = Ch * ENNReal.ofReal I₂ := by
    change (badEvent ν σ cb h v).indicator (fun _ ↦ Ch) ω = _
    by_cases H : ω ∈ badEvent ν σ cb h v
    · simp only [I₂, H, ite_true, Set.indicator_of_mem H, ENNReal.ofReal_one, mul_one]
    · simp only [I₂, H, ite_false, Set.indicator_of_notMem H, ENNReal.ofReal_zero, mul_zero]
  change ENNReal.ofReal (ε + badConstant d h * (I₀ + I₁ + I₂)) = _
  rw [h₁, h₂, ← h₀, show Q 0 ω = 1 from rfl, mul_one, ENNReal.ofReal_add hε (by positivity),
    ENNReal.ofReal_mul hCh, ENNReal.ofReal_add (add_nonneg hI₀ hI₁) hI₂, ENNReal.ofReal_add hI₀ hI₁]
  dsimp only [Ch]
  simp only [mul_add, add_assoc]

/-- Collect the affine and recursion coefficients, using the three split budgets. -/
theorem tree_recursion_sum_coeff_le {Ctr Csl χ Ch ε ς γ Υ I₀ I₁ : ℝ}
    (hCtr : 0 < Ctr) (hsl : 0 ≤ Csl) (h8 : 8 * Csl ≤ Ctr)
    (hχ : 0 ≤ χ) (hCh : 1 ≤ Ch) (hε : 0 ≤ ε) (_hς : 0 ≤ ς) (hς₁ : ς ≤ 1)
    (hγ : 0 ≤ γ) (hΥ : 0 ≤ Υ) (hI₀ : 0 ≤ I₀) (hI₁ : 0 ≤ I₁) :
    Csl * (Ctr⁻¹ + χ * Υ * (ς + (1 + ς) * (γ / Ch + I₀))) +
        (1 + ς) * Υ * (ε + Ch * I₁ + Ch * (γ / Ch) + γ) ≤
      1 / 8 + Υ * (Csl * χ * (ς + 2 * γ) + 2 * ε + 4 * γ + 2 * Csl * χ * I₀ + 2 * Ch * I₁) := by
  have hCh₀ : 0 < Ch := zero_lt_one.trans_le hCh
  have hγ' : γ / Ch ≤ γ := div_le_self hγ hCh
  have hcancel : Ch * (γ / Ch) = γ := by field_simp
  have hsl' : Csl * Ctr⁻¹ ≤ 1 / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hCtr]
    linarith only [h8]
  rw [hcancel]
  calc
    _ ≤ 1 / 8 + Csl * (χ * Υ * (ς + 2 * (γ + I₀))) +
        2 * Υ * (ε + Ch * I₁ + γ + γ) := by
      rw [mul_add]
      gcongr <;> linarith only [hς₁]
    _ = _ := by ring

end AnomalousScaling.Weighted
