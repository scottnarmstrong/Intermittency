module

public import ScalarMultifractal.Stationary.Laws.Blocks
public import ScalarMultifractal.Stationary.Laws.Windows
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The entropy inequality in the limit (Section 10b.1, Step 7)

Source: `sections/10b-heights.tex:44`. Suppose that under the uniform law of the words of length `n` the
exponential moment of `k⁻¹` times the sum of `F` over the windows of length `k` is at most `c^{n/k}` up to a
factor `e^{o(n)}`. Then for every attainable law `Q` with the mean entropy `t`, the mean of `F` over the
first `k` steps of the stationary chain is at most `log c + k (log₃ |A| - t) log 3`. -/

public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

/-- The number of the disjoint windows of length `k` used for the words of length `n`. -/
@[expose] def blockCount (k n : ℕ) : ℕ := n / k - 1

private theorem blockCount_bounds {k n : ℕ} (hk : k ≠ 0) (hn : k ≤ n) :
    blockCount k n * k + k ≤ n ∧ n ≤ blockCount k n * k + 2 * k := by
  have hk' := Nat.pos_of_ne_zero hk
  have h1 : 1 ≤ n / k := (Nat.one_le_div_iff hk').2 hn
  have h2 := Nat.div_add_mod n k
  have h3 := Nat.mod_lt n hk'
  obtain ⟨m, hm⟩ : ∃ m, n / k = m + 1 := ⟨n / k - 1, by lia⟩
  rw [blockCount, hm, Nat.add_sub_cancel]
  rw [hm, mul_add, mul_one, mul_comm] at h2
  constructor <;> lia

private theorem tendsto_blockCount {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * blockCount k n) atTop (𝓝 (k : ℝ)⁻¹) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have h2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h2)
  filter_upwards [eventually_ge_atTop k, eventually_ne_atTop 0] with n hn hn0
  obtain ⟨h3, h4⟩ := blockCount_bounds hk hn
  have h3' : (blockCount k n : ℝ) * k + k ≤ n := by exact_mod_cast h3
  have h4' : (n : ℝ) ≤ blockCount k n * k + 2 * k := by exact_mod_cast h4
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  have h5 : (n : ℝ)⁻¹ * blockCount k n - (k : ℝ)⁻¹ = -((n - blockCount k n * k) / (k * n)) := by
    field_simp
    ring
  rw [Real.dist_eq, h5, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_iff₀ (by positivity)]
  have h6 : 2 * (n : ℝ)⁻¹ * (k * n) = 2 * k := by field_simp
  linarith

private theorem tendsto_log_div : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp h1
  have h3 := h2.mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
  rw [zero_mul] at h3
  refine h3.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, id]
  field_simp

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {G : Type*}

/-- The normalized sum of `F` over the windows starting at the positions `j < blockCount k n * k`. -/
@[expose] noncomputable def windowSum (θ : A → G → G) (x : State A G) {k : ℕ}
    (F : (Fin k → State A G × A) → ℝ) (n : ℕ) (α : ℕ → A) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.range (blockCount k n * k), F fun l ↦ (states θ x α (j + l), α (j + l))

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private theorem window_dependsOn (θ : A → G → G) (x : State A G) {k : ℕ} (F : (Fin k → State A G × A) → ℝ)
    {j n : ℕ} (h : j + k ≤ n) :
    DependsOn (fun α ↦ F fun l ↦ (states θ x α (j + l), α (j + l))) (Iio n) := fun α β hα ↦ by
  refine congrArg F (funext fun l ↦ ?_)
  have hl : j + l < n := (Nat.add_lt_add_left l.2 j).trans_le h
  exact Prod.ext (states_dependsOn θ x _ fun i hi ↦ hα i ((mem_Iio.1 hi).trans hl)) (hα _ hl)

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- **The mean of `F` over the stationary chain.** -/
theorem integral_windowLaw_le {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) {x : State A G}
    {Q : ProbabilityMeasure (State A G)} (hQ : IsAttainable θ x Q) {k : ℕ} (hk : k ≠ 0)
    (F : (Fin k → State A G × A) →ᵇ ℝ) {c : ℝ}
    (hF : ∀ᶠ n : ℕ in atTop, Real.log (∫ α, Real.exp (windowSum θ x F n α) ∂(uniformAddress A : Measure (ℕ → A))) ≤
      blockCount k n * c + 2 * Real.log ((n : ℝ) + 1)) :
    ∫ p, F p ∂windowLaw θ (Q : Measure (State A G)) k ≤
      c + k * (Real.log 3 * (Real.logb 3 (Fintype.card A) - ∫ y, digitEntropy y.1 ∂(Q : Measure (State A G)))) := by
  obtain ⟨R, φ, hφ, -, hKL, hQ⟩ := hQ
  have hφt := hφ.tendsto_atTop
  have h1 := tendsto_mean_window hθ hφt hKL hQ k F
  have h2 := tendsto_meanInformation_self (P := x.1) (g := x.2) hφt hKL hQ
  rw [integral_windowLaw hθ]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h3 := (((h2.const_sub (Real.logb 3 (Fintype.card A))).const_mul (Real.log 3)).add
    (((tendsto_blockCount hk).comp hφt).mul_const c |>.add ((tendsto_log_div.comp hφt).const_mul 2))).const_mul
      (k : ℝ) |>.add (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφt).const_mul (2 * k * ‖F‖))
  refine le_of_tendsto_of_tendsto h1 h3 ?_ |>.trans_eq ?_
  swap
  · field_simp
    ring
  filter_upwards [hφt.eventually hF, hφt.eventually_ge_atTop k, hφt.eventually_ne_atTop 0] with m h4 h5 h6
  set n := φ m
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero h6)
  obtain ⟨h7, h8⟩ := blockCount_bounds hk h5
  let W (j : ℕ) : ℝ := ∫ α, F (fun l ↦ (states θ x α (j + l), α (j + l))) ∂(R n : Measure (ℕ → A))
  have hWd {j : ℕ} := window_dependsOn θ x F (j := j) le_rfl
  have hW (j : ℕ) : |W j| ≤ ‖F‖ := by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun α ↦ F.norm_coe_le_norm _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hdep : DependsOn (windowSum θ x F n) (Iio n) := fun α β h ↦ congrArg ((k : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun j hj ↦ window_dependsOn θ x F
      ((Nat.add_le_add_right (Finset.mem_range.1 hj).le k).trans h7) h)
  have h9 : ∫ α, windowSum θ x F n α ∂(R n : Measure (ℕ → A)) =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range (blockCount k n * k), W j := by
    simp only [windowSum]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_of_dependsOn (R n) hWd]
  have h10 := (integral_le_log_integral_exp (R n) h6 hdep).trans (add_le_add_right h4 _)
  rw [h9] at h10
  have h11 : ∑ j ∈ Finset.range n, W j ≤ ∑ j ∈ Finset.range (blockCount k n * k), W j + 2 * k * ‖F‖ := by
    obtain ⟨e, he⟩ : ∃ e, n = blockCount k n * k + e := ⟨n - blockCount k n * k, by lia⟩
    have he2 : (e : ℝ) ≤ 2 * k := by exact_mod_cast (show e ≤ 2 * k by lia)
    have hsplit := Finset.sum_range_add W (blockCount k n * k) e
    rw [← he] at hsplit
    rw [hsplit]
    refine add_le_add_right ((Finset.sum_le_card_nsmul _ _ ‖F‖ fun j _ ↦ (le_abs_self _).trans (hW _)).trans ?_) _
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right he2 (norm_nonneg F)
  have h12 := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul] at h12
  refine (mul_le_mul_of_nonneg_left (h11.trans (add_le_add_left h12 _))
    (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)).trans_eq ?_
  change (n : ℝ)⁻¹ * _ = k * (Real.log 3 * (Real.logb 3 (Fintype.card A) - meanInformation (R n) (R n) n) +
    ((n : ℝ)⁻¹ * blockCount k n * c + 2 * ((n : ℝ)⁻¹ * Real.log ((n : ℝ) + 1)))) + 2 * k * ‖F‖ * (n : ℝ)⁻¹
  field_simp

end ScalarMultifractal.Stationary
