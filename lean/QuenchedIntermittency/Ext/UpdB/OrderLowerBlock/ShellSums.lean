module

public import AnomalousScaling.Prelim.CountGeo.ShellSize
public import QuenchedIntermittency.Separation.Background.Errors.Jbound
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The derivatives of the shells above a scale

Section 11, Step 6e (`12-order.tex:331, 341`): on `□_l`, the bounds `M_k(□_l) ≤ √T 3^{s max(l-k,0)/2}` of Step
6d, summed over the shells. The shells above `l` have a drift of size `C √T 3^{γl} 3^{-l}` with an absolute
constant; the shells between `l - N` and `l` cost a factor which depends on `N`.
-/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions AnomalousScaling
open QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerBlock

variable {d : ℕ}

/-- `∑_{l < k ≤ m} 3^{(γ-1)k} ≤ 2 · 3^{(γ-1)l}` for `γ ≤ 1/2`. -/
theorem sum_rpow_outer_le {γ : ℝ} (hγ : γ ≤ 1 / 2) (l m : ℤ) :
    ∑ k ∈ Finset.Ioc l m, (3 : ℝ) ^ (γ * k - k) ≤ 2 * (3 : ℝ) ^ (γ * l - l) := by
  rcases le_or_gt m l with h | h
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = l + n := ⟨(m - l).toNat, by omega⟩
  clear h
  -- the partial sums satisfy a sharper bound, proved by induction
  have key : ∀ n : ℕ, ∑ k ∈ Finset.Ioc l (l + n), (3 : ℝ) ^ (γ * k - k) ≤
      2 * (3 : ℝ) ^ (γ * l - l) - 2 * (3 : ℝ) ^ (γ * (l + n : ℤ) - (l + n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : Finset.Ioc l (l + (n + 1 : ℕ)) = insert (l + (n + 1 : ℕ)) (Finset.Ioc l (l + n)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ioc]; push_cast; omega
      rw [h1, Finset.sum_insert (by simp)]
      set x : ℝ := (3 : ℝ) ^ (γ * (l + (n + 1 : ℕ) : ℤ) - (l + (n + 1 : ℕ) : ℤ)) with hx
      have hx0 : 0 < x := Real.rpow_pos_of_pos three_pos _
      have h2 : (3 : ℝ) ^ (γ * (l + n : ℤ) - (l + n : ℤ)) = (3 : ℝ) ^ (1 - γ) * x := by
        rw [hx, ← Real.rpow_add three_pos]; congr 1; push_cast; ring
      have h3 : (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (1 - γ) := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith only [hγ] : (1 / 2 : ℝ) ≤ 1 - γ))
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      rw [h2] at ih
      have h4 := mul_le_mul_of_nonneg_right h3 hx0.le
      linarith only [ih, h4]
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (γ * (l + n : ℤ) - (l + n : ℤ)) := Real.rpow_pos_of_pos three_pos _
  linarith only [key n, h1]

/-- The outer shells: with an absolute constant, `∑_{l < k ≤ m} |∇j_k| ≤ 2 √T 3^{(γ-1)l}` on `□_l`. -/
theorem sum_deriv_outer_le {γ T : ℝ} (hγ : γ ≤ 1 / 2) {l m : ℤ}
    {ω : ℤ → ShellField d} (h : ∀ k ≤ m, countShellSup γ k (cube 0 l) (ω k) ≤
      ENNReal.ofReal (qibZetaBound T l k)) {y : Vec d} (hy : y ∈ cube (0 : Vec d) l) :
    ∑ k ∈ Finset.Ioc l m, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
      2 * Real.sqrt T * (3 : ℝ) ^ (γ * l - l) := by
  have hs := Real.sqrt_nonneg T
  have h1 (k : ℤ) (hk : k ∈ Finset.Ioc l m) :
      ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
        Real.sqrt T * (3 : ℝ) ^ (γ * k - k) := by
    have hk' := Finset.mem_Ioc.1 hk
    have hz : qibZetaBound T l k = Real.sqrt T := by
      have : (l : ℝ) ≤ k := by exact_mod_cast hk'.1.le
      rw [qibZetaBound, max_eq_right (by linarith only [this]), mul_zero, zero_div, Real.rpow_zero,
        mul_one]
    have h2 := h k hk'.2
    rw [hz] at h2
    exact (countShellSup_bounds hs h2 hy).2.1.trans_eq (mul_comm _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (sum_rpow_outer_le hγ l m) hs
  linarith only [h2]

/-- The shells above `b = l - N`: both derivatives, with a factor which depends on `N`. -/
theorem sum_deriv_block_le {γ T : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (N : ℕ) {l m : ℤ}
    (hm : l ≤ m) {ω : ℤ → ShellField d} (h : ∀ k ≤ m, countShellSup γ k (cube 0 l) (ω k) ≤
      ENNReal.ofReal (qibZetaBound T l k)) {y : Vec d} (hy : y ∈ cube (0 : Vec d) l) :
    ∑ k ∈ Finset.Ioc (l - N) m, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
        (2 + N * 27 ^ N) * Real.sqrt T * (3 : ℝ) ^ (γ * l - l) ∧
      ∑ k ∈ Finset.Ioc (l - N) m,
          ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤
        (2 + N * 27 ^ N) * Real.sqrt T * (3 : ℝ) ^ (γ * l - 2 * l) := by
  have hs := Real.sqrt_nonneg T
  have hsplit (f : ℤ → ℝ) : ∑ k ∈ Finset.Ioc (l - N) m, f k =
      ∑ k ∈ Finset.Ioc (l - N) l, f k + ∑ k ∈ Finset.Ioc l m, f k := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (by omega) hm,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  have hcard : ((Finset.Ioc (l - N) l).card : ℝ) = N := by
    rw [Int.card_Ioc]; simp
  have hbd (k : ℤ) (hk : k ≤ m) := countShellSup_bounds
    (show 0 ≤ qibZetaBound T l k from mul_nonneg hs (Real.rpow_nonneg three_pos.le _)) (h k hk) hy
  -- one inner shell
  have hin (k : ℤ) (hk : k ∈ Finset.Ioc (l - N) l) (e : ℝ) (he0 : 0 ≤ e) (he : e ≤ 2) :
      (3 : ℝ) ^ (γ * k - e * k) * qibZetaBound T l k ≤
        27 ^ N * Real.sqrt T * (3 : ℝ) ^ (γ * l - e * l) := by
    have hk' := Finset.mem_Ioc.1 hk
    have h1 : (k : ℝ) ≤ l := by exact_mod_cast hk'.2
    have h2 : (l : ℝ) - N ≤ k := by exact_mod_cast hk'.1.le
    rw [qibZetaBound, max_eq_left (by linarith only [h1]), qibS]
    have h27 : (27 : ℝ) ^ N = (3 : ℝ) ^ (3 * (N : ℝ)) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
    rw [h27, mul_left_comm, ← Real.rpow_add three_pos, mul_comm ((3 : ℝ) ^ (3 * (N : ℝ))),
      mul_assoc, ← Real.rpow_add three_pos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hs
    have h3 : 0 ≤ (l : ℝ) - k := by linarith only [h1]
    have h4 := mul_le_mul_of_nonneg_right he h3
    have h5 := mul_nonneg hγ0 h3
    linarith only [h2, h3, h4, h5]
  constructor
  · rw [hsplit]
    have h1 : ∑ k ∈ Finset.Ioc (l - N) l, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
        N * (27 ^ N * Real.sqrt T * (3 : ℝ) ^ (γ * l - l)) := by
      rw [← hcard, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
      have h2 := hin k hk 1 zero_le_one (by norm_num)
      rw [one_mul, one_mul] at h2
      exact (hbd k ((Finset.mem_Ioc.1 hk).2.trans hm)).2.1.trans h2
    linarith only [h1, sum_deriv_outer_le hγ h hy]
  · rw [hsplit]
    have h1 : ∑ k ∈ Finset.Ioc (l - N) l,
        ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤
        N * (27 ^ N * Real.sqrt T * (3 : ℝ) ^ (γ * l - 2 * l)) := by
      rw [← hcard, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun k hk ↦
        (hbd k ((Finset.mem_Ioc.1 hk).2.trans hm)).2.2.trans (hin k hk 2 (by norm_num) le_rfl)
    have h2 : ∑ k ∈ Finset.Ioc l m,
        ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤
        2 * Real.sqrt T * (3 : ℝ) ^ (γ * l - 2 * l) := by
      have h3 (k : ℤ) (hk : k ∈ Finset.Ioc l m) :
          ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤
            Real.sqrt T * (3 : ℝ) ^ (-(l : ℝ)) * (3 : ℝ) ^ (γ * k - k) := by
        have hk' := Finset.mem_Ioc.1 hk
        have hlk : (l : ℝ) ≤ k := by exact_mod_cast hk'.1.le
        refine (hbd k hk'.2).2.2.trans ?_
        rw [qibZetaBound, max_eq_right (by linarith only [hlk]), mul_zero, zero_div, Real.rpow_zero,
          mul_one, mul_comm, mul_assoc, ← Real.rpow_add three_pos]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hs
        linarith only [hlk]
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_rpow_outer_le hγ l m) (by positivity)).trans_eq ?_
      rw [show γ * (l : ℝ) - 2 * l = -(l : ℝ) + (γ * l - l) by ring, Real.rpow_add three_pos]
      ring
    linarith only [h1, h2]

end QuenchedIntermittency.OrderLowerBlock
