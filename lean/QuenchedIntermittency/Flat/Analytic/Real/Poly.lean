module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Uniform bounds for homogeneous polynomials from a bound on a ball

If the diagonal `y ↦ p(y, …, y)` of a continuous `k`-linear map is bounded by `M` on a ball
`B(y₀, ε)` (not necessarily centred at `0`), then it is bounded by `6^k M` on the centred ball
`B(0, ε)`. Proof: `k! p(w', …, w') = Δ^k_{w'} q (0)` for the degree-`k` polynomial
`q(t) = p(y₀ + t w', …)`, and `k^k / k! ≤ e^k`. Used for the continuity part of the real-analyticity
(Banach–Steinhaus on the homogeneous terms). -/

public section

open Finset

namespace QuenchedIntermittency

/-- The `k`-th finite-difference moments: `∑_j (-1)^{k-j} C(k,j) j^i = k!` if `i = k`, `0` if `i < k`. -/
theorem qianalytic_fdMoment (k i : ℕ) (hi : i ≤ k) :
    ∑ j ∈ range (k + 1), ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) * (j : ℝ) ^ i =
      if i = k then (k.factorial : ℝ) else 0 := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun r : ℝ ↦ r ^ i) k 0
  have h' : ∑ j ∈ range (k + 1), ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) * (j : ℝ) ^ i =
      (fwdDiff 1)^[k] (fun r : ℝ ↦ r ^ i) 0 := by
    rw [h]; refine sum_congr rfl fun j _ ↦ ?_
    simp [zsmul_eq_mul]
  rw [h']
  rcases hi.lt_or_eq with hlt | rfl
  · simp [fwdDiff_iter_pow_eq_zero_of_lt hlt, hlt.ne]
  · simp [fwdDiff_iter_eq_factorial]

/-- Expansion of the diagonal of a multilinear map at `y₀ + t • w`. -/
theorem qianalytic_diag_expand {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ X) E) (y₀ w : X) (t : ℝ) :
    p (fun _ ↦ y₀ + t • w) =
      ∑ S : Finset (Fin k), t ^ (Sᶜ).card • p (S.piecewise (fun _ ↦ y₀) (fun _ ↦ w)) := by
  classical
  have h : p (fun _ ↦ y₀ + t • w) =
      ∑ S : Finset (Fin k), p (S.piecewise (fun _ ↦ y₀) (fun _ ↦ t • w)) :=
    p.map_add_univ (fun _ ↦ y₀) (fun _ ↦ t • w)
  rw [h]
  refine sum_congr rfl fun S _ ↦ ?_
  have : S.piecewise (fun _ : Fin k ↦ y₀) (fun _ ↦ t • w) =
      fun i ↦ (if i ∈ S then (1 : ℝ) else t) • S.piecewise (fun _ ↦ y₀) (fun _ ↦ w) i := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [this, p.map_smul_univ]
  congr 1
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 2
  ext i
  simp

/-- The `k`-th finite difference of the polynomial `t ↦ p(y₀ + t w, …)` at `0`, with step `1`, is
`k! p(w, …, w)`. -/
theorem qianalytic_fdiff {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ X) E) (y₀ w : X) :
    ∑ j ∈ range (k + 1), ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) • p (fun _ ↦ y₀ + (j : ℝ) • w) =
      (k.factorial : ℝ) • p (fun _ ↦ w) := by
  classical
  simp_rw [qianalytic_diag_expand, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul]
  rw [sum_eq_single (∅ : Finset (Fin k))]
  · simp [qianalytic_fdMoment k k le_rfl]
  · intro S _ hS
    have hlt : (Sᶜ).card < k := by
      simpa using (card_compl_lt_iff_nonempty S).2 (nonempty_iff_ne_empty.2 hS)
    simp [qianalytic_fdMoment k _ hlt.le, hlt.ne]
  · simp

/-- A bound `M` on `p(y, …, y)` on the ball `B(y₀, ε)` gives the bound `6^k M` on `B(0, ε)`. -/
theorem qianalytic_diag_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ X) E) {y₀ w : X} {ε M : ℝ}
    (hM : ∀ u : X, ‖u‖ < ε → ‖p (fun _ ↦ y₀ + u)‖ ≤ M) (hw : ‖w‖ < ε) :
    ‖p (fun _ ↦ w)‖ ≤ 6 ^ k * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using (norm_nonneg w).trans_lt hw))
  set w' : X := (k : ℝ)⁻¹ • w with hw'
  have hj : ∀ j ∈ range (k + 1), ‖(j : ℝ) • w'‖ < ε := by
    intro j hj
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa [hw'] using hw.trans_le' (norm_nonneg w) |>.trans_le' le_rfl
    · calc ‖(j : ℝ) • w'‖ = (j : ℝ) / k * ‖w‖ := by
            rw [hw', smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
              div_eq_inv_mul, mul_comm (j : ℝ)]
        _ ≤ 1 * ‖w‖ := by gcongr; rw [div_le_one (by exact_mod_cast hk)]; exact hjk
        _ < ε := by simpa using hw
  have hdiff := qianalytic_fdiff p y₀ w'
  have h1 : (k.factorial : ℝ) * ‖p (fun _ ↦ w')‖ ≤ 2 ^ k * M := by
    calc (k.factorial : ℝ) * ‖p (fun _ ↦ w')‖ = ‖(k.factorial : ℝ) • p (fun _ ↦ w')‖ := by
            rw [norm_smul, Real.norm_natCast]
      _ = ‖∑ j ∈ range (k + 1), ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) •
            p (fun _ ↦ y₀ + (j : ℝ) • w')‖ := by rw [hdiff]
      _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * M := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun j hj' ↦ ?_)
            rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Real.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hM _ (hj j hj')) (Nat.cast_nonneg _)
      _ = 2 ^ k * M := by
            rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
  have h2 : p (fun _ ↦ w) = (k : ℝ) ^ k • p (fun _ ↦ w') := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp only [Nat.cast_zero, pow_zero, one_smul]
      congr 1; funext i; exact Fin.elim0 i
    · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have := p.map_smul_univ (fun _ ↦ (k : ℝ)) (fun _ ↦ w')
      simp only [prod_const, card_univ, Fintype.card_fin] at this
      rw [← this]
      congr 1
      funext i
      simp [hw', smul_smul, mul_inv_cancel₀ hk']
  have h3 : (k : ℝ) ^ k / k.factorial ≤ 3 ^ k := by
    calc (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) k
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ k := by gcongr; exact Real.exp_one_lt_three.le
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [h2, norm_smul, norm_pow, Real.norm_natCast]
  calc (k : ℝ) ^ k * ‖p (fun _ ↦ w')‖ = ((k : ℝ) ^ k / k.factorial) * (k.factorial * ‖p (fun _ ↦ w')‖) := by
        field_simp
    _ ≤ 3 ^ k * (2 ^ k * M) := by gcongr
    _ = 6 ^ k * M := by rw [← mul_assoc, ← mul_pow]; norm_num

end QuenchedIntermittency
