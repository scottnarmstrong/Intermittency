module

public import MatrixChaos.Frozen.Defs.wedgeNorm
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.DetExpansion
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # Local Taylor expansion of a real power of the transformed volume -/

public section

open Asymptotics Filter Matrix Topology

namespace MatrixChaos.Lengths

variable {d k : ℕ}

private theorem frobNorm_le_pi_norm_mul (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A ≤ d * ‖Matrix.of.symm A‖ := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
  rw [frobNorm_sq_eq_sum_entries]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖Matrix.of.symm A‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have H := (norm_le_pi_norm (Matrix.of.symm A i) j).trans (norm_le_pi_norm _ i)
      change ‖A i j‖ ≤ ‖Matrix.of.symm A‖ at H
      calc
        A i j ^ 2 = ‖A i j‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) H 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem frobNorm_isBigO_of_entries {α : Type*} {l : Filter α} {r : α → ℝ}
    {A : α → Matrix (Fin k) (Fin k) ℝ} (h : ∀ a b, (fun x => A x a b) =O[l] r) :
    (fun x => frobNorm (A x)) =O[l] r := by
  have H : (fun x => Matrix.of.symm (A x)) =O[l] r :=
    isBigO_pi.mpr fun a => isBigO_pi.mpr fun b => h a b
  refine (isBigO_of_le' (c := (k : ℝ)) l fun x => ?_).trans H
  rw [Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg _)]
  exact frobNorm_le_pi_norm_mul _

private theorem pow_isBigO_pow_at_zero {α : Type*} {l : Filter α} {r : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) {m n : ℕ} (hmn : m ≤ n) :
    (fun x => r x ^ n) =O[l] fun x => r x ^ m := by
  have he : ∀ᶠ x in l, ‖r x‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hr.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [he] with x hx
  simpa only [norm_pow, one_mul] using pow_le_pow_of_le_one (norm_nonneg _) hx.le hmn

private theorem tendsto_zero_of_isBigO_zero {α : Type*} {l : Filter α} {a r : α → ℝ}
    (h : a =O[l] r) (hr : Tendsto r l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.isBigOWith
  exact squeeze_zero_norm' hC.bound (by simpa only [mul_zero, norm_zero] using hr.norm.const_mul C)

private theorem exp_quadratic_of_log_expansion {α : Type*} {l : Filter α} {r f L Q : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hL : L =O[l] r) (hQ : Q =O[l] fun x => r x ^ 2)
    (hf : (fun x => f x - L x - Q x) =O[l] fun x => r x ^ 3) :
    (fun x => Real.exp (f x) - 1 - L x - (Q x + L x ^ 2 / 2)) =O[l] fun x => r x ^ 3 := by
  have hdiff : (fun x => f x - L x) =O[l] fun x => r x ^ 2 := by
    refine ((hf.trans (pow_isBigO_pow_at_zero hr (by decide : 2 ≤ 3))).add hQ).congr_left ?_
    intro x
    ring
  have h₂₁ : (fun x => r x ^ 2) =O[l] r := by
    simpa only [pow_one] using pow_isBigO_pow_at_zero hr (by decide : 1 ≤ 2)
  have hF : f =O[l] r := by
    refine ((hdiff.trans h₂₁).add hL).congr_left ?_
    intro x
    ring
  have hsum : (fun x => f x + L x) =O[l] r := hF.add hL
  have hsq : (fun x => f x ^ 2 - L x ^ 2) =O[l] fun x => r x ^ 3 := by
    refine (hdiff.mul hsum).congr ?_ ?_
    · intro x
      ring
    · intro x
      ring
  have hExp : (fun x => Real.exp (f x) - 1 - f x - f x ^ 2 / 2) =O[l] fun x => f x ^ 3 := by
    have hsmall : ∀ᶠ x in l, |f x| < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
        (tendsto_zero_of_isBigO_zero hF hr).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hsmall] with x hx
    have H := Real.exp_bound hx.le (show 0 < 3 by decide)
    norm_num [Finset.sum_range_succ, Real.norm_eq_abs, abs_pow] at H ⊢
    calc
      _ = |Real.exp (f x) - (1 + f x + f x ^ 2 / 2)| := by congr 1; ring
      _ ≤ _ := H.trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  refine (((hExp.trans (hF.pow 3)).add hf).add (hsq.const_mul_left (1 / 2))).congr_left ?_
  intro x
  ring

private theorem logdet_quadratic_of_entries {α : Type*} {l : Filter α} {r : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) {S U : α → Matrix (Fin k) (Fin k) ℝ}
    (hS : ∀ a b, (fun x => S x a b) =O[l] r)
    (hU : ∀ a b, (fun x => U x a b) =O[l] fun x => r x ^ 2) :
    (∀ᶠ x in l, 0 < det (1 + (S x + U x))) ∧
    (fun x => Real.log (det (1 + (S x + U x))) - trace (S x) -
      (trace (U x) - trace (S x * S x) / 2)) =O[l] fun x => r x ^ 3 := by
  have h₂₁ : (fun x => r x ^ 2) =O[l] r := by
    simpa only [pow_one] using pow_isBigO_pow_at_zero hr (by decide : 1 ≤ 2)
  have hN : (fun x => frobNorm (S x + U x)) =O[l] r :=
    frobNorm_isBigO_of_entries fun a b => (hS a b).add ((hU a b).trans h₂₁)
  obtain ⟨ε, K, hε, _, H⟩ := log_det_one_add_cubic k
  have hnear : ∀ᶠ x in l, frobNorm (S x + U x) < ε :=
    (tendsto_zero_of_isBigO_zero hN hr).eventually (gt_mem_nhds hε)
  refine ⟨hnear.mono fun x hx => (H _ hx).1, ?_⟩
  have hlog : (fun x => Real.log (det (1 + (S x + U x))) - trace (S x + U x) +
      trace ((S x + U x) * (S x + U x)) / 2) =O[l] fun x => frobNorm (S x + U x) ^ 3 :=
    isBigO_iff.mpr ⟨K, hnear.mono fun x hx => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (frobNorm_nonneg _) _)]
      exact (H _ hx).2⟩
  have htr {A B : α → Matrix (Fin k) (Fin k) ℝ} {a b : α → ℝ}
      (hA : ∀ i j, (fun x => A x i j) =O[l] a)
      (hB : ∀ i j, (fun x => B x i j) =O[l] b) :
      (fun x => trace (A x * B x)) =O[l] fun x => a x * b x := by
    simpa only [trace, diag_apply, mul_apply] using
      (IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) =>
        IsBigO.fun_sum fun j (_ : j ∈ Finset.univ) => (hA i j).mul (hB j i))
  have hsᵤ : (fun x => trace (S x * U x)) =O[l] fun x => r x ^ 3 :=
    (htr hS hU).congr_right fun x => by ring
  have huₛ : (fun x => trace (U x * S x)) =O[l] fun x => r x ^ 3 :=
    (htr hU hS).congr_right fun x => by ring
  have huᵤ : (fun x => trace (U x * U x)) =O[l] fun x => r x ^ 3 :=
    ((htr hU hU).congr_right fun x => by rw [← pow_add]).trans
      (pow_isBigO_pow_at_zero hr (by decide : 3 ≤ 4))
  refine ((hlog.trans (hN.pow 3)).sub (((hsᵤ.add huₛ).add huᵤ).const_mul_left (1 / 2))).congr_left ?_
  intro x
  simp only [add_mul, mul_add, trace_add]
  ring

/-- On a neighborhood of the identity, the real power of an image volume has the
displayed quadratic Taylor polynomial and a uniform cubic remainder. -/
theorem wedgeNorm_rpow_one_add_cubic (e : Fin k → Fin d → ℝ)
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (p : ℝ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, frobNorm A < ε →
      let m := fun a b => e a ⬝ᵥ (A *ᵥ e b)
      |wedgeNorm (fun a => (1 + A) *ᵥ e a) ^ p - 1 - p * (∑ a, m a a) -
        ((p / 2) * (∑ a, (A *ᵥ e a) ⬝ᵥ (A *ᵥ e a)) -
          (p / 4) * (∑ a, ∑ b, (m a b + m b a) ^ 2) + (p ^ 2 / 2) * (∑ a, m a a) ^ 2)| ≤
        K * frobNorm A ^ 3 := by
  let V := Fin d → Fin d → ℝ
  let l := 𝓝 (0 : V)
  let r := fun A : V => frobNorm (Matrix.of A)
  let W := fun (A : V) (v : Fin d → ℝ) => Matrix.of A *ᵥ v
  let m := fun (A : V) a b => e a ⬝ᵥ W A (e b)
  let S := fun A => Matrix.of fun a b => m A a b + m A b a
  let U := fun A => Matrix.of fun a b => W A (e a) ⬝ᵥ W A (e b)
  have hr : Tendsto r l (𝓝 0) := by
    refine tendsto_zero_of_isBigO_zero (r := fun x : V => ‖x‖) ?_ (by
      simpa only [norm_zero] using (continuous_norm.tendsto (0 : V)))
    refine isBigO_of_le' (c := (d : ℝ)) l fun A => ?_
    change ‖frobNorm (Matrix.of A)‖ ≤ (d : ℝ) * ‖‖A‖‖
    rw [Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact frobNorm_le_pi_norm_mul (Matrix.of A)
  have hW (v : Fin d → ℝ) (i : Fin d) : (fun A => W A v i) =O[l] r := by
    have hentry (j : Fin d) : (fun A : V => A i j) =O[l] r :=
      IsBigO.of_norm_le fun A => by
        rw [Real.norm_eq_abs]
        exact abs_apply_le_frobNorm (Matrix.of A) i j
    simpa only [W, mulVec, dotProduct, of_apply] using
      (IsBigO.fun_sum fun j (_ : j ∈ Finset.univ) => (hentry j).const_mul_left (v j) |>.congr_left fun A => mul_comm _ _)
  have hm (a b : Fin k) : (fun A => m A a b) =O[l] r := by
    simpa only [m, dotProduct] using
      (IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => (hW (e b) i).const_mul_left (e a i))
  have hS (a b : Fin k) : (fun A => S A a b) =O[l] r := (hm a b).add (hm b a)
  have hU (a b : Fin k) : (fun A => U A a b) =O[l] fun A => r A ^ 2 := by
    simpa only [U, dotProduct, pow_two, of_apply] using
      (IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => (hW (e a) i).mul (hW (e b) i))
  obtain ⟨hpos, hlog⟩ := logdet_quadratic_of_entries hr hS hU
  let L := fun A => p / 2 * trace (S A)
  let Q := fun A => p / 2 * (trace (U A) - trace (S A * S A) / 2)
  let f := fun A => p / 2 * Real.log (det (1 + (S A + U A)))
  have hL : L =O[l] r := by
    simpa only [L, trace, diag_apply] using
      (IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => hS i i).const_mul_left (p / 2)
  have hQ : Q =O[l] fun A => r A ^ 2 := by
    have htrace : (fun A => trace (S A * S A)) =O[l] fun A => r A ^ 2 := by
      simpa only [trace, diag_apply, mul_apply, pow_two] using
        (IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) =>
          IsBigO.fun_sum fun j (_ : j ∈ Finset.univ) => (hS i j).mul (hS j i))
    have hUtrace : (fun A => trace (U A)) =O[l] fun A => r A ^ 2 := by
      simpa only [trace, diag_apply] using
        (IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => hU i i)
    exact (hUtrace.sub (htrace.const_mul_left (1 / 2)) |>.const_mul_left (p / 2)).congr_left
      fun A => by dsimp only [Q]; ring
  have hf : (fun A => f A - L A - Q A) =O[l] fun A => r A ^ 3 :=
    (hlog.const_mul_left (p / 2)).congr_left fun A => by dsimp only [f, L, Q]; ring
  have hGram (A : V) :
      Matrix.of (fun a b => ((1 + Matrix.of A) *ᵥ e a) ⬝ᵥ ((1 + Matrix.of A) *ᵥ e b)) =
        1 + (S A + U A) := by
    ext a b
    simp only [of_apply, add_mulVec, one_mulVec, add_dotProduct, dotProduct_add, Matrix.add_apply,
      one_apply, W, S, U, m, he]
    rw [dotProduct_comm (Matrix.of A *ᵥ e a) (e b)]
    ring
  have hw (A : V) (hA : 0 < det (1 + (S A + U A))) :
      wedgeNorm (fun a => (1 + Matrix.of A) *ᵥ e a) ^ p = Real.exp (f A) := by
    rw [wedgeNorm, hGram, Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le,
      Real.rpow_def_of_pos hA]
    congr 1
    dsimp only [f]
    ring
  have hLin (A : V) : L A = p * ∑ a, m A a a := by
    simp only [L, S, trace, diag_apply, of_apply, Finset.sum_add_distrib]
    ring
  have hQuad (A : V) : Q A + L A ^ 2 / 2 =
      (p / 2) * (∑ a, W A (e a) ⬝ᵥ W A (e a)) -
        (p / 4) * (∑ a, ∑ b, (m A a b + m A b a) ^ 2) + (p ^ 2 / 2) * (∑ a, m A a a) ^ 2 := by
    have htrace : trace (S A * S A) = ∑ a, ∑ b, (m A a b + m A b a) ^ 2 := by
      simp only [S, trace, diag_apply, mul_apply, of_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    dsimp only [Q]
    rw [htrace, hLin]
    simp only [U, trace, diag_apply, of_apply]
    ring
  obtain ⟨C, hC⟩ := (exp_quadratic_of_log_expansion hr hL hQ hf).isBigOWith
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp (hpos.and hC.bound)
  refine ⟨ε, max C 0, hε, le_max_right _ _, fun A hA => ?_⟩
  have hnorm : ‖Matrix.of.symm A‖ ≤ frobNorm A := by
    exact (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).mpr fun j => abs_apply_le_frobNorm A i j
  obtain ⟨hdet, hb⟩ := H (y := Matrix.of.symm A) (by
    rw [dist_zero_right]
    exact hnorm.trans_lt hA)
  rw [← hw _ hdet, hQuad, hLin] at hb
  dsimp only [r, W, m] at hb
  rw [Equiv.apply_symm_apply, Real.norm_eq_abs, Real.norm_of_nonneg
    (pow_nonneg (frobNorm_nonneg A) _)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (frobNorm_nonneg _) _))

end MatrixChaos.Lengths
