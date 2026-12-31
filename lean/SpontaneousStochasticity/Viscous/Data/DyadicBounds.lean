module

public import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! # Deterministic estimates on dyadic balls

The minimum of the value and derivative estimates controls each shell increment.
For the growth estimate we interpolate the positive shells with power (1/4).
For the modulus we interpolate all shells with power (gamma/2).
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma)

private theorem sqrt_shellWeight_le (k m : ℕ) :
    Real.sqrt (1 + (k : ℝ) + m) ≤ Real.sqrt (1 + (k : ℝ)) * (1 + m) := by
  calc
    Real.sqrt (1 + (k : ℝ) + m) ≤ Real.sqrt ((1 + (k : ℝ)) * (1 + m)) := by
      apply Real.sqrt_le_sqrt
      have h := mul_nonneg ((Nat.cast_nonneg k : 0 ≤ (k : ℝ))) ((Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
      linarith only [h, show (1 + (k : ℝ)) * (1 + m) =
        1 + k + m + (k : ℝ) * m by ring]
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity)]
      gcongr
      exact Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_right (Nat.cast_nonneg m)))

private theorem norm_tsum_le_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E}
    {w : ℕ → ℝ} (hw : Summable w) {A : ℝ}
    (h : ∀ m, ‖f m‖ ≤ A * w m) :
    Summable f ∧ ‖∑' m, f m‖ ≤ A * ∑' m, w m := by
  have ha := hw.mul_left A
  have hf := Summable.of_nonneg_of_le (fun m => norm_nonneg (f m)) h ha
  exact ⟨hf.of_norm, (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum h ha).trans_eq
    (tsum_mul_left (a := A)))⟩

private theorem interp_shell {q A b r gamma θ : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hv : q ≤ 2 * A * b ^ gamma) (hd : q ≤ A * b ^ (gamma - 1) * r) :
    q ≤ 2 * A * b ^ (gamma - θ) * r ^ θ := by
  have hbase : 2 * A * b ^ (gamma - θ) * r ^ θ =
      (2 * A * b ^ gamma) * (r / b) ^ θ := by
    rw [Real.div_rpow hr hb.le, Real.rpow_sub hb]
    ring
  rw [hbase]
  by_cases h : r / b ≤ 1
  · have hpow : r / b ≤ (r / b) ^ θ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hr hb.le) h hθ hθ₁
    calc
      q ≤ A * b ^ (gamma - 1) * r := hd
      _ = (A * b ^ gamma) * (r / b) := by
        rw [Real.rpow_sub hb, Real.rpow_one]
        ring
      _ ≤ _ := by
        gcongr
        linarith only [hA]
  · have hpow : 1 ≤ (r / b) ^ θ := Real.one_le_rpow (le_of_not_ge h) hθ
    exact hv.trans (le_mul_of_one_le_right (by positivity) hpow)

private theorem cast_rpow_shell (e : ℝ) (n : ℤ) :
    ((3 : ℝ) ^ (n : ℝ)) ^ e = (3 : ℝ) ^ (e * (n : ℝ)) := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]

private theorem shell_increment_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (n : ℤ) (x : Vec d), vecNorm x < (2 : ℝ) ^ k →
      ‖j.1 n x‖ ≤ C * Real.sqrt (1 + (k : ℝ) + n.natAbs) *
        (3 : ℝ) ^ (gamma * (n : ℝ)) ∧
      ‖(j.1 n).deriv x‖ ≤ C * Real.sqrt (1 + (k : ℝ) + n.natAbs) *
        (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)))
    (k : ℕ) (n : ℤ) {x y : Vec d} (hx : vecNorm x < (2 : ℝ) ^ k)
    (hy : vecNorm y < (2 : ℝ) ^ k) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖j.1 n x - j.1 n y‖ ≤
      (2 * C * Real.sqrt (1 + (k : ℝ)) * vecNorm (x - y) ^ θ) *
        ((1 + (n.natAbs : ℝ)) * (3 : ℝ) ^ ((gamma - θ) * (n : ℝ))) := by
  let A := C * Real.sqrt (1 + (k : ℝ) + n.natAbs)
  let b := (3 : ℝ) ^ (n : ℝ)
  have hv : ‖j.1 n x - j.1 n y‖ ≤ 2 * A * b ^ gamma := by
    rw [show b ^ gamma = 3 ^ (gamma * (n : ℝ)) from cast_rpow_shell _ _]
    exact (norm_sub_le _ _).trans ((add_le_add (h k n x hx).1 (h k n y hy).1).trans_eq (by
      dsimp only [A]
      ring))
  have hd : ‖j.1 n x - j.1 n y‖ ≤ A * b ^ (gamma - 1) * vecNorm (x - y) := by
    rw [show b ^ (gamma - 1) = 3 ^ ((gamma - 1) * (n : ℝ)) from cast_rpow_shell _ _]
    refine ((Model.omegaBall_convex ((2 : ℝ) ^ k)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => ((j.1 n).hasFDerivAt z).hasFDerivWithinAt)
      (fun z hz => (h k n z hz).2) hy hx).trans ?_
    exact mul_le_mul_of_nonneg_left (ShellField.norm_vec_le_vecNorm _) (by positivity)
  have hi := interp_shell (by dsimp [A]; positivity) (by dsimp [b]; positivity)
    (vecNorm_nonneg _) hθ hθ₁ hv hd
  rw [show b ^ (gamma - θ) = 3 ^ ((gamma - θ) * (n : ℝ)) from cast_rpow_shell _ _] at hi
  refine hi.trans ?_
  calc
    2 * A * (3 : ℝ) ^ ((gamma - θ) * (n : ℝ)) * vecNorm (x - y) ^ θ ≤
      2 * (C * (Real.sqrt (1 + (k : ℝ)) * (1 + (n.natAbs : ℝ)))) *
        (3 : ℝ) ^ ((gamma - θ) * (n : ℝ)) * vecNorm (x - y) ^ θ := by
      have hxyn := Real.rpow_nonneg (vecNorm_nonneg (x - y)) θ
      dsimp only [A]
      gcongr
      exact sqrt_shellWeight_le _ _
    _ = _ := by ring

private noncomputable def lowerWeight (e : ℝ) (m : ℕ) : ℝ :=
  (1 + (m : ℝ)) * (3 : ℝ) ^ (-e * (m : ℝ))

private noncomputable def upperWeight (e : ℝ) (m : ℕ) : ℝ :=
  (1 + ((m + 1 : ℕ) : ℝ)) * (3 : ℝ) ^ (e * ((m + 1 : ℕ) : ℝ))

private theorem lowerWeight_summable {e : ℝ} (he : 0 < e) :
    Summable (lowerWeight e) := anchoredStream_summable_shellWeight (neg_neg_of_pos he) 1

private theorem upperWeight_summable {e : ℝ} (he : e < 0) :
    Summable (upperWeight e) :=
  (summable_nat_add_iff 1).2 (anchoredStream_summable_shellWeight he 1)

private theorem sum_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℤ → E}
    {A e : ℝ} (h : ∀ n : ℤ, ‖f n‖ ≤ A *
      ((1 + (n.natAbs : ℝ)) * (3 : ℝ) ^ (e * (n : ℝ)))) :
    (0 < e → Summable (fun m : ℕ => f (-(m : ℤ))) ∧
      ‖∑' m : ℕ, f (-(m : ℤ))‖ ≤ A * ∑' m, lowerWeight e m) ∧
    (e < 0 → Summable (fun m : ℕ => f ((m : ℤ) + 1)) ∧
      ‖∑' m : ℕ, f ((m : ℤ) + 1)‖ ≤ A * ∑' m, upperWeight e m) := by
  constructor
  · intro he
    refine norm_tsum_le_mul (lowerWeight_summable he) fun m => ?_
    have hm := h (-(m : ℤ))
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, mul_neg, ← neg_mul] at hm
    exact hm
  · intro he
    refine norm_tsum_le_mul (upperWeight_summable he) fun m => ?_
    have hm := h ((m : ℤ) + 1)
    have habs : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [habs, Int.cast_add, Int.cast_natCast, Int.cast_one] at hm
    simpa only [upperWeight, Nat.cast_add, Nat.cast_one] using hm

private theorem shell_bound_weight {q C : ℝ} (hC : 0 ≤ C) (k : ℕ) (n : ℤ) (e : ℝ)
    (h : q ≤ C * Real.sqrt (1 + (k : ℝ) + n.natAbs) * (3 : ℝ) ^ (e * (n : ℝ))) :
    q ≤ (C * Real.sqrt (1 + (k : ℝ))) *
      ((1 + (n.natAbs : ℝ)) * (3 : ℝ) ^ (e * (n : ℝ))) := by
  refine h.trans ?_
  calc
    _ ≤ C * (Real.sqrt (1 + (k : ℝ)) * (1 + (n.natAbs : ℝ))) *
        (3 : ℝ) ^ (e * (n : ℝ)) := by
      gcongr
      exact sqrt_shellWeight_le _ _
    _ = _ := by ring

private theorem dyadic_zero (k : ℕ) : vecNorm (0 : Vec d) < (2 : ℝ) ^ k := by
  simp only [vecNorm, WithLp.toLp_zero, norm_zero]
  positivity

private theorem lowerWeight_nonneg (e : ℝ) : 0 ≤ ∑' m, lowerWeight e m :=
  tsum_nonneg fun m => by unfold lowerWeight; positivity

private theorem upperWeight_nonneg (e : ℝ) : 0 ≤ ∑' m, upperWeight e m :=
  tsum_nonneg fun m => by unfold upperWeight; positivity

include hgamma in
/-- Uniform deterministic bounds before converting the observation radius to logarithmic form. -/
theorem anchoredStream_dyadic_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (∀ x : Vec d, vecNorm x < (2 : ℝ) ^ k →
        ‖anchoredStream_rough j x‖ ≤ C * Real.sqrt (1 + (k : ℝ)) ∧
        ‖∑' m : ℕ, (j.1 ((m : ℤ) + 1)).deriv x‖ ≤ C * Real.sqrt (1 + (k : ℝ)) ∧
        ‖anchoredStream_smooth j x‖ ≤
          C * Real.sqrt (1 + (k : ℝ)) * vecNorm x ^ (1 / 4 : ℝ)) ∧
      (∀ x y : Vec d, vecNorm x < (2 : ℝ) ^ k → vecNorm y < (2 : ℝ) ^ k →
        vecNorm (x - y) ≤ 1 →
        ‖anchoredStream hgamma j x - anchoredStream hgamma j y‖ ≤
          C * Real.sqrt (1 + (k : ℝ)) * vecNorm (x - y) ^ (gamma / 2)) := by
  obtain ⟨A, hA, h⟩ := Model.omegaReg_value_deriv_bound j.2
  let S := ∑' m, lowerWeight gamma m
  let D := ∑' m, upperWeight (gamma - 1) m
  let G := ∑' m, upperWeight (gamma - 1 / 4) m
  let I := ∑' m, lowerWeight (gamma - gamma / 2) m
  have hS : 0 ≤ S := lowerWeight_nonneg _
  have hD : 0 ≤ D := upperWeight_nonneg _
  have hG : 0 ≤ G := upperWeight_nonneg _
  have hI : 0 ≤ I := lowerWeight_nonneg _
  let C := 1 + A * S + A * D + 2 * A * G + 2 * A * I
  have hC : 0 < C := by dsimp [C]; positivity
  have hAS : 0 ≤ A * S := by positivity
  have hAD : 0 ≤ A * D := by positivity
  have hAG : 0 ≤ 2 * A * G := by positivity
  have hAI : 0 ≤ 2 * A * I := by positivity
  have hCS : A * S ≤ C := by dsimp [C]; linarith only [hAD, hAG, hAI]
  have hCD : A * D ≤ C := by dsimp [C]; linarith only [hAS, hAG, hAI]
  have hCI : 2 * A * G + 2 * A * I ≤ C := by
    dsimp [C]
    linarith only [hAS, hAD]
  have hCG : 2 * A * G ≤ C := (le_add_of_nonneg_right hAI).trans hCI
  have hg1 : gamma - 1 < 0 := by linarith only [hgamma.2]
  have hg4 : gamma - 1 / 4 < 0 := by linarith only [hgamma.2]
  have hgi : 0 < gamma - gamma / 2 := by linarith only [hgamma.1]
  refine ⟨C, hC, fun k => ?_⟩
  let W := Real.sqrt (1 + (k : ℝ))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hrough (x : Vec d) (hx : vecNorm x < (2 : ℝ) ^ k) :=
    (sum_bound (f := fun n => j.1 n x)
      (fun n => shell_bound_weight hA k n gamma (h k n x hx).1)).1 hgamma.1
  have hsmooth (x y : Vec d) (hx : vecNorm x < (2 : ℝ) ^ k)
      (hy : vecNorm y < (2 : ℝ) ^ k) :=
    (sum_bound (f := fun n => j.1 n x - j.1 n y)
      (fun n => shell_increment_bound j hA h k n hx hy
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))).2 hg4
  constructor
  · intro x hx
    have hr := (hrough x hx).2
    have : @CompleteSpace (Vec d →L[ℝ] Mat d) PseudoMetricSpace.toUniformSpace :=
      inferInstanceAs (CompleteSpace (Vec d →L[ℝ] Mat d))
    have hd := ((sum_bound (f := fun n => (j.1 n).deriv x)
      (fun n => shell_bound_weight hA k n (gamma - 1) (h k n x hx).2)).2 hg1).2
    have hg := (hsmooth x 0 hx (dyadic_zero k)).2
    rw [sub_zero] at hg
    change ‖anchoredStream_rough j x‖ ≤ A * W * S at hr
    change ‖∑' m : ℕ, (j.1 ((m : ℤ) + 1)).deriv x‖ ≤ A * W * D at hd
    change ‖anchoredStream_smooth j x‖ ≤ 2 * A * W * vecNorm x ^ (1 / 4 : ℝ) * G at hg
    refine ⟨hr.trans ?_, hd.trans ?_, hg.trans ?_⟩
    · rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hCS hW
    · rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hCD hW
    · rw [show 2 * A * W * vecNorm x ^ (1 / 4 : ℝ) * G =
          (2 * A * G) * W * vecNorm x ^ (1 / 4 : ℝ) by ring]
      have hp := Real.rpow_nonneg (vecNorm_nonneg x) (1 / 4 : ℝ)
      gcongr
  · intro x y hx hy hxy
    let r := vecNorm (x - y)
    have hr : 0 ≤ r := vecNorm_nonneg _
    have hi := ((sum_bound (f := fun n => j.1 n x - j.1 n y)
      (fun n => shell_increment_bound j hA h k n hx hy
        (by linarith only [hgamma.1] : 0 ≤ gamma / 2)
        (by linarith only [hgamma.2]))).1 hgi).2
    have hg := (hsmooth x y hx hy).2
    have hrough_eq : anchoredStream_rough j x - anchoredStream_rough j y =
        ∑' m : ℕ, (j.1 (-(m : ℤ)) x - j.1 (-(m : ℤ)) y) :=
      ((hrough x hx).1.tsum_sub (hrough y hy).1).symm
    have hsmooth_eq : anchoredStream_smooth j x - anchoredStream_smooth j y =
        ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) y) := by
      refine ((hsmooth x 0 hx (dyadic_zero k)).1.tsum_sub
        (hsmooth y 0 hy (dyadic_zero k)).1).symm.trans ?_
      apply tsum_congr
      intro m
      exact sub_sub_sub_cancel_right (j.1 ((m : ℤ) + 1) x)
        (j.1 ((m : ℤ) + 1) y) (j.1 ((m : ℤ) + 1) 0)
    have hp : r ^ (1 / 4 : ℝ) ≤ r ^ (gamma / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' hr hxy (by linarith only [hgamma.1])
        (by linarith only [hgamma.2])
    rw [anchoredStream_eq_rough_add_smooth, anchoredStream_eq_rough_add_smooth, add_sub_add_comm,
      hrough_eq, hsmooth_eq]
    refine (norm_add_le _ _).trans ((add_le_add hi hg).trans ?_)
    change 2 * A * W * r ^ (gamma / 2) * I + 2 * A * W * r ^ (1 / 4 : ℝ) * G ≤ _
    calc
      _ ≤ 2 * A * W * r ^ (gamma / 2) * I + 2 * A * W * r ^ (gamma / 2) * G := by gcongr
      _ = (2 * A * G + 2 * A * I) * W * r ^ (gamma / 2) := by ring
      _ ≤ _ := by
        have hpow := Real.rpow_nonneg hr (gamma / 2)
        gcongr

end SpontaneousStochasticity.Viscous
