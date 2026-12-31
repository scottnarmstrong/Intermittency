module

public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Mathlib.Analysis.MeanInequalities

/-!
# The geometrically weighted `ℓ^q` norm

The multiscale quantities `Λ_{s,q}`, `λ_{s,q}^{-1}` and `ℰ_{s,p,q}` of ABK26, Section 2.5, are
all built from one norm on sequences: `(c_{sq} ∑_l 3^{-sql} H_l^q)^{1/q}` for finite `q`, and
`sup_l 3^{-sl} H_l` for `q = ∞`, with `c_{sq} = 1 - 3^{-sq}`. This module proves the properties of
this norm, on bounded nonnegative sequences and for all `q ∈ [1, ∞]`, from which the elementary
displays (2.54)-(2.58) and (2.63) follow.
-/

public section

open Homogenization.Book.Ch02

namespace AnomalousScaling

/-- The norm `(c_{sq} ∑_l 3^{-sql} H_l^q)^{1/q}`, which is `sup_l 3^{-sl} H_l` for `q = ∞`. -/
@[expose] noncomputable def geometricNorm (s : ℝ) (q : MultiscaleExponent) (H : ℕ → ℝ) : ℝ :=
  match q with
  | .finite q => (∑' l : ℕ, geometricWeight s q l * H l ^ q) ^ (1 / q)
  | .infinity => sSup {m | ∃ l : ℕ, m = (3 : ℝ) ^ (-s * (l : ℝ)) * H l}

theorem geometricNorm_finite (s q : ℝ) (H : ℕ → ℝ) :
    geometricNorm s (.finite q) H =
      (∑' l : ℕ, geometricWeight s q l * H l ^ q) ^ (1 / q) := rfl

theorem geometricNorm_infinity (s : ℝ) (H : ℕ → ℝ) :
    geometricNorm s .infinity H = ⨆ l : ℕ, (3 : ℝ) ^ (-s * (l : ℝ)) * H l := by
  rw [geometricNorm, iSup]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]

variable {s t C D : ℝ} {q : MultiscaleExponent} {H K : ℕ → ℝ}

private theorem weight_nonneg {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (l : ℕ) :
    0 ≤ geometricWeight s q l := by
  rw [geometricWeight_eq_old]
  exact Homogenization.geometricWeight_nonneg l (mul_pos hs hq).le

private theorem summable_weight {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Summable (geometricWeight s q) :=
  (Homogenization.summable_geometricWeight (mul_pos hs hq)).congr
    fun l ↦ (geometricWeight_eq_old s q l).symm

private theorem tsum_weight {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    ∑' l, geometricWeight s q l = 1 :=
  (tsum_congr fun l ↦ geometricWeight_eq_old s q l).trans
    (Homogenization.tsum_geometricWeight_eq_one (mul_pos hs hq))

/-- The series of the norm converges for a bounded sequence. -/
theorem summable_geometricWeight_mul_rpow {q : ℝ} (hs : 0 < s) (hq : 0 < q)
    (h0 : ∀ l, 0 ≤ H l) (hC : ∀ l, H l ≤ C) :
    Summable fun l ↦ geometricWeight s q l * H l ^ q := by
  refine Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (weight_nonneg hs hq l) (Real.rpow_nonneg (h0 l) q))
    (fun l ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 l) (hC l) hq.le)
      (weight_nonneg hs hq l)) ((summable_weight hs hq).mul_right (C ^ q))

private theorem rpow_neg_le_one (hs : 0 < s) (l : ℕ) : (3 : ℝ) ^ (-s * (l : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs.le) l.cast_nonneg)

/-- The supremum of the norm is taken over a bounded family for a bounded sequence. -/
theorem bddAbove_range_rpow_mul (hs : 0 < s) (h0 : ∀ l, 0 ≤ H l) (hC : ∀ l, H l ≤ C) :
    BddAbove (Set.range fun l : ℕ ↦ (3 : ℝ) ^ (-s * (l : ℝ)) * H l) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact (mul_le_of_le_one_left (h0 l) (rpow_neg_le_one hs l)).trans (hC l)

theorem geometricNorm_nonneg (hs : 0 < s) (hq : q.IsAdmissible) (h0 : ∀ l, 0 ≤ H l) :
    0 ≤ geometricNorm s q H := by
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    exact Real.rpow_nonneg (tsum_nonneg fun l ↦
      mul_nonneg (weight_nonneg hs hq0 l) (Real.rpow_nonneg (h0 l) q)) _
  | infinity =>
    rw [geometricNorm_infinity]
    exact Real.iSup_nonneg fun l ↦ mul_nonneg (by positivity) (h0 l)

/-- The norm is monotone. -/
theorem geometricNorm_mono (hs : 0 < s) (hq : q.IsAdmissible) (h0 : ∀ l, 0 ≤ H l)
    (hHK : ∀ l, H l ≤ K l) (hC : ∀ l, K l ≤ C) :
    geometricNorm s q H ≤ geometricNorm s q K := by
  have hK : ∀ l, 0 ≤ K l := fun l ↦ (h0 l).trans (hHK l)
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    refine Real.rpow_le_rpow (tsum_nonneg fun l ↦
      mul_nonneg (weight_nonneg hs hq0 l) (Real.rpow_nonneg (h0 l) q)) ?_ (by positivity)
    exact (summable_geometricWeight_mul_rpow hs hq0 h0 fun l ↦ (hHK l).trans (hC l)).tsum_le_tsum
      (fun l ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 l) (hHK l) hq0.le)
        (weight_nonneg hs hq0 l)) (summable_geometricWeight_mul_rpow hs hq0 hK hC)
  | infinity =>
    rw [geometricNorm_infinity, geometricNorm_infinity]
    exact ciSup_mono (bddAbove_range_rpow_mul hs hK hC) fun l ↦
      mul_le_mul_of_nonneg_left (hHK l) (by positivity)

/-- The norm of a constant sequence is the constant. -/
theorem geometricNorm_const (hs : 0 < s) (hq : q.IsAdmissible) (hC : 0 ≤ C) :
    geometricNorm s q (fun _ ↦ C) = C := by
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    rw [geometricNorm_finite, tsum_mul_right, tsum_weight hs hq0, one_mul, one_div,
      Real.rpow_rpow_inv hC hq0.ne']
  | infinity =>
    rw [geometricNorm_infinity]
    refine le_antisymm (ciSup_le fun l ↦ mul_le_of_le_one_left hC (rpow_neg_le_one hs l)) ?_
    refine (le_of_eq ?_).trans (le_ciSup
      (bddAbove_range_rpow_mul hs (H := fun _ ↦ C) (fun _ ↦ hC) fun _ ↦ le_rfl) 0)
    simp

/-- The norm is homogeneous. -/
theorem geometricNorm_const_mul (hs : 0 < s) (hq : q.IsAdmissible) (h0 : ∀ l, 0 ≤ H l)
    (hC : 0 ≤ C) :
    geometricNorm s q (fun l ↦ C * H l) = C * geometricNorm s q H := by
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    have h : ∀ l, geometricWeight s q l * (C * H l) ^ q =
        C ^ q * (geometricWeight s q l * H l ^ q) := fun l ↦ by
      rw [Real.mul_rpow hC (h0 l)]
      ring
    rw [geometricNorm_finite, tsum_congr h, tsum_mul_left, geometricNorm_finite,
      Real.mul_rpow (Real.rpow_nonneg hC q) (tsum_nonneg fun l ↦
        mul_nonneg (weight_nonneg hs hq0 l) (Real.rpow_nonneg (h0 l) q)), one_div,
      Real.rpow_rpow_inv hC hq0.ne']
  | infinity =>
    rw [geometricNorm_infinity, geometricNorm_infinity, Real.mul_iSup_of_nonneg hC]
    exact iSup_congr fun l ↦ mul_left_comm ..

/-- The first term of an increasing sequence is at most its norm. -/
theorem le_geometricNorm_of_monotone (hs : 0 < s) (hq : q.IsAdmissible) (h0 : ∀ l, 0 ≤ H l)
    (hC : ∀ l, H l ≤ C) (hH : Monotone H) : H 0 ≤ geometricNorm s q H := by
  rw [← geometricNorm_const (s := s) (q := q) hs hq (h0 0)]
  exact geometricNorm_mono hs hq (fun _ ↦ h0 0) (fun l ↦ hH l.zero_le) hC

/-- The norm of an increasing sequence is antitone in `s`. -/
theorem geometricNorm_antitone_of_monotone (ht : 0 < t) (hts : t < s) (hq : q.IsAdmissible)
    (h0 : ∀ l, 0 ≤ H l) (hC : ∀ l, H l ≤ C) (hH : Monotone H) :
    geometricNorm s q H ≤ geometricNorm t q H := by
  have hs := ht.trans hts
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    refine Real.rpow_le_rpow (tsum_nonneg fun l ↦
      mul_nonneg (weight_nonneg hs hq0 l) (Real.rpow_nonneg (h0 l) q)) ?_ (by positivity)
    have h := Homogenization.tsum_geometricWeight_le_of_monotone (H := fun l ↦ H l ^ q)
      (fun m n hmn ↦ Real.rpow_le_rpow (h0 m) (hH hmn) hq0.le)
      (fun l ↦ Real.rpow_nonneg (h0 l) q) hq0 ht hts
      ((summable_geometricWeight_mul_rpow ht hq0 h0 hC).congr fun l ↦ by
        rw [geometricWeight_eq_old])
    simpa only [geometricWeight_eq_old] using h
  | infinity =>
    rw [geometricNorm_infinity, geometricNorm_infinity]
    refine ciSup_mono (bddAbove_range_rpow_mul ht h0 hC) fun l ↦
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (h0 l)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hts.le) l.cast_nonneg

/-- A shift by `j` scales costs the factor `3^{sj}`. -/
theorem geometricNorm_shift_le (hs : 0 < s) (hq : q.IsAdmissible) (h0 : ∀ l, 0 ≤ H l)
    (hC : ∀ l, H l ≤ C) (j : ℕ) :
    geometricNorm s q (fun l ↦ H (l + j)) ≤ (3 : ℝ) ^ (s * (j : ℝ)) * geometricNorm s q H := by
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    have hsum := summable_geometricWeight_mul_rpow hs hq0 h0 hC
    have h1 : ∀ l, geometricWeight s q l * H (l + j) ^ q =
        (3 : ℝ) ^ (s * q * (j : ℝ)) * (geometricWeight s q (l + j) * H (l + j) ^ q) := fun l ↦ by
      rw [geometricWeight_eq_old, geometricWeight_eq_old,
        Homogenization.geometricWeight_shift j l, mul_assoc]
      rfl
    have hnn : ∀ l, 0 ≤ geometricWeight s q l * H l ^ q := fun l ↦
      mul_nonneg (weight_nonneg hs hq0 l) (Real.rpow_nonneg (h0 l) q)
    have h2 : ∑' l, geometricWeight s q (l + j) * H (l + j) ^ q ≤
        ∑' l, geometricWeight s q l * H l ^ q := by
      rw [← hsum.sum_add_tsum_nat_add j]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun l _ ↦ hnn l)
    rw [geometricNorm_finite, geometricNorm_finite, tsum_congr h1, tsum_mul_left]
    refine (Real.rpow_le_rpow (mul_nonneg (by positivity) (tsum_nonneg fun l ↦ hnn _))
      (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (tsum_nonneg hnn), ← Real.rpow_mul (by norm_num)]
    congr 2
    field_simp
  | infinity =>
    rw [geometricNorm_infinity, geometricNorm_infinity]
    refine ciSup_le fun l ↦ ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_range_rpow_mul hs h0 hC) (l + j)) (by positivity))
    rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    ring

/-- Jensen's inequality for the weights: `‖H‖_{s,q} ≤ ‖H‖_{sq/p,p}` for `q ≤ p`. -/
theorem geometricNorm_finite_le_of_le {p q : ℝ} (hs : 0 < s) (hq : 0 < q) (hqp : q ≤ p)
    (h0 : ∀ l, 0 ≤ H l) (hC : ∀ l, H l ≤ C) :
    geometricNorm s (.finite q) H ≤ geometricNorm (s * q / p) (.finite p) H := by
  have hp : 0 < p := hq.trans_le hqp
  have hs' : 0 < s * q / p := by positivity
  have hw : ∀ l, geometricWeight (s * q / p) p l = geometricWeight s q l := fun l ↦ by
    simp only [geometricWeight, geometricDiscount]
    rw [show -(s * q / p) * p = -s * q by field_simp]
  rcases hqp.eq_or_lt with rfl | hlt
  · rw [mul_div_assoc, div_self hq.ne', mul_one]
  have hnn : ∀ (r : ℝ) (l : ℕ), 0 ≤ geometricWeight s q l * H l ^ r := fun r l ↦
    mul_nonneg (weight_nonneg hs hq l) (Real.rpow_nonneg (h0 l) r)
  have hsum : Summable fun l ↦ geometricWeight s q l * H l ^ p :=
    (summable_geometricWeight_mul_rpow hs' hp h0 hC).congr fun l ↦ by rw [hw]
  have hr : 1 < p / q := (one_lt_div hq).2 hlt
  have hconj := Real.HolderConjugate.conjExponent hr
  have hr0 : 0 < p / q := one_pos.trans hr
  have hr' : 0 < (p / q).conjExponent := hconj.symm.pos
  have e1 : ∀ l, (geometricWeight s q l ^ (1 / (p / q)) * H l ^ q) ^ (p / q) =
      geometricWeight s q l * H l ^ p := fun l ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (weight_nonneg hs hq l) _) (Real.rpow_nonneg (h0 l) _),
      one_div, Real.rpow_inv_rpow (weight_nonneg hs hq l) hr0.ne', ← Real.rpow_mul (h0 l),
      mul_div_cancel₀ _ hq.ne']
  have e2 : ∀ l, (geometricWeight s q l ^ (1 / (p / q).conjExponent)) ^ (p / q).conjExponent =
      geometricWeight s q l := fun l ↦ by
    rw [one_div, Real.rpow_inv_rpow (weight_nonneg hs hq l) hr'.ne']
  have key := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hconj
    (f := fun l ↦ geometricWeight s q l ^ (1 / (p / q)) * H l ^ q)
    (g := fun l ↦ geometricWeight s q l ^ (1 / (p / q).conjExponent))
    (fun l ↦ mul_nonneg (Real.rpow_nonneg (weight_nonneg hs hq l) _) (Real.rpow_nonneg (h0 l) _))
    (fun l ↦ Real.rpow_nonneg (weight_nonneg hs hq l) _)
    (hsum.congr fun l ↦ (e1 l).symm) ((summable_weight hs hq).congr fun l ↦ (e2 l).symm)
  simp only [e1, e2, tsum_weight hs hq, Real.one_rpow, mul_one] at key
  have e3 : ∀ l, geometricWeight s q l ^ (1 / (p / q)) * H l ^ q *
      geometricWeight s q l ^ (1 / (p / q).conjExponent) = geometricWeight s q l * H l ^ q :=
    fun l ↦ by
      rw [mul_right_comm, ← Real.rpow_add' (weight_nonneg hs hq l)] <;>
        simp only [one_div, hconj.inv_add_inv_eq_one, Real.rpow_one, ne_eq, one_ne_zero,
          not_false_eq_true]
  rw [tsum_congr e3] at key
  simp only [geometricNorm_finite, hw]
  refine (Real.rpow_le_rpow (tsum_nonneg (hnn q)) key (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (tsum_nonneg (hnn p))]
  congr 1
  field_simp

/-- If `H_l ≤ A 3^{δl} K_l`, then `‖H‖_{s,q} ≤ A (c_{sq}/c_{(s-δ)q})^{1/q} ‖K‖_{s-δ,q}`. -/
theorem geometricNorm_finite_le_of_le_rpow_mul {δ q A : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hδ : δ < s) (hA : 0 ≤ A) (h0 : ∀ l, 0 ≤ H l) (k0 : ∀ l, 0 ≤ K l) (hD : ∀ l, K l ≤ D)
    (hHK : ∀ l : ℕ, H l ≤ A * ((3 : ℝ) ^ (δ * (l : ℝ)) * K l)) :
    geometricNorm s (.finite q) H ≤
      A * (geometricDiscount s q / geometricDiscount (s - δ) q) ^ (1 / q) *
        geometricNorm (s - δ) (.finite q) K := by
  have hδ' : 0 < s - δ := sub_pos.2 hδ
  have hc : ∀ {u : ℝ}, 0 < u → 0 < geometricDiscount u q := fun hu ↦
    Homogenization.geometricDiscount_pos (mul_pos hu hq)
  have hr := div_pos (hc hs) (hc hδ')
  have h : ∀ l : ℕ, geometricWeight s q l * (A * ((3 : ℝ) ^ (δ * (l : ℝ)) * K l)) ^ q =
      A ^ q * (geometricDiscount s q / geometricDiscount (s - δ) q) *
        (geometricWeight (s - δ) q l * K l ^ q) := fun l ↦ by
    rw [Real.mul_rpow hA (mul_nonneg (by positivity) (k0 l)),
      Real.mul_rpow (by positivity) (k0 l), ← Real.rpow_mul (by norm_num)]
    simp only [geometricWeight, Real.rpow_eq_pow]
    rw [show -s * q * (l : ℝ) = -(s - δ) * q * l + -(δ * l * q) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num)]
    have h3 : (3 : ℝ) ^ (δ * l * q) ≠ 0 := by positivity
    have h4 := (hc hδ').ne'
    field_simp
  have hK := (summable_geometricWeight_mul_rpow hδ' hq k0 hD).mul_left
    (A ^ q * (geometricDiscount s q / geometricDiscount (s - δ) q))
  have hle : ∀ l : ℕ, geometricWeight s q l * H l ^ q ≤
      A ^ q * (geometricDiscount s q / geometricDiscount (s - δ) q) *
        (geometricWeight (s - δ) q l * K l ^ q) := fun l ↦ by
    rw [← h l]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 l) (hHK l) hq.le)
      (weight_nonneg hs hq l)
  have hnn : ∀ l, 0 ≤ geometricWeight s q l * H l ^ q := fun l ↦
    mul_nonneg (weight_nonneg hs hq l) (Real.rpow_nonneg (h0 l) q)
  have hsum := (Summable.of_nonneg_of_le hnn hle hK).tsum_le_tsum hle hK
  rw [tsum_mul_left] at hsum
  rw [geometricNorm_finite, geometricNorm_finite]
  refine (Real.rpow_le_rpow (tsum_nonneg hnn) hsum (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (tsum_nonneg fun l ↦
      mul_nonneg (weight_nonneg hδ' hq l) (Real.rpow_nonneg (k0 l) q)),
    Real.mul_rpow (by positivity) hr.le, one_div, Real.rpow_rpow_inv hA hq.ne']

/-- If `H_l ≤ A 3^{δl} K_l`, then `sup_l 3^{-sl} H_l ≤ A sup_l 3^{-(s-δ)l} K_l`. -/
theorem geometricNorm_infinity_le_of_le_rpow_mul {δ A : ℝ} (hδ : δ < s) (hA : 0 ≤ A)
    (k0 : ∀ l, 0 ≤ K l) (hD : ∀ l, K l ≤ D)
    (hHK : ∀ l : ℕ, H l ≤ A * ((3 : ℝ) ^ (δ * (l : ℝ)) * K l)) :
    geometricNorm s .infinity H ≤ A * geometricNorm (s - δ) .infinity K := by
  rw [geometricNorm_infinity, geometricNorm_infinity]
  refine ciSup_le fun l ↦ (mul_le_mul_of_nonneg_left (hHK l) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
    (le_ciSup (bddAbove_range_rpow_mul (sub_pos.2 hδ) k0 hD) l) hA)
  rw [show -(s - δ) * (l : ℝ) = -s * l + δ * l by ring, Real.rpow_add (by norm_num)]
  ring

/-- The square of the norm of `H` is the norm of `H²`, of order `2s` and exponent `q/2`. -/
theorem geometricNorm_finite_sq {q : ℝ} (hs : 0 < s) (hq : 0 < q) (h0 : ∀ l, 0 ≤ H l) :
    geometricNorm s (.finite q) H ^ 2 =
      geometricNorm (2 * s) (.finite (q / 2)) (fun l ↦ H l ^ 2) := by
  have h : ∀ l, geometricWeight (2 * s) (q / 2) l * (H l ^ 2) ^ (q / 2) =
      geometricWeight s q l * H l ^ q := fun l ↦ by
    simp only [geometricWeight, geometricDiscount]
    rw [show -(2 * s) * (q / 2) = -s * q by ring, ← Real.rpow_natCast, ← Real.rpow_mul (h0 l)]
    congr 2
    push_cast
    ring
  rw [geometricNorm_finite, geometricNorm_finite, tsum_congr h, ← Real.rpow_natCast,
    ← Real.rpow_mul (tsum_nonneg fun l ↦
      mul_nonneg (weight_nonneg hs hq l) (Real.rpow_nonneg (h0 l) q))]
  congr 1
  push_cast
  field_simp

/-- The square of `sup_l 3^{-sl} H_l` is `sup_l 3^{-2sl} H_l²`. -/
theorem geometricNorm_infinity_sq (hs : 0 < s) (h0 : ∀ l, 0 ≤ H l) (hC : ∀ l, H l ≤ C) :
    geometricNorm s .infinity H ^ 2 = geometricNorm (2 * s) .infinity (fun l ↦ H l ^ 2) := by
  have h : ∀ l : ℕ, (3 : ℝ) ^ (-(2 * s) * (l : ℝ)) * H l ^ 2 =
      ((3 : ℝ) ^ (-s * (l : ℝ)) * H l) ^ 2 := fun l ↦ by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    congr 2
    push_cast
    ring
  have hb := bddAbove_range_rpow_mul hs h0 hC
  have hn : ∀ l : ℕ, 0 ≤ (3 : ℝ) ^ (-s * (l : ℝ)) * H l := fun l ↦
    mul_nonneg (by positivity) (h0 l)
  have hsup : 0 ≤ ⨆ l : ℕ, (3 : ℝ) ^ (-s * (l : ℝ)) * H l := Real.iSup_nonneg hn
  have hle : ∀ l : ℕ, ((3 : ℝ) ^ (-s * (l : ℝ)) * H l) ^ 2 ≤
      (⨆ l : ℕ, (3 : ℝ) ^ (-s * (l : ℝ)) * H l) ^ 2 := fun l ↦
    pow_le_pow_left₀ (hn l) (le_ciSup hb l) 2
  rw [geometricNorm_infinity, geometricNorm_infinity, iSup_congr h]
  refine le_antisymm ?_ (ciSup_le hle)
  have hb' : BddAbove (Set.range fun l : ℕ ↦ ((3 : ℝ) ^ (-s * (l : ℝ)) * H l) ^ 2) :=
    ⟨_, Set.forall_mem_range.2 hle⟩
  refine (Real.le_sqrt hsup ((sq_nonneg _).trans (le_ciSup hb' 0))).1 (ciSup_le fun l ↦ ?_)
  exact Real.le_sqrt_of_sq_le (le_ciSup hb' l)

/-- Minkowski's inequality for the norm. -/
theorem geometricNorm_add_le (hs : 0 < s) (hq : q.IsAdmissible) (h0 : ∀ l, 0 ≤ H l)
    (hC : ∀ l, H l ≤ C) (k0 : ∀ l, 0 ≤ K l) (hD : ∀ l, K l ≤ D) :
    geometricNorm s q (fun l ↦ H l + K l) ≤ geometricNorm s q H + geometricNorm s q K := by
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    have e : ∀ {x : ℝ} (l : ℕ), 0 ≤ x → (geometricWeight s q l ^ (1 / q) * x) ^ q =
        geometricWeight s q l * x ^ q := fun l hx ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (weight_nonneg hs hq0 l) _) hx, one_div,
        Real.rpow_inv_rpow (weight_nonneg hs hq0 l) hq0.ne']
    have hnn : ∀ {x : ℝ} (l : ℕ), 0 ≤ x → 0 ≤ geometricWeight s q l ^ (1 / q) * x := fun l hx ↦
      mul_nonneg (Real.rpow_nonneg (weight_nonneg hs hq0 l) _) hx
    have h := (Real.Lp_add_le_tsum_of_nonneg hq
      (f := fun l ↦ geometricWeight s q l ^ (1 / q) * H l)
      (g := fun l ↦ geometricWeight s q l ^ (1 / q) * K l)
      (fun l ↦ hnn l (h0 l)) (fun l ↦ hnn l (k0 l))
      ((summable_geometricWeight_mul_rpow hs hq0 h0 hC).congr fun l ↦ (e l (h0 l)).symm)
      ((summable_geometricWeight_mul_rpow hs hq0 k0 hD).congr fun l ↦ (e l (k0 l)).symm)).2
    simp only [← mul_add] at h
    rw [tsum_congr fun l ↦ e l (add_nonneg (h0 l) (k0 l)), tsum_congr fun l ↦ e l (h0 l),
      tsum_congr fun l ↦ e l (k0 l)] at h
    exact h
  | infinity =>
    simp only [geometricNorm_infinity]
    refine ciSup_le fun l ↦ ?_
    rw [mul_add]
    exact add_le_add (le_ciSup (bddAbove_range_rpow_mul hs h0 hC) l)
      (le_ciSup (bddAbove_range_rpow_mul hs k0 hD) l)

end AnomalousScaling
