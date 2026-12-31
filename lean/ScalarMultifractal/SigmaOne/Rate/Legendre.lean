module

public import ScalarMultifractal.Frozen.Defs.sigmaOneLegendre
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # The Legendre transform `K_d` at negative orders (Lemma 9.3(b))

Source: `sections/09-thin.tex:38,42`. For `q < 0` the maximum in the constraint is bounded below by
any weighted mean of the coordinates, so completing the square bounds `K_d(q)`. The weight `e_1`
gives `2q(q − 1)/(d + 2)`, attained if `q ≥ −1/2`; for `q < −1/2` the weight
`(1 − t)e_1 + te_2`, `t = (1 + 2q)/(4q)`, improves this bound by `k(1 + 2q)²/4`. -/

public section

namespace ScalarMultifractal.SigmaOne.Rate

variable {d : ℕ}

/-- The dual bound: weights `w ≥ 0` of sum one bound `qx − J(x)` for `q ≤ 0`. -/
private theorem mul_sub_sigmaOneRate_le [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : q ≤ 0)
    {w : Fin d → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {x : ℝ} (hx : -1 ≤ x) :
    q * x - sigmaOneRate hd x hx ≤ -q + (2 * q * ∑ i, w i * qrDrift d hd i +
      2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) * q ^ 2 * (∑ i, w i ^ 2 - 1 / d)) := by
  obtain ⟨z, h0, h1, hz⟩ := exists_sigmaOneRate_eq hd hx
  have key := linear_sub_cost_le hd h0 hw q
  rw [← hz] at key
  have hm : ∑ i, w i * z i ≤ (1 + x) / 2 := by
    calc ∑ i, w i * z i ≤ ∑ i, w i * Finset.univ.sup' Finset.univ_nonempty z :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' z hi) (hw0 i)
      _ = (1 + x) / 2 := by rw [← Finset.sum_mul, hw]; linarith
  have h2 := mul_le_mul_of_nonpos_left hm hq
  linarith

private theorem pair_sum [NeZero d] (hd : 2 ≤ d) (t : ℝ) (f : Fin d → ℝ) :
    ∑ i, (Pi.single 0 (1 - t) + Pi.single ⟨1, hd⟩ t : Fin d → ℝ) i * f i =
      (1 - t) * f 0 + t * f ⟨1, hd⟩ := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The dual bound for the weight `(1 − t)e_1 + te_2`. -/
private theorem mul_sub_sigmaOneRate_le_pair [NeZero d] (hd : 2 ≤ d) {q t : ℝ} (hq : q ≤ 0)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : ℝ} (hx : -1 ≤ x) :
    q * x - sigmaOneRate hd x hx ≤ 2 * q * (q - 1) / ((d : ℝ) + 2) +
      (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * (4 * q ^ 2 * (t ^ 2 - t) - 2 * q * t) := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hne : (0 : Fin d) ≠ ⟨1, hd⟩ := fun h ↦ by simpa using congrArg Fin.val h
  have hw1 : (0 : Fin d → ℝ) ≤ Pi.single 0 (1 - t) := Pi.single_nonneg.2 (sub_nonneg.2 ht1)
  have hw2 : (0 : Fin d → ℝ) ≤ Pi.single ⟨1, hd⟩ t := Pi.single_nonneg.2 ht0
  have hw0 : ∀ i, 0 ≤ (Pi.single 0 (1 - t) + Pi.single ⟨1, hd⟩ t : Fin d → ℝ) i := fun i ↦
    add_nonneg (hw1 i) (hw2 i)
  have key := mul_sub_sigmaOneRate_le hd hq hw0
    (by simpa only [mul_one, sub_add_cancel] using pair_sum hd t fun _ ↦ 1) hx
  have hsq : ∑ i, (Pi.single 0 (1 - t) + Pi.single ⟨1, hd⟩ t : Fin d → ℝ) i ^ 2 =
      (1 - t) * (1 - t) + t * t := by
    simp only [pow_two]
    rw [pair_sum]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne hne.symm, add_zero, zero_add]
  rw [hsq, pair_sum] at key
  refine key.trans (le_of_eq ?_)
  have hl := two_mul_qrDrift_zero hd
  have hl0 : qrDrift d hd 0 = (1 + -(2 / ((d : ℝ) + 2))) / 2 := by linarith
  rw [qrDrift_eq hd ⟨1, hd⟩, hl0]
  simp only [Nat.cast_one, one_mul]
  field_simp
  ring

private instance : Nonempty {x : ℝ // -1 ≤ x} := ⟨⟨-1, le_rfl⟩⟩

private theorem mul_sub_sigmaOneRate_le_one [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : q ≤ 0)
    {x : ℝ} (hx : -1 ≤ x) :
    q * x - sigmaOneRate hd x hx ≤ 2 * q * (q - 1) / ((d : ℝ) + 2) := by
  simpa using mul_sub_sigmaOneRate_le_pair hd hq le_rfl zero_le_one hx

/-- `K_d(q) ≤ 2q(q − 1)/(d + 2)` for `q ≤ 0`. -/
theorem sigmaOneLegendre_le [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : q ≤ 0) :
    sigmaOneLegendre hd q ≤ 2 * q * (q - 1) / ((d : ℝ) + 2) :=
  ciSup_le fun x ↦ mul_sub_sigmaOneRate_le_one hd hq x.2

/-- The supremum defining `K_d(q)` is finite for `q ≤ 0`. -/
theorem mul_sub_le_sigmaOneLegendre [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : q ≤ 0) {x : ℝ}
    (hx : -1 ≤ x) : q * x - sigmaOneRate hd x hx ≤ sigmaOneLegendre hd q :=
  le_ciSup (f := fun x : {x : ℝ // -1 ≤ x} ↦ q * x.1 - sigmaOneRate hd x.1 x.2)
    ⟨2 * q * (q - 1) / ((d : ℝ) + 2), by
      rintro _ ⟨y, rfl⟩
      exact mul_sub_sigmaOneRate_le_one hd hq y.2⟩ ⟨x, hx⟩

/-- `K_d(q) = 2q(q − 1)/(d + 2)` for `−1/2 ≤ q ≤ 0`. -/
theorem sigmaOneLegendre_eq [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : q ≤ 0) (hq' : -(1 / 2) ≤ q) :
    sigmaOneLegendre hd q = 2 * q * (q - 1) / ((d : ℝ) + 2) := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  refine le_antisymm (sigmaOneLegendre_le hd hq) ?_
  obtain ⟨z, h0, h1, hz⟩ := shifted_drift hd (2 * q / ((d : ℝ) + 2)) (by
    have h5 : ((d : ℝ) - 1) / d * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) = 1 / (d + 2) := by
      field_simp
    rw [h5, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hm := sup_nonneg_of_sum_eq_zero h0
  have hx : -1 ≤ 2 * Finset.univ.sup' Finset.univ_nonempty z - 1 := by linarith
  have hJ := sigmaOneRate_le hd hx h0 rfl
  rw [hz] at hJ
  refine le_trans ?_ ((sub_le_sub_left hJ _).trans (mul_sub_le_sigmaOneLegendre hd hq hx))
  have hl := two_mul_qrDrift_zero hd
  have hl0 : qrDrift d hd 0 = (1 + -(2 / ((d : ℝ) + 2))) / 2 := by linarith
  rw [h1, hl0]
  refine le_of_eq ?_
  field_simp
  ring

/-- For `q ≤ −1/2`, `K_d(q)` is below `2q(q − 1)/(d + 2)` by at least `k(1 + 2q)²/4`. -/
theorem sigmaOneLegendre_le_sub [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : q ≤ -(1 / 2)) :
    sigmaOneLegendre hd q ≤ 2 * q * (q - 1) / ((d : ℝ) + 2) -
      (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * ((1 + 2 * q) ^ 2 / 4) := by
  have hq0 : q < 0 := by linarith
  refine ciSup_le fun x ↦ (mul_sub_sigmaOneRate_le_pair hd hq0.le (t := (1 + 2 * q) / (4 * q))
    (div_nonneg_of_nonpos (by linarith) (by linarith))
    ((div_le_one_of_neg (by linarith)).2 (by linarith)) x.2).trans (le_of_eq ?_)
  have e : 4 * q ^ 2 * (((1 + 2 * q) / (4 * q)) ^ 2 - (1 + 2 * q) / (4 * q)) -
      2 * q * ((1 + 2 * q) / (4 * q)) = -((1 + 2 * q) ^ 2 / 4) := by
    have := hq0.ne
    field_simp
    ring
  rw [e]
  ring

/-- For `q < 0`, equality in `K_d(q) ≤ 2q(q − 1)/(d + 2)` holds if and only if `q ≥ −1/2`. -/
theorem sigmaOneLegendre_eq_iff [NeZero d] (hd : 2 ≤ d) {q : ℝ} (hq : q < 0) :
    sigmaOneLegendre hd q = 2 * q * (q - 1) / ((d : ℝ) + 2) ↔ -(1 / 2) ≤ q := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, sigmaOneLegendre_eq hd hq.le⟩
  have h1 := sigmaOneLegendre_le_sub hd hlt.le
  have h2 : 0 < (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * ((1 + 2 * q) ^ 2 / 4) :=
    mul_pos (rateVar_pos hd) (div_pos (sq_pos_of_neg (by linarith)) four_pos)
  linarith

end ScalarMultifractal.SigmaOne.Rate
