module

public import ScalarMultifractal.SignedPerm.Action
public import MatrixChaos.Frozen.Defs.frobNorm
import IntermittentField.Exponents.Conventions.Frob.Jensen
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Averages over the signed permutations (Lemma 6.4(b), and Lemma 11.1)

Source: `sections/06-pressure.tex:82,90` and `sections/11-increments.tex:15-28`. The average of
`|Bᵗ Π e'|²` over the signed permutations `Π` is `|B|_F² / d`. For `s ≤ 2` the bound
`|Bᵗ Π e'| ≤ |B|_F` gives `|B|_F^s / d` as a lower bound of the average of order `s`; for `s ≥ 2`
Jensen's inequality gives `d^{-s/2} |B|_F^s`. The case of one row replaces the average over the
sphere in the proof of Lemma 11.1. -/

public section

open Homogenization Homogenization.Book.Ch02
open IntermittentField AnomalousScaling MatrixChaos

namespace ScalarMultifractal.SignedPerm

variable {d : ℕ}

/-- The Frobenius norms of *Matrix multiplicative chaos* and of `CoarseGraining` agree. -/
theorem matrixFrobeniusNorm_eq_frobNorm (B : Mat d) : matrixFrobeniusNorm B = frobNorm B := by
  rw [← Real.sqrt_sq (frobNorm_nonneg B), frobNorm_sq_eq_sum_entries]
  rfl

/-- The squared orbit: `∑_Π |Bᵗ Π e'|² = (2^d d! / d) |B|_F²` for a unit vector `e'`. -/
theorem signedPerm_sum_sq [NeZero d] (B : Mat d) (e' : Vec d) (he' : vecNorm e' = 1) :
    ∑ πε, vecNorm (matVecMul (matTranspose B) (signedPermVec πε e')) ^ 2 =
      (Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) : ℝ) / d * frobNorm B ^ 2 := by
  let : Fintype (Signed d) := Fintype.ofEquiv _ (signedPermEquiv d)
  have h := columns_orbit_sq B.transpose e' he'
  rw [← (signedPermEquiv d).sum_comp, ← Fintype.card_congr (signedPermEquiv d)] at h
  have hF : matrixFrobeniusNormSq B.transpose = frobNorm B ^ 2 := by
    rw [frobNorm_sq_eq_sum_entries, Finset.sum_comm]
    rfl
  rw [hF] at h
  rw [← h]
  refine Finset.sum_congr rfl fun πε _ ↦ ?_
  rw [vecNorm_sq_eq_vecNormSq, ← signedPermEquiv_mulVec]
  rfl

/-- Lemma 6.4(b), deterministic part (`06-pressure.tex:82`): for every matrix `B`, unit `e′` and
`0 < s ≤ 2`, the average of `|Bᵗ Π e′|^s` over the `2^d d!` signed permutation matrices `Π` is at
least `|B|_F^s / d`. `Π e′` is `i ↦ ±e′_{σ i}` (the average over all `σ`, signs, is the same with
`σ⁻¹`). -/
theorem signedPerm_avg_ge {d : ℕ} [NeZero d] (B : Mat d) (e' : Vec d)
    (he' : Book.Ch02.vecNorm e' = 1) (s : ℝ) (hs : 0 < s) (hs2 : s ≤ 2) :
    frobNorm B ^ s / d ≤
      (Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) : ℝ)⁻¹ *
        ∑ πε : Equiv.Perm (Fin d) × (Fin d → Bool),
          Book.Ch02.vecNorm (matVecMul (matTranspose B)
            (fun i ↦ (if πε.2 i then -1 else 1) * e' (πε.1 i))) ^ s := by
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) := by
    exact_mod_cast Fintype.card_pos
  rcases (frobNorm_nonneg B).eq_or_lt with h0 | hF
  · rw [← h0, Real.zero_rpow hs.ne', zero_div]
    exact mul_nonneg (inv_nonneg.2 hN.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
  have hsq := signedPerm_sum_sq B e' he'
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ frobNorm B → x ^ 2 ≤ frobNorm B ^ (2 - s) * x ^ s :=
    fun x hx hxF ↦ by
      calc x ^ 2 = x ^ (2 - s) * x ^ s := by
            rw [← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_two]
        _ ≤ _ := by gcongr
  have hle := Finset.sum_le_sum fun πε (_ : πε ∈ Finset.univ) ↦
    key _ (vecNorm_nonneg (matVecMul (matTranspose B) (signedPermVec πε e')))
      (exconv_vecNorm_transpose_le_frobNorm B ((vecNorm_signedPermVec πε e').trans he'))
  rw [hsq, ← Finset.mul_sum] at hle
  have hsplit : frobNorm B ^ 2 = frobNorm B ^ (2 - s) * frobNorm B ^ s := by
    rw [← Real.rpow_add hF, sub_add_cancel, Real.rpow_two]
  rw [hsplit, mul_left_comm] at hle
  have := le_of_mul_le_mul_left hle (Real.rpow_pos_of_pos hF _)
  rw [le_inv_mul_iff₀ hN]
  calc _ = _ := by ring
    _ ≤ _ := this

/-- Lemma 6.4(b) at the orders `s ≥ 2`: the average of `|Bᵗ Π e'|^s` over the signed permutations
is at least `d^{-s/2} |B|_F^s`. -/
theorem signedPerm_avg_ge_of_two_le [NeZero d] (B : Mat d) (e' : Vec d) (he' : vecNorm e' = 1)
    {s : ℝ} (hs : 2 ≤ s) :
    (d : ℝ) ^ (-s / 2) * frobNorm B ^ s ≤
      (Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) : ℝ)⁻¹ *
        ∑ πε, vecNorm (matVecMul (matTranspose B) (signedPermVec πε e')) ^ s := by
  obtain ⟨ι, _, _, R, hR, hJ⟩ := exconv_frobNorm_rpow_le (d := d)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) := by
    exact_mod_cast Fintype.card_pos
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- average the inequality of the subfamily `R` over the directions `Π e'`
  have h := Finset.sum_le_sum fun πε (_ : πε ∈ Finset.univ) ↦
    hJ (signedPermVec πε e') ((vecNorm_signedPermVec πε e').trans he') B s hs
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm] at h
  simp_rw [fun i ↦ sum_signedPermVec_matVecMul (hR i)
    (fun v ↦ vecNorm (matVecMul (matTranspose B) v) ^ s) e'] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hι.ne'] at h
  rw [le_inv_mul_iff₀ hN, neg_div, Real.rpow_neg hd.le, mul_left_comm,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd _)]
  exact h

/-- Both ranges of Lemma 6.4(b) with the constant `min(1/d, d^{-P/2})` of the lemma, for the orders
`0 < s ≤ P`. -/
theorem signedPerm_avg_ge_min [NeZero d] (B : Mat d) (e' : Vec d) (he' : vecNorm e' = 1)
    {s P : ℝ} (hs : 0 < s) (hsP : s ≤ P) :
    min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2)) * frobNorm B ^ s ≤
      (Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) : ℝ)⁻¹ *
        ∑ πε, vecNorm (matVecMul (matTranspose B) (signedPermVec πε e')) ^ s := by
  have hF := Real.rpow_nonneg (frobNorm_nonneg B) s
  rcases le_total s 2 with h2 | h2
  · refine le_trans ?_ (signedPerm_avg_ge B e' he' s hs h2)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hF).trans_eq (one_div_mul_eq_div _ _)
  · refine le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hF)
      (signedPerm_avg_ge_of_two_le B e' he' h2)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_neZero d) (by linarith)

/-- The case of one row, for Lemma 11.1: for `p ≥ 2` and a unit vector `e`, the average of
`|a · Π e|^p` over the signed permutations is at least `d^{-p/2} |a|^p`. -/
theorem signedPerm_avg_vecDot_ge [NeZero d] (a e : Vec d) (he : vecNorm e = 1) {p : ℝ}
    (hp : 2 ≤ p) :
    (d : ℝ) ^ (-p / 2) * vecNorm a ^ p ≤
      (Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) : ℝ)⁻¹ *
        ∑ πε, |vecDot a (signedPermVec πε e)| ^ p := by
  have hsq (x : Vec d) : vecNorm x ^ 2 = ∑ i, x i ^ 2 := by
    rw [vecNorm_sq_eq_vecNormSq]
    simp only [vecNormSq, vecDot, pow_two]
  have h1 : ∑ i, e i ^ 2 = 1 := by rw [← hsq, he, one_pow]
  have hF : frobNorm (Matrix.vecMulVec a e) = vecNorm a := by
    refine (sq_eq_sq₀ (frobNorm_nonneg _) (vecNorm_nonneg _)).1 ?_
    simp only [frobNorm_sq_eq_sum_entries, hsq, Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum,
      h1, mul_one]
  have hv (v : Vec d) : vecNorm (matVecMul (matTranspose (Matrix.vecMulVec a e)) v) =
      |vecDot a v| := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (abs_nonneg _)).1 ?_
    have hi (i : Fin d) : matVecMul (matTranspose (Matrix.vecMulVec a e)) v i =
        e i * vecDot a v := by
      change ∑ j, a j * e i * v j = e i * ∑ j, a j * v j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [hsq, hi, mul_pow, ← Finset.sum_mul, h1, one_mul, sq_abs]
  simpa only [hF, hv] using signedPerm_avg_ge_of_two_le (Matrix.vecMulVec a e) e he hp

end ScalarMultifractal.SignedPerm
