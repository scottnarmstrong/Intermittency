module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators

/-! # Minors along a product of nearly diagonal matrices

The proof of Lemma 12.7 (`12-spectra.tex:121-125`) follows the maximal minors of a product of
`d × d` matrices applied to a `d × m` matrix. The minors are indexed by all maps
`J : Fin m → Fin d`; they vanish unless `J` is injective, which is where the sum `S*_m(z)` of the
`m` largest coordinates enters. -/

public section

open Matrix Finset

namespace MatrixChaos

variable {d m : ℕ}

/-- Row expansion of the determinant of a product over all index maps. -/
private theorem spatial_det_mul (M : Matrix (Fin m) (Fin d) ℝ) (V : Matrix (Fin d) (Fin m) ℝ) :
    (M * V).det = ∑ J : Fin m → Fin d, (∏ r, M r (J r)) * (V.submatrix J id).det := by
  have h : M * V = fun r => ∑ a, M r a • V a := by
    ext r c
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h]
  change (detRowAlternating (R := ℝ) (n := Fin m)).toMultilinearMap
    (fun r => ∑ a, M r a • V a) = _
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- The action of `M` on functions of index maps, the `m`-th tensor power of `M`. -/
private noncomputable def spatialAct (M : Matrix (Fin d) (Fin d) ℝ) (F : (Fin m → Fin d) → ℝ)
    (I : Fin m → Fin d) : ℝ :=
  ∑ J : Fin m → Fin d, (∏ r, M (I r) (J r)) * F J

private theorem spatial_minor_mul (M : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin m) ℝ)
    (I : Fin m → Fin d) :
    ((M * V).submatrix I id).det = spatialAct M (fun J => (V.submatrix J id).det) I :=
  spatial_det_mul (M.submatrix I id) V

private theorem spatial_minor_eq_zero (V : Matrix (Fin d) (Fin m) ℝ) {I : Fin m → Fin d}
    (hI : ¬ Function.Injective I) : (V.submatrix I id).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hI
  exact det_zero_of_row_eq hne (by ext c; simp [hij])

/-- Multiplication by a diagonal matrix multiplies each minor by the product of its rows. -/
theorem spatial_minor_diagonal_mul (g : Fin d → ℝ) (V : Matrix (Fin d) (Fin m) ℝ)
    (I : Fin m → Fin d) :
    ((diagonal g * V).submatrix I id).det = (∏ r, g (I r)) * (V.submatrix I id).det := by
  rw [show (diagonal g * V).submatrix I id =
    of fun r c => g (I r) * (V.submatrix I id) r c by ext r c; simp [diagonal_mul]]
  exact det_mul_column _ _

private theorem spatialAct_diagonal (g : Fin d → ℝ) (F : (Fin m → Fin d) → ℝ)
    (I : Fin m → Fin d) : spatialAct (diagonal g) F I = (∏ r, g (I r)) * F I := by
  rw [spatialAct, sum_eq_single I]
  · simp
  · intro J _ hJ
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hJ
    rw [prod_eq_zero (mem_univ r)
      (show diagonal g (I r) (J r) = 0 from diagonal_apply_ne g hr.symm), zero_mul]
  · exact fun h => (h (mem_univ _)).elim

private theorem spatial_abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] {x y : ι → ℝ} {a s : ℝ}
    (ha : 1 ≤ a) (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ a) (hs : ∀ i, |x i - y i| ≤ s)
    (T : Finset ι) : |∏ i ∈ T, x i - ∏ i ∈ T, y i| ≤ T.card * a ^ T.card * s := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs i)
    have hX : |∏ i ∈ T, x i| ≤ a ^ T.card := by
      rw [abs_prod]
      simpa using Finset.prod_le_prod₀ (s := T) (fun i _ => abs_nonneg (x i)) fun i _ => hx i
    have hp : 0 ≤ a ^ T.card := by positivity
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    calc |x i * ∏ i ∈ T, x i - y i * ∏ i ∈ T, y i|
        = |(x i - y i) * ∏ i ∈ T, x i + y i * (∏ i ∈ T, x i - ∏ i ∈ T, y i)| := by ring_nf
      _ ≤ s * a ^ T.card + a * (T.card * a ^ T.card * s) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        · exact hs i
        · exact hy i
      _ ≤ a * (s * a ^ T.card) + a * (T.card * a ^ T.card * s) := by
        exact add_le_add_left (le_mul_of_one_le_left (by positivity) ha) _
      _ = _ := by push_cast; ring

private theorem spatialAct_sub_le {M N : Matrix (Fin d) (Fin d) ℝ} {F : (Fin m → Fin d) → ℝ}
    {a s c : ℝ} (ha : 1 ≤ a) (hM : ∀ k l, |M k l| ≤ a) (hN : ∀ k l, |N k l| ≤ a)
    (hs : ∀ k l, |M k l - N k l| ≤ s) (hF : ∀ J, |F J| ≤ c) (I : Fin m → Fin d) :
    |spatialAct M F I - spatialAct N F I| ≤ (d : ℝ) ^ m * (m * a ^ m * s) * c := by
  rw [spatialAct, spatialAct, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (J : Fin m → Fin d) : |(∏ r, M (I r) (J r)) * F J - (∏ r, N (I r) (J r)) * F J| ≤
      (m * a ^ m * s) * c := by
    have hp := spatial_abs_prod_sub_prod_le ha (fun r => hM (I r) (J r))
      (fun r => hN (I r) (J r)) (fun r => hs (I r) (J r)) univ
    rw [card_univ, Fintype.card_fin] at hp
    rw [← sub_mul, abs_mul]
    exact mul_le_mul hp (hF J) (abs_nonneg _) ((abs_nonneg _).trans hp)
  refine (sum_le_sum fun J _ => h J).trans_eq ?_
  simp [mul_assoc]

/-- A sum over `m` distinct indices is at most `S*_m`. -/
theorem spatial_sum_le_topSum (hm : m ≤ d) (z : Fin d → ℝ) {I : Fin m → Fin d}
    (hI : Function.Injective I) : ∑ r, z (I r) ≤ topSum m hm z := by
  have h := le_ciSup (f := fun s : {s : Finset (Fin d) // s.card = m} => ∑ i ∈ s.1, z i)
    (Set.finite_range _).bddAbove ⟨univ.map ⟨I, hI⟩, by simp⟩
  simpa [topSum] using h

private theorem spatialAct_le (hm : m ≤ d) {M : Matrix (Fin d) (Fin d) ℝ}
    {F : (Fin m → Fin d) → ℝ} {z : Fin d → ℝ} {a s c : ℝ} (ha : 1 ≤ a)
    (hM : ∀ k l, |M k l| ≤ a) (hz : ∀ k, Real.exp (z k) ≤ a)
    (hs : ∀ k l, |M k l - diagonal (fun i => Real.exp (z i)) k l| ≤ s)
    (hF : ∀ J, |F J| ≤ c) {I : Fin m → Fin d} (hI : Function.Injective I) :
    |spatialAct M F I| ≤ (Real.exp (topSum m hm z) + (d : ℝ) ^ m * (m * a ^ m * s)) * c := by
  have hN (k l : Fin d) : |diagonal (fun i => Real.exp (z i)) k l| ≤ a := by
    rw [diagonal_apply]
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      exact hz k
    · simpa using zero_le_one.trans ha
  have h := spatialAct_sub_le ha hM hN hs hF I
  have hD : |spatialAct (diagonal fun i => Real.exp (z i)) F I| ≤
      Real.exp (topSum m hm z) * c := by
    rw [spatialAct_diagonal, ← Real.exp_sum, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (spatial_sum_le_topSum hm z hI)) (hF I)
      (abs_nonneg _) (Real.exp_pos _).le
  have := abs_sub_abs_le_abs_sub (spatialAct M F I)
    (spatialAct (diagonal fun i => Real.exp (z i)) F I)
  linarith

/-- Growth of the minors along a product of nearly diagonal matrices. -/
theorem spatial_minor_growth (hm : m ≤ d) {n : ℕ} {V : ℕ → Matrix (Fin d) (Fin m) ℝ}
    {M : ℕ → Matrix (Fin d) (Fin d) ℝ} {z : Fin d → ℝ} {a s c : ℝ} (ha : 1 ≤ a)
    (hV : ∀ i < n, V (i + 1) = M i * V i) (hM : ∀ i < n, ∀ k l, |M i k l| ≤ a)
    (hz : 0 < n → ∀ k, Real.exp (z k) ≤ a)
    (hs : ∀ i < n, ∀ k l, |M i k l - diagonal (fun j => Real.exp (z j)) k l| ≤ s) (hs0 : 0 ≤ s)
    (h0 : ∀ J, |((V 0).submatrix J id).det| ≤ c) (J : Fin m → Fin d) :
    |((V n).submatrix J id).det| ≤
      (Real.exp (topSum m hm z) + (d : ℝ) ^ m * (m * a ^ m * s)) ^ n * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h0 J)
  suffices h : ∀ i ≤ n, ∀ J : Fin m → Fin d, |((V i).submatrix J id).det| ≤
      (Real.exp (topSum m hm z) + (d : ℝ) ^ m * (m * a ^ m * s)) ^ i * c from h n le_rfl J
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    intro hi J
    by_cases hJ : Function.Injective J
    · rw [hV i hi, spatial_minor_mul, pow_succ', mul_assoc]
      exact spatialAct_le hm ha (hM i hi) (hz (by omega)) (hs i hi) (ih (by omega)) hJ
    · rw [spatial_minor_eq_zero _ hJ, abs_zero]
      positivity

/-- Difference of the minors along two products of nearly diagonal matrices with the same start:
the telescoping form of the expansion in Step 2 of Lemma 12.7 (`12-spectra.tex:125`). -/
theorem spatial_minor_sub_le (hm : m ≤ d) {n : ℕ} {V V' : ℕ → Matrix (Fin d) (Fin m) ℝ}
    {M M' : ℕ → Matrix (Fin d) (Fin d) ℝ} {z : Fin d → ℝ} {a s q E R : ℝ} {ρ f : ℕ → ℝ}
    (ha : 1 ≤ a) (hV : ∀ i < n, V (i + 1) = M i * V i) (hV' : ∀ i < n, V' (i + 1) = M' i * V' i)
    (h0 : V 0 = V' 0) (hM : ∀ i < n, ∀ k l, |M i k l| ≤ a) (hM' : ∀ i < n, ∀ k l, |M' i k l| ≤ a)
    (hz : 0 < n → ∀ k, Real.exp (z k) ≤ a)
    (hs : ∀ i < n, ∀ k l, |M' i k l - diagonal (fun j => Real.exp (z j)) k l| ≤ s)
    (hρ : ∀ i < n, ∀ k l, |M' i k l - M i k l| ≤ ρ i)
    (hf : ∀ i < n, ∀ J, |((V i).submatrix J id).det| ≤ f i) (hq : 1 ≤ q) (hE : 1 ≤ E)
    (hR : 0 ≤ R) (hκ : Real.exp (topSum m hm z) + (d : ℝ) ^ m * (m * a ^ m * s) ≤ q * E)
    (hb : ∀ i < n, (d : ℝ) ^ m * (m * a ^ m * ρ i) * f i ≤ R * E ^ i) (J : Fin m → Fin d) :
    |((V' n).submatrix J id).det - ((V n).submatrix J id).det| ≤ n * (q * E) ^ n * R := by
  suffices h : ∀ i ≤ n, ∀ J : Fin m → Fin d,
      |((V' i).submatrix J id).det - ((V i).submatrix J id).det| ≤ i * (q * E) ^ i * R from
    h n le_rfl J
  intro i
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    intro hi J
    by_cases hJ : Function.Injective J
    · have h₁ := spatialAct_le hm ha (hM' i hi) (hz (by omega)) (hs i hi) (ih (by omega)) hJ
      have h₂ := spatialAct_sub_le ha (hM' i hi) (hM i hi) (hρ i hi) (hf i hi) J
      have he : ((V' (i + 1)).submatrix J id).det - ((V (i + 1)).submatrix J id).det =
          spatialAct (M' i) (fun J => ((V' i).submatrix J id).det -
            ((V i).submatrix J id).det) J +
          (spatialAct (M' i) (fun J => ((V i).submatrix J id).det) J -
            spatialAct (M i) (fun J => ((V i).submatrix J id).det) J) := by
        rw [hV i hi, hV' i hi, spatial_minor_mul, spatial_minor_mul]
        simp only [spatialAct, mul_sub, sum_sub_distrib]
        ring
      have hE' : E ^ i ≤ (q * E) ^ (i + 1) :=
        (pow_le_pow_right₀ hE i.le_succ).trans
          (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hq) _)
      rw [he]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ q * E * (i * (q * E) ^ i * R) + R * E ^ i :=
          add_le_add (h₁.trans (by gcongr)) (h₂.trans (hb i hi))
        _ ≤ q * E * (i * (q * E) ^ i * R) + R * (q * E) ^ (i + 1) := by gcongr
        _ = _ := by push_cast; ring
    · rw [spatial_minor_eq_zero _ hJ, spatial_minor_eq_zero _ hJ, sub_zero, abs_zero]
      positivity

/-- The squared volume of the columns is the normalized square sum of all minors. -/
private theorem spatial_wedgeNorm_sq (V : Matrix (Fin d) (Fin m) ℝ) :
    (m.factorial : ℝ) * (Vᵀ * V).det = ∑ J : Fin m → Fin d, (V.submatrix J id).det ^ 2 := by
  have h (σ : Equiv.Perm (Fin m)) : (Vᵀ * V).det = ∑ J : Fin m → Fin d,
      (Equiv.Perm.sign σ : ℝ) * (∏ r, V (J (σ r)) r) * (V.submatrix J id).det := by
    rw [spatial_det_mul, ← (Equiv.arrowCongr σ⁻¹ (Equiv.refl (Fin d))).sum_comp]
    refine sum_congr rfl fun J _ => ?_
    have hd := det_permute σ (V.submatrix J id)
    have he : V.submatrix (Equiv.arrowCongr σ⁻¹ (Equiv.refl (Fin d)) J) id =
      (V.submatrix J id).submatrix σ id := by
      ext a b
      simp [Equiv.arrowCongr, Equiv.Perm.inv_def]
    rw [he, hd]
    simp [Equiv.arrowCongr, Equiv.Perm.inv_def]
    ring
  calc _ = ∑ σ : Equiv.Perm (Fin m), (Vᵀ * V).det := by
        simp [Fintype.card_perm]
    _ = ∑ J : Fin m → Fin d, ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) * (∏ r, V (J (σ r)) r) * (V.submatrix J id).det := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => h σ
    _ = _ := by
      refine sum_congr rfl fun J _ => ?_
      rw [← sum_mul, sq]
      congr 1
      rw [det_apply']
      rfl

private theorem spatial_norm_minors (V : Matrix (Fin d) (Fin m) ℝ) :
    ‖WithLp.toLp 2 fun J : Fin m → Fin d => (V.submatrix J id).det‖ =
      Real.sqrt m.factorial * wedgeNorm V.col := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← spatial_wedgeNorm_sq, Real.sqrt_mul (by positivity)]
  rfl

/-- Each minor is bounded by the volume of the columns. -/
theorem spatial_abs_minor_le (V : Matrix (Fin d) (Fin m) ℝ) (J : Fin m → Fin d) :
    |(V.submatrix J id).det| ≤ Real.sqrt m.factorial * wedgeNorm V.col := by
  rw [← spatial_norm_minors]
  exact PiLp.norm_apply_le (WithLp.toLp 2 fun J : Fin m → Fin d => (V.submatrix J id).det) J

/-- Volumes of columns are Lipschitz in the minors. -/
theorem spatial_wedgeNorm_sub_le {V V' : Matrix (Fin d) (Fin m) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ J : Fin m → Fin d, |(V'.submatrix J id).det - (V.submatrix J id).det| ≤ c) :
    |wedgeNorm V'.col - wedgeNorm V.col| ≤ Real.sqrt ((d : ℝ) ^ m) * c := by
  have hf : 1 ≤ Real.sqrt (m.factorial : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast m.factorial_pos)
  have h₁ := abs_norm_sub_norm_le
    (WithLp.toLp 2 fun J : Fin m → Fin d => (V'.submatrix J id).det)
    (WithLp.toLp 2 fun J : Fin m → Fin d => (V.submatrix J id).det)
  rw [spatial_norm_minors, spatial_norm_minors, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), ← WithLp.toLp_sub, EuclideanSpace.norm_eq] at h₁
  refine (le_mul_of_one_le_left (abs_nonneg _) hf).trans (h₁.trans ?_)
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((sum_le_sum fun J _ => ?_).trans_eq
    (by simp : ∑ _J : Fin m → Fin d, c ^ 2 = _))
  exact pow_le_pow_left₀ (norm_nonneg _) (h J) 2

end MatrixChaos
