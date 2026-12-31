module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Root.Defs.Shell

/-!
# The pointwise bounds on `g_{k,y}`

AZ Lemma `l.two.chain`(b), `sections/09-two-levels.tex:128` and `:167`:
`|g_{k,y}| + 3^k |∇g_{k,y}| ≤ C 3^{-k} 𝔰_k(S_{k,y})`, where `𝔰_k(S)` is
`AnomalousScaling.Root.shellSize 0 k S j`. `|g|` is the Euclidean norm and `|∇g|` the operator norm.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg matrixOperatorNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open DivergenceFormProcess.Decay
open scoped ContDiff ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-! ### The size `𝔰_k(S)` of a shell -/

theorem chain_shellSize_ne_top (k : ℤ) (j : ShellField d) {S : Set (Vec d)}
    (hS : Bornology.IsBounded S) : Root.shellSize 0 k S j ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hS.isCompact_closure.exists_bound_of_continuousOn
    (AnomalousScaling.Root.rootContinuous_shellWeight k j).continuousOn
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((3 : ℝ) ^ (-((0 : ℝ) * k))) *
    ENNReal.ofReal C) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  exact mul_le_mul' le_rfl (iSup₂_le fun x hx ↦
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x (subset_closure hx))))

theorem chain_shellWeight_le (k : ℤ) (j : ShellField d) {S : Set (Vec d)}
    (hS : Bornology.IsBounded S) {x : Vec d} (hx : x ∈ S) :
    Root.shellWeight k j x ≤ (Root.shellSize 0 k S j).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal (chain_shellSize_ne_top k j hS)).1 ?_
  rw [Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (Root.shellWeight k j x)) x hx

/-- `𝔰 = 𝔰_k(V + (-3^{k+1}, 3^{k+1})^d)` is finite and bounds the weight on `V`. -/
theorem chain_shellSize_enlarged (k : ℤ) (j : ShellField d) {V : Set (Vec d)}
    (hV : Bornology.IsBounded V) :
    let E := V + Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
    Root.shellSize 0 k E j ≠ ⊤ ∧
      ∀ w ∈ V, Root.shellWeight k j w ≤ (Root.shellSize 0 k E j).toReal := by
  intro E
  have hE : Bornology.IsBounded E :=
    hV.add (Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Ioo _ _)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := zpow_pos three_pos _
  exact ⟨chain_shellSize_ne_top k j hE, fun w hw ↦ chain_shellWeight_le k j hE
    ⟨w, hw, 0, fun _ _ ↦ ⟨neg_lt_zero.2 h3, h3⟩, add_zero w⟩⟩

/-! ### Euclidean norms and matrix entries -/

private noncomputable def chainEntry (a b : Fin d) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)

theorem chain_vecNorm_le_sum (w : Vec d) : vecNorm w ≤ ∑ i, |w i| := by
  refine (sq_le_sq₀ (vecNorm_nonneg w) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 ?_
  rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
  refine le_trans (le_of_eq ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (w i))
  simp only [vecNormSq, vecDot, ← sq, sq_abs]

theorem chain_vecNorm_smul (r : ℝ) (v : Vec d) : vecNorm (r • v) = |r| * vecNorm v := by
  unfold Homogenization.Book.Ch02.vecNorm
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem chain_vecNorm_add_le (u v : Vec d) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  unfold Homogenization.Book.Ch02.vecNorm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem chain_vecNorm_sum_le {ι : Type*} (T : Finset ι) (v : ι → Vec d) :
    vecNorm (∑ t ∈ T, v t) ≤ ∑ t ∈ T, vecNorm (v t) := by
  unfold Homogenization.Book.Ch02.vecNorm
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

private theorem chain_vecNorm_basisVec_le (a : Fin d) : vecNorm (basisVec a) ≤ 1 := by
  refine (chain_vecNorm_le_sum _).trans_eq ?_
  rw [Finset.sum_eq_single a (fun b _ h ↦ by simp [h]) (by simp)]
  simp

private theorem chain_abs_apply_le_vecNorm (v : Vec d) (i : Fin d) : |v i| ≤ vecNorm v :=
  (norm_le_pi_norm v i).trans (norm_vec_le_vecNorm v)

/-! ### Tensor products of functions of one variable -/

private theorem chain_upsilon_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, |upsilon t| ≤ A ∧
    |_root_.deriv upsilon t| ≤ A ∧ |_root_.deriv (_root_.deriv upsilon) t| ≤ A := by
  have h0 : ∀ t, 0 ≤ upsilonZero t ∧ upsilonZero t ≤ 1 := fun t ↦ by
    constructor
    · have h := monotone_upsilonZero (min_le_left t (1 / 4))
      rwa [upsilonZero_of_le (min_le_right _ _)] at h
    · have h := monotone_upsilonZero (le_max_left t (3 / 4))
      rwa [upsilonZero_of_ge (le_max_right _ _)] at h
  have hsupp : HasCompactSupport upsilon :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦
      upsilon_eq_zero (le_abs.2 (by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · exact Or.inr (by linarith only [h])
        · exact Or.inl (by linarith only [h])))
  have h2 : ContDiff ℝ 2 upsilon := contDiff_upsilon.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : Continuous (_root_.deriv (_root_.deriv upsilon)) :=
    (h2.iterate_deriv' 0 2).continuous
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hsupp.deriv.deriv
  have heq : ∀ t, upsilon t = upsilonZero (1 + t) - upsilonZero t := fun t ↦ by
    rcases le_total t 0 with h | h
    · rw [upsilon_of_nonpos h, upsilonZero_of_le (t := t) (by linarith only [h]), sub_zero]
    · rw [upsilon_of_nonneg h, upsilonZero_of_ge (t := 1 + t) (by linarith only [h])]
  refine ⟨max 4 M, le_trans (by norm_num) (le_max_left _ _), fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [abs_of_nonneg (upsilon_nonneg t)]
    refine le_trans ?_ (le_max_left _ _)
    rw [heq]
    linarith only [(h0 (1 + t)).2, (h0 t).1]
  · refine le_trans ?_ (le_max_left _ _)
    have hdiff : Differentiable ℝ upsilonZero :=
      contDiff_upsilonZero.differentiable (by simp)
    have hd : _root_.deriv upsilon t =
        _root_.deriv upsilonZero (1 + t) - _root_.deriv upsilonZero t := by
      rw [funext heq]
      exact (((hdiff (1 + t)).hasDerivAt.comp_const_add 1 t).sub (hdiff t).hasDerivAt).deriv
    rw [hd, abs_le]
    have h1 := monotone_upsilonZero.deriv_nonneg (x := 1 + t)
    have h1' := monotone_upsilonZero.deriv_nonneg (x := t)
    have h3 := deriv_upsilonZero_le (1 + t)
    have h4 := deriv_upsilonZero_le t
    constructor <;> linarith only [h1, h1', h3, h4]
  · exact (hM t).trans (le_max_right _ _)

private theorem chain_hasFDerivAt_tensor (k : ℤ) (y : Fin d → ℤ) {f : Fin d → ℝ → ℝ}
    (hf : ∀ a, Differentiable ℝ (f a)) (x : Vec d) :
    HasFDerivAt (fun z : Vec d ↦ ∏ a, f a ((3 : ℝ) ^ (-k) * z a - y a))
      (∑ a, (∏ b ∈ Finset.univ.erase a, f b ((3 : ℝ) ^ (-k) * x b - y b)) •
        (_root_.deriv (f a) ((3 : ℝ) ^ (-k) * x a - y a) •
          ((3 : ℝ) ^ (-k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a)))
      x := by
  refine HasFDerivAt.finsetProd fun a _ ↦ ?_
  have h : HasFDerivAt (fun z : Vec d ↦ (3 : ℝ) ^ (-k) * z a - y a)
      ((3 : ℝ) ^ (-k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a) x :=
    ((hasFDerivAt_apply a x).const_mul ((3 : ℝ) ^ (-k))).sub_const _
  exact (hf a _).hasDerivAt.comp_hasFDerivAt x h

private theorem chain_abs_fderiv_tensor_le (k : ℤ) (y : Fin d → ℤ) {f : Fin d → ℝ → ℝ}
    (hf : ∀ a, Differentiable ℝ (f a)) {A : ℝ} (hA : 1 ≤ A)
    (h0 : ∀ a t, |f a t| ≤ A) (h1 : ∀ a t, |_root_.deriv (f a) t| ≤ A) (x v : Vec d)
    (hv : ∀ a, |v a| ≤ 1) :
    |fderiv ℝ (fun z : Vec d ↦ ∏ a, f a ((3 : ℝ) ^ (-k) * z a - y a)) x v| ≤
      d * A ^ d * (3 : ℝ) ^ (-k) := by
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-k) := zpow_nonneg zero_le_three _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  rw [(chain_hasFDerivAt_tensor k y hf x).fderiv, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a ∈ Finset.univ, |((∏ b ∈ Finset.univ.erase a,
        f b ((3 : ℝ) ^ (-k) * x b - y b)) •
      (_root_.deriv (f a) ((3 : ℝ) ^ (-k) * x a - y a) •
        ((3 : ℝ) ^ (-k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a))) v| ≤
      A ^ d * (3 : ℝ) ^ (-k) := fun a _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, abs_mul, Finset.abs_prod, abs_of_nonneg h3]
    have hprod : ∏ b ∈ Finset.univ.erase a, |f b ((3 : ℝ) ^ (-k) * x b - y b)| ≤ A ^ (d - 1) := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun b _ ↦ h0 b _).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin]
    have hd : A ^ (d - 1) * A = A ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel (Fin.pos a)]
    calc _ ≤ A ^ (d - 1) * (A * ((3 : ℝ) ^ (-k) * 1)) := by
          refine mul_le_mul hprod ?_ (by positivity) (pow_nonneg hA0 _)
          exact mul_le_mul (h1 _ _) (mul_le_mul_of_nonneg_left (hv a) h3)
            (mul_nonneg h3 (abs_nonneg _)) hA0
      _ = A ^ d * (3 : ℝ) ^ (-k) := by rw [← hd]; ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### `g_{k,y}` and its derivative -/

private theorem chain_partitionShell_apply (j : ShellField d) (k : ℤ) (y : Fin d → ℤ)
    (x : Vec d) (i : Fin d) :
    partitionShell j k y x i =
      partitionBump k y x * ∑ b, ShellField.deriv j x (basisVec b) b i -
        ∑ a, j x i a * fderiv ℝ (partitionBump k y) x (basisVec a) := by
  have h : ∀ b, euclideanCoordDeriv b (fun z ↦ j z b i) x =
      ShellField.deriv j x (basisVec b) b i := fun b ↦ by
    have hd : HasFDerivAt (fun z ↦ j z b i)
        ((chainEntry b i).comp (ShellField.deriv j x)) x :=
      (chainEntry b i).hasFDerivAt.comp x (ShellField.hasFDerivAt j x)
    change fderiv ℝ (fun z ↦ j z b i) x (basisVec b) = _
    rw [hd.fderiv]
    rfl
  simp only [partitionShell, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, skewFieldDiv_apply, h]
  rfl

private theorem chain_hasFDerivAt_entry (j : ShellField d) (x : Vec d) (a b : Fin d) :
    HasFDerivAt (fun z ↦ j z a b) ((chainEntry a b).comp (ShellField.deriv j x)) x :=
  (chainEntry a b).hasFDerivAt.comp x (ShellField.hasFDerivAt j x)

private theorem chain_hasFDerivAt_derivEntry (j : ShellField d) (x : Vec d) (e : Vec d)
    (a b : Fin d) :
    HasFDerivAt (fun z ↦ ShellField.deriv j z e a b)
      ((chainEntry a b).comp ((ContinuousLinearMap.apply ℝ (Mat d) e).comp
        (ShellField.secondDeriv j x))) x :=
  (chainEntry a b).hasFDerivAt.comp x
    ((ContinuousLinearMap.apply ℝ (Mat d) e).hasFDerivAt.comp x
      (ShellField.deriv_hasFDerivAt j x))

private theorem chain_partialBump_eq (k : ℤ) (y : Fin d → ℤ) (a : Fin d) :
    (fun x ↦ fderiv ℝ (partitionBump k y) x (basisVec a)) = fun x ↦
      (3 : ℝ) ^ (-k) * ∏ b, (if b = a then _root_.deriv upsilon else upsilon)
        ((3 : ℝ) ^ (-k) * x b - y b) := by
  have hu : Differentiable ℝ upsilon := contDiff_upsilon.differentiable (by simp)
  funext x
  have h := chain_hasFDerivAt_tensor k y (f := fun _ ↦ upsilon) (fun _ ↦ hu) x
  change fderiv ℝ (fun z : Vec d ↦ ∏ b, upsilon ((3 : ℝ) ^ (-k) * z b - y b)) x (basisVec a) = _
  rw [h.fderiv, sum_apply, Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun b ↦ (if b = a then _root_.deriv upsilon else upsilon) ((3 : ℝ) ^ (-k) * x b - y b))
    (Finset.mem_univ a)]
  have hrest : ∀ b ∈ Finset.univ.erase a,
      (if b = a then _root_.deriv upsilon else upsilon) ((3 : ℝ) ^ (-k) * x b - y b) =
        upsilon ((3 : ℝ) ^ (-k) * x b - y b) := fun b hb ↦ by
    rw [ite_eq_right (Finset.ne_of_mem_erase hb)]
  rw [Finset.prod_congr rfl hrest]
  simp only [↓reduceIte, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    basisVec_apply, smul_eq_mul]
  ring

private theorem chain_contDiff_partialBump (k : ℤ) (y : Fin d → ℤ) (a : Fin d) :
    ContDiff ℝ 1 fun x ↦ fderiv ℝ (partitionBump k y) x (basisVec a) :=
  ((contDiff_partitionBump k y (n := 2)).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

theorem chain_contDiff_partitionShell (j : ShellField d) (k : ℤ) (y : Fin d → ℤ) :
    ContDiff ℝ 1 (partitionShell j k y) := by
  refine contDiff_pi.2 fun i ↦ ?_
  have hj : ∀ a b, ContDiff ℝ 1 fun z ↦ j z a b := fun a b ↦
    (chainEntry a b).contDiff.comp ((ShellField.contDiff_two j).of_le one_le_two)
  have hD : ∀ b, ContDiff ℝ 1 fun z ↦ ShellField.deriv j z (basisVec b) b i := fun b ↦
    (chainEntry b i).contDiff.comp
      ((ShellField.contDiff_deriv j).clm_apply contDiff_const)
  simp only [chain_partitionShell_apply]
  exact ((contDiff_partitionBump k y).mul (ContDiff.sum fun b _ ↦ hD b)).sub
    (ContDiff.sum fun a _ ↦ (hj i a).mul (chain_contDiff_partialBump k y a))

/-- The derivative bounds of `g_{k,y}` against the weight `|j| + 3^k |∇j| + 3^{2k} |∇²j|` at the
same point. -/
theorem chain_partitionShell_pointwise (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k : ℤ) (y : Fin d → ℤ) (x : Vec d),
      vecNorm (partitionShell j k y x) ≤ C * (3 : ℝ) ^ (-k) * Root.shellWeight k j x ∧
      ∀ v : Vec d, vecNorm v ≤ 1 → vecNorm (fderiv ℝ (partitionShell j k y) x v) ≤
        C * (3 : ℝ) ^ (-(2 * k)) * Root.shellWeight k j x := by
  obtain ⟨A, hA, hu⟩ := chain_upsilon_bound
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  set B : ℝ := (d : ℝ) * A ^ d + 1 with hB
  have hAd : (1 : ℝ) ≤ A ^ d := one_le_pow₀ hA
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨(d : ℝ) * (4 * d * B * (A ^ d + 1)) + 1, by positivity, fun j k y x ↦ ?_⟩
  set t : ℝ := (3 : ℝ) ^ (-k) with ht
  have ht0 : 0 < t := zpow_pos three_pos _
  have ht2 : (3 : ℝ) ^ (-(2 * k)) = t * t := by
    rw [ht, ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    ring
  set J0 := matrixOperatorNorm (j x) with hJ0
  set J1 := matrixDerivativeNorm (ShellField.deriv j x) with hJ1
  set J2 := matrixSecondDerivativeNorm (ShellField.secondDeriv j x) with hJ2
  have n0 : 0 ≤ J0 := norm_nonneg _
  have n1 : 0 ≤ J1 := matrixDerivativeNorm_nonneg _
  have n2 : 0 ≤ J2 := matrixSecondDerivativeNorm_nonneg _
  set W := Root.shellWeight k j x with hW
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have htk : t * (3 : ℝ) ^ k = 1 := by
    rw [ht, zpow_neg, inv_mul_cancel₀ h3k.ne']
  have hWdef : W = J0 + (3 : ℝ) ^ k * J1 + (3 : ℝ) ^ (2 * k) * J2 := rfl
  have h32 : (3 : ℝ) ^ (2 * k) = (3 : ℝ) ^ k * (3 : ℝ) ^ k := by
    rw [← zpow_add₀ (three_ne_zero' ℝ), two_mul]
  have w0 : J0 ≤ W := by
    rw [hWdef, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg h3k.le n1)
      (mul_nonneg (zpow_nonneg zero_le_three _) n2))
  have w1 : J1 ≤ t * W := by
    have h : (3 : ℝ) ^ k * J1 ≤ W := by
      rw [hWdef]
      exact le_trans (le_add_of_nonneg_left n0)
        (le_add_of_nonneg_right (mul_nonneg (zpow_nonneg zero_le_three _) n2))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h ht0.le)
    rw [← mul_assoc, htk, one_mul]
  have w2 : J2 ≤ t * t * W := by
    have h : (3 : ℝ) ^ (2 * k) * J2 ≤ W := by
      rw [hWdef]
      exact le_add_of_nonneg_left (add_nonneg n0 (mul_nonneg h3k.le n1))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (mul_pos ht0 ht0).le)
    rw [h32, show t * t * ((3 : ℝ) ^ k * (3 : ℝ) ^ k * J2) =
      (t * (3 : ℝ) ^ k) * (t * (3 : ℝ) ^ k) * J2 by ring, htk, one_mul, one_mul]
  have hW0 : 0 ≤ W := n0.trans w0
  -- the entries of `j`, `∇j`, `∇²j`
  have e0 : ∀ a b, |j x a b| ≤ J0 := fun a b ↦
    Homogenization.Book.Ch02.abs_entry_le_matrixOperatorNorm _ _ _
  have e1 : ∀ e : Vec d, vecNorm e ≤ 1 → ∀ a b, |ShellField.deriv j x e a b| ≤ J1 :=
    fun e he a b ↦ (Homogenization.Book.Ch02.abs_entry_le_matrixOperatorNorm _ _ _).trans
      (matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ he)
  have e2 : ∀ e v : Vec d, vecNorm e ≤ 1 → vecNorm v ≤ 1 → ∀ a b,
      |ShellField.secondDeriv j x v e a b| ≤ J2 := fun e v he hv a b ↦
    (Homogenization.Book.Ch02.abs_entry_le_matrixOperatorNorm _ _ _).trans
      ((matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ he).trans
        (matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm _ _ hv))
  -- the bump and its derivatives
  have hdu : Differentiable ℝ upsilon := contDiff_upsilon.differentiable (by simp)
  have hddu : Differentiable ℝ (_root_.deriv upsilon) :=
    ((contDiff_upsilon.of_le (WithTop.coe_le_coe.2 le_top) :
      ContDiff ℝ 2 upsilon).iterate_deriv' 1 1).differentiable one_ne_zero
  have b0 : |partitionBump k y x| ≤ A ^ d := by
    rw [partitionBump, Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ (hu _).1).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have b1 : ∀ v : Vec d, (∀ a, |v a| ≤ 1) → |fderiv ℝ (partitionBump k y) x v| ≤ B * t :=
    fun v hv ↦ by
      refine (chain_abs_fderiv_tensor_le k y (f := fun _ ↦ upsilon) (fun _ ↦ hdu) hA
        (fun _ s ↦ (hu s).1) (fun _ s ↦ (hu s).2.1) x v hv).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht0.le
  have hbasis : ∀ a b : Fin d, |basisVec a b| ≤ 1 := fun a b ↦ by
    rw [basisVec_apply]
    split_ifs <;> simp
  have b1' : ∀ a, |fderiv ℝ (partitionBump k y) x (basisVec a)| ≤ B * t := fun a ↦
    b1 _ (hbasis a)
  have b2 : ∀ a (v : Vec d), (∀ b, |v b| ≤ 1) →
      |fderiv ℝ (fun z ↦ fderiv ℝ (partitionBump k y) z (basisVec a)) x v| ≤ B * (t * t) := by
    intro a v hv
    set f : Fin d → ℝ → ℝ := fun b ↦ if b = a then _root_.deriv upsilon else upsilon with hf
    have hfd : ∀ b, Differentiable ℝ (f b) := fun b ↦ by
      simp only [hf]
      split_ifs
      · exact hddu
      · exact hdu
    have hf0 : ∀ b s, |f b s| ≤ A := fun b s ↦ by
      simp only [hf]
      split_ifs
      · exact (hu s).2.1
      · exact (hu s).1
    have hf1 : ∀ b s, |_root_.deriv (f b) s| ≤ A := fun b s ↦ by
      simp only [hf]
      split_ifs
      · exact (hu s).2.2
      · exact (hu s).2.1
    rw [chain_partialBump_eq, fderiv_const_mul
      ((chain_hasFDerivAt_tensor k y hfd x).differentiableAt), FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, abs_mul, ← ht, abs_of_pos ht0]
    refine le_trans (mul_le_mul_of_nonneg_left
      (chain_abs_fderiv_tensor_le k y hfd hA hf0 hf1 x v hv) ht0.le) ?_
    rw [← ht, show t * ((d : ℝ) * A ^ d * t) = (d : ℝ) * A ^ d * (t * t) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_pos ht0 ht0).le
  have hAB : A ^ d ≤ A ^ d + 1 := le_add_of_nonneg_right zero_le_one
  -- a coordinatewise bound gives the Euclidean bound
  have hfin : ∀ (w : Vec d) (X : ℝ), 0 ≤ X → (∀ i, |w i| ≤ 4 * d * B * (A ^ d + 1) * X) →
      vecNorm w ≤ ((d : ℝ) * (4 * d * B * (A ^ d + 1)) + 1) * X := by
    intro w X hX h
    refine (chain_vecNorm_le_sum w).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, one_mul,
      ← mul_assoc]
    exact le_add_of_nonneg_right hX
  have hsum : ∀ (g : Fin d → ℝ) (X : ℝ), (∀ a, |g a| ≤ X) → |∑ a, g a| ≤ d * X :=
    fun g X h ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ h a).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiv : ∀ i, |∑ b, ShellField.deriv j x (basisVec b) b i| ≤ d * (t * W) := fun i ↦
    hsum _ _ fun b ↦ (e1 _ (chain_vecNorm_basisVec_le b) b i).trans w1
  constructor
  · rw [mul_assoc]
    refine hfin _ _ (mul_nonneg ht0.le hW0) fun i ↦ ?_
    have : NeZero d := ⟨(Fin.pos i).ne'⟩
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
    rw [chain_partitionShell_apply]
    have h1 : |partitionBump k y x * ∑ b, ShellField.deriv j x (basisVec b) b i| ≤
        (A ^ d + 1) * (d * (t * W)) := by
      rw [abs_mul]
      exact mul_le_mul (b0.trans hAB) (hdiv i) (abs_nonneg _) (by positivity)
    have h2 : |∑ a, j x i a * fderiv ℝ (partitionBump k y) x (basisVec a)| ≤
        d * (W * (B * t)) := hsum _ _ fun a ↦ by
      rw [abs_mul]
      exact mul_le_mul ((e0 i a).trans w0) (b1' a) (abs_nonneg _) hW0
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    have hX : (0 : ℝ) ≤ d * (t * W) := mul_nonneg (Nat.cast_nonneg d) (mul_nonneg ht0.le hW0)
    have hc : (A ^ d + 1) + B ≤ 4 * B * (A ^ d + 1) := by
      nlinarith only [hB1, hAd, mul_le_mul_of_nonneg_right hB1 (by positivity : (0 : ℝ) ≤ A ^ d)]
    calc (A ^ d + 1) * (d * (t * W)) + d * (W * (B * t))
        = ((A ^ d + 1) + B) * (d * (t * W)) := by ring
      _ ≤ (4 * B * (A ^ d + 1)) * (d * (t * W)) := mul_le_mul_of_nonneg_right hc hX
      _ = 4 * d * B * (A ^ d + 1) * (t * W) := by ring
  · intro v hv
    rw [ht2, mul_assoc]
    refine hfin _ _ (mul_nonneg (mul_pos ht0 ht0).le hW0) fun i ↦ ?_
    have : NeZero d := ⟨(Fin.pos i).ne'⟩
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
    have hv1 : ∀ a, |v a| ≤ 1 := fun a ↦ (chain_abs_apply_le_vecNorm v a).trans hv
    have hder : HasFDerivAt (fun z ↦ partitionShell j k y z i)
        ((partitionBump k y x • ∑ b, (chainEntry b i).comp
            ((ContinuousLinearMap.apply ℝ (Mat d) (basisVec b)).comp
              (ShellField.secondDeriv j x)) +
          (∑ b, ShellField.deriv j x (basisVec b) b i) • fderiv ℝ (partitionBump k y) x) -
          ∑ a, (j x i a • fderiv ℝ (fun z ↦ fderiv ℝ (partitionBump k y) z (basisVec a)) x +
            fderiv ℝ (partitionBump k y) x (basisVec a) •
              (chainEntry i a).comp (ShellField.deriv j x))) x := by
      simp only [chain_partitionShell_apply]
      refine HasFDerivAt.sub (HasFDerivAt.mul
        (((contDiff_partitionBump k y (n := 1)).differentiable one_ne_zero x).hasFDerivAt)
        (HasFDerivAt.fun_sum fun b _ ↦ chain_hasFDerivAt_derivEntry j x _ b i))
        (HasFDerivAt.fun_sum fun a _ ↦ ?_)
      exact (chain_hasFDerivAt_entry j x i a).mul
        ((chain_contDiff_partialBump k y a).differentiable one_ne_zero x).hasFDerivAt
    have happ : fderiv ℝ (partitionShell j k y) x v i =
        fderiv ℝ (fun z ↦ partitionShell j k y z i) x v := by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp x
        ((chain_contDiff_partitionShell j k y).differentiable one_ne_zero x).hasFDerivAt
      exact (DFunLike.congr_fun h.fderiv v).symm
    rw [happ, hder.fderiv]
    simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, sum_apply, smul_eq_mul]
    have h1 : |partitionBump k y x * ∑ b, ShellField.secondDeriv j x v (basisVec b) b i| ≤
        (A ^ d + 1) * (d * (t * t * W)) := by
      rw [abs_mul]
      refine mul_le_mul (b0.trans hAB) (hsum _ _ fun b ↦ ?_) (abs_nonneg _) (by positivity)
      exact (e2 _ _ (chain_vecNorm_basisVec_le b) hv b i).trans w2
    have h2 : |(∑ b, ShellField.deriv j x (basisVec b) b i) *
        fderiv ℝ (partitionBump k y) x v| ≤ d * (t * W) * (B * t) := by
      rw [abs_mul]
      exact mul_le_mul (hdiv i) (b1 v hv1) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg ht0.le hW0))
    have h3 : |∑ a, (j x i a * fderiv ℝ (fun z ↦ fderiv ℝ (partitionBump k y) z (basisVec a)) x v +
          fderiv ℝ (partitionBump k y) x (basisVec a) * ShellField.deriv j x v i a)| ≤
        d * (W * (B * (t * t)) + B * t * (t * W)) := hsum _ _ fun a ↦ by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul ((e0 i a).trans w0) (b2 a v hv1) (abs_nonneg _) hW0
      · rw [abs_mul]
        exact mul_le_mul (b1' a) ((e1 v hv i a).trans w1) (abs_nonneg _)
          (mul_nonneg (zero_le_one.trans hB1) ht0.le)
    refine (abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
    have hX : (0 : ℝ) ≤ d * (t * t * W) :=
      mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (mul_pos ht0 ht0).le hW0)
    have hc : (A ^ d + 1) + 3 * B ≤ 4 * B * (A ^ d + 1) := by
      nlinarith only [hB1, hAd, mul_le_mul_of_nonneg_right hB1 (by positivity : (0 : ℝ) ≤ A ^ d)]
    calc (A ^ d + 1) * (d * (t * t * W)) + d * (t * W) * (B * t) +
          d * (W * (B * (t * t)) + B * t * (t * W))
        = ((A ^ d + 1) + 3 * B) * (d * (t * t * W)) := by ring
      _ ≤ (4 * B * (A ^ d + 1)) * (d * (t * t * W)) := mul_le_mul_of_nonneg_right hc hX
      _ = 4 * d * B * (A ^ d + 1) * (t * t * W) := by ring

end AnomalousScaling.TwoLevel
