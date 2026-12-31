module

public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Propagation.Step.Taylor
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Model.Core.Rotation
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Propagation.Semigroup.Norm
import AnomalousScaling.FirstOrder.Decoupling.Upper
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Step 3 of the one-step estimate: the test maps of the decoupling

`04:122`–`04:126`: for `f ∈ C⁴` with `‖f‖* < ∞` and a copy `ι`, the gradient `∇_ι f` of `f` in the
variables of the copy `ι` gives the maps `Θ(V, A) = ∇_ι f(… , V·A, …)` (the other copies fixed at
`W`), which are bounded by `‖f‖*` and Lipschitz in `A` with `L_Θ = ‖f‖*`: the hypotheses of
`bkdec_decoupling`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- The gradient of `f` in the variables of the copy `ι`: `⟨∇_ι f(X), H⟩ = Df(X)[H in copy ι]`. -/
@[expose] noncomputable def pgstepGrad (f : (Fin N → Fin r → Mat d) → ℝ) (ι : Fin N)
    (X : Fin N → Fin r → Mat d) : Fin r → Mat d := fun j a b ↦
  fderiv ℝ f X (Pi.single ι (Pi.single j (Matrix.single a b (1 : ℝ))))

/-- The test map `(V, A) ↦ ∇_ι f(W with copy ι replaced by V·A)`. -/
@[expose] noncomputable def pgstepTheta (f : (Fin N → Fin r → Mat d) → ℝ) (ι : Fin N)
    (W : Fin N → Fin r → Mat d) (p : (Fin r → Mat d) × Mat d) : Fin r → Mat d :=
  pgstepGrad f ι (Function.update W ι (fun j ↦ p.1 j * p.2))

/-- The Frobenius norm is bounded by its product with the operator norm of the right factor. -/
theorem pgstep_frobNorm_mul_op_le (U Δ : Mat d) :
    MatrixChaos.frobNorm (U * Δ) ≤ MatrixChaos.frobNorm U * matrixOperatorNorm Δ := by
  have hop : matrixOperatorNorm Δ.transpose = matrixOperatorNorm Δ := by
    rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm]
    exact (Matrix.l2_opNorm_conjTranspose Δ)
  have hrow : ∀ i, ∑ k, (∑ l, U i l * Δ l k) ^ 2 ≤ matrixOperatorNorm Δ ^ 2 * ∑ l, U i l ^ 2 := by
    intro i
    have h := vecNormSq_matVecMul_le_matrixOperatorNorm_sq_mul_vecNormSq Δ.transpose (U i)
    rw [hop] at h
    simpa [vecNormSq, vecDot, matVecMul, Matrix.transpose_apply, pow_two, mul_comm] using h
  have h2 : MatrixChaos.frobNorm (U * Δ) ^ 2 ≤
      (MatrixChaos.frobNorm U * matrixOperatorNorm Δ) ^ 2 := by
    rw [MatrixChaos.frobNorm_sq_eq_sum_entries, mul_pow, MatrixChaos.frobNorm_sq_eq_sum_entries,
      mul_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [Matrix.mul_apply] using hrow i
  exact le_of_sq_le_sq h2 (mul_nonneg (MatrixChaos.frobNorm_nonneg _) (matrixOperatorNorm_nonneg _))

/-- `|A|_F ≤ √d ‖A‖_op`. -/
theorem pgstep_frob_le_op (A : Mat d) : MatrixChaos.frobNorm A ≤ Real.sqrt d * matrixOperatorNorm A := by
  have := pgstep_frobNorm_mul_op_le 1 A
  rwa [one_mul, MatrixChaos.frobNorm_one_eq] at this

/-- `Σ_j ⟨A_j, B_j⟩ ` as a sum of entries. -/
private theorem pgstep_sum_matInner (A B : Fin r → Mat d) :
    ∑ j, matInner (A j) (B j) = ∑ j, ∑ a, ∑ b, A j a b * B j a b :=
  Finset.sum_congr rfl fun _ _ ↦ FirstOrder.dec_matInner_eq _ _

/-- The Frobenius length of a tuple supported on the copy `ι`. -/
theorem pgstep_frob_single (ι : Fin N) (H : Fin r → Mat d) :
    pgsemiFrob (Pi.single ι H : Fin N → Fin r → Mat d) = Real.sqrt (∑ j, matInner (H j) (H j)) := by
  have h0 : MatrixChaos.frobNorm (0 : Mat d) = 0 := by
    simpa using MatrixChaos.frobNorm_smul_eq 0 (0 : Mat d)
  unfold pgsemiFrob
  congr 1
  rw [Finset.sum_eq_single ι (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk, h0]) (by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FirstOrder.dec_matInner_eq, Pi.single_eq_same, MatrixChaos.frobNorm_sq_eq_sum_entries]
  simp [pow_two]

/-- A tuple supported on the copy `ι` is a combination of the unit tuples. -/
private theorem pgstep_single_decomp (ι : Fin N) (H : Fin r → Mat d) :
    (Pi.single ι H : Fin N → Fin r → Mat d) = ∑ j, ∑ a, ∑ b,
      H j a b • (Pi.single ι (Pi.single j (Matrix.single a b (1 : ℝ))) : Fin N → Fin r → Mat d) := by
  ext k j' a' b'
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hk : k = ι
  · subst hk
    have e : ∀ (x : Fin r) (x1 x2 : Fin d),
        (Pi.single x (Matrix.single x1 x2 (1 : ℝ)) : Fin r → Mat d) j' a' b' =
          if x = j' ∧ x1 = a' ∧ x2 = b' then 1 else 0 := fun x x1 x2 ↦ by
      by_cases hx : x = j'
      · subst hx; simp [Matrix.single_apply]
      · simp [hx]
    simp [e, mul_ite, ite_and, Finset.sum_ite_eq']
  · simp [hk]

/-- `⟨∇_ι f(X), H⟩ = Df(X)[H in copy ι]`. -/
theorem pgstepGrad_pairing (f : (Fin N → Fin r → Mat d) → ℝ) (ι : Fin N)
    (X : Fin N → Fin r → Mat d) (H : Fin r → Mat d) :
    ∑ j, matInner (pgstepGrad f ι X j) (H j) = fderiv ℝ f X (Pi.single ι H) := by
  conv_rhs => rw [pgstep_single_decomp, map_sum]
  rw [pgstep_sum_matInner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- `|∇_ι f| ≤ ‖f‖*`. -/
theorem pgstepGrad_le {f : (Fin N → Fin r → Mat d) → ℝ} (hfn : pgsemiNorm f ≠ ⊤) (ι : Fin N)
    (X : Fin N → Fin r → Mat d) :
    Real.sqrt (∑ j, matInner (pgstepGrad f ι X j) (pgstepGrad f ι X j)) ≤
      (pgsemiNorm f).toReal := by
  set G := pgstepGrad f ι X
  set n := Real.sqrt (∑ j, matInner (G j) (G j)) with hn
  have hs : 0 ≤ ∑ j, matInner (G j) (G j) := Finset.sum_nonneg fun j _ ↦ by
    rw [FirstOrder.dec_matInner_eq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h1 := pgstepGrad_pairing f ι X G
  have h2 := pgstep_fderiv_le hfn X (Pi.single ι G)
  rw [← h1, pgstep_frob_single, abs_of_nonneg hs, ← hn] at h2
  have h3 : n ^ 2 = ∑ j, matInner (G j) (G j) := Real.sq_sqrt hs
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  rcases hn0.eq_or_lt with h0 | h0
  · rw [← h0]; exact ENNReal.toReal_nonneg
  · nlinarith

/-- `|D²f(V)[K, H₀]| ≤ ‖f‖* |K| |H₀|`. -/
theorem pgstep_second_le {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (H₀ K V : Fin N → Fin r → Mat d) :
    |fderiv ℝ (fun V ↦ fderiv ℝ f V H₀) V K| ≤
      (pgsemiNorm f).toReal * pgsemiFrob K * pgsemiFrob H₀ := by
  have hc := hf.fderiv_right (m := 3) (by norm_num)
  have h0 := iteratedFDeriv_clm_apply_const_apply hc (i := 1) (x := V) (u := H₀)
    (m := fun _ ↦ K) (by norm_num)
  have h1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := V) (n := 1)
    (Fin.snoc (fun _ : Fin 1 ↦ K) H₀)
  simp only [Fin.init_snoc, Fin.snoc_last] at h1
  have e : fderiv ℝ (fun V ↦ fderiv ℝ f V H₀) V K =
      iteratedFDeriv ℝ 2 f V (Fin.snoc (fun _ : Fin 1 ↦ K) H₀) := by
    have h4 : fderiv ℝ (fun V ↦ fderiv ℝ f V H₀) V K =
        iteratedFDeriv ℝ 1 (fun y ↦ fderiv ℝ f y H₀) V (fun _ ↦ K) := by
      rw [iteratedFDeriv_one_apply]
      rfl
    exact h4.trans (h0.trans h1.symm)
  rw [e]
  have h2 := pgsemi_weighted_eval_le hfn (by norm_num : 2 ≤ 4) V (Fin.snoc (fun _ : Fin 1 ↦ K) H₀)
  rw [Fin.prod_univ_castSucc] at h2
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.univ_unique, Finset.prod_singleton] at h2
  have hV := pgsemi_frob_nonneg V
  have h3 : 1 ≤ (1 + pgsemiFrob V) ^ 2 := one_le_pow₀ (by linarith)
  have hx := abs_nonneg (iteratedFDeriv ℝ 2 f V (Fin.snoc (fun _ : Fin 1 ↦ K) H₀))
  calc _ ≤ (1 + pgsemiFrob V) ^ 2 * |iteratedFDeriv ℝ 2 f V (Fin.snoc (fun _ : Fin 1 ↦ K) H₀)| :=
        le_mul_of_one_le_left hx h3
    _ ≤ _ := h2
    _ = _ := by simp [mul_assoc]

private theorem pgstep_sum_matInner_sub (A B C : Fin r → Mat d) :
    ∑ j, matInner (A j - B j) (C j) = ∑ j, matInner (A j) (C j) - ∑ j, matInner (B j) (C j) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [FirstOrder.dec_matInner_eq, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `∇_ι f` is `‖f‖*`-Lipschitz for the Frobenius length. -/
theorem pgstepGrad_sub_le {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (ι : Fin N) (X X' : Fin N → Fin r → Mat d) :
    Real.sqrt (∑ j, matInner (pgstepGrad f ι X j - pgstepGrad f ι X' j)
        (pgstepGrad f ι X j - pgstepGrad f ι X' j)) ≤
      (pgsemiNorm f).toReal * pgsemiFrob (X - X') := by
  set Δ : Fin r → Mat d := fun j ↦ pgstepGrad f ι X j - pgstepGrad f ι X' j with hΔ
  set n := Real.sqrt (∑ j, matInner (Δ j) (Δ j)) with hn
  have hs : 0 ≤ ∑ j, matInner (Δ j) (Δ j) := Finset.sum_nonneg fun j _ ↦ by
    rw [FirstOrder.dec_matInner_eq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have h3 : n ^ 2 = ∑ j, matInner (Δ j) (Δ j) := Real.sq_sqrt hs
  have hS : ∑ j, matInner (Δ j) (Δ j) =
      fderiv ℝ f X (Pi.single ι Δ) - fderiv ℝ f X' (Pi.single ι Δ) := by
    rw [hΔ, pgstep_sum_matInner_sub, pgstepGrad_pairing, pgstepGrad_pairing]
  have hg : ContDiff ℝ 1 (fun V ↦ fderiv ℝ f V (Pi.single ι Δ)) :=
    ((hf.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const).of_le (by norm_num)
  obtain ⟨θ, -, hθ⟩ := pgstep_taylor_line le_rfl hg X' (X - X')
  simp only [add_sub_cancel, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, iteratedFDeriv_zero_apply, Nat.factorial_one, iteratedFDeriv_one_apply] at hθ
  have h4 := pgstep_second_le hf hfn (Pi.single ι Δ) (X - X') (X' + θ • (X - X'))
  have h5 : n ^ 2 ≤ (pgsemiNorm f).toReal * pgsemiFrob (X - X') * n := by
    rw [h3, hS, hn, ← pgstep_frob_single, hθ]
    exact (le_abs_self _).trans h4
  rcases hn0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ENNReal.toReal_nonneg (pgsemi_frob_nonneg _)
  · nlinarith

/-- `⟨A, A⟩ = ‖A‖_F²`. -/
theorem pgstep_matInner_self (A : Mat d) : matInner A A = MatrixChaos.frobNorm A ^ 2 := by
  rw [FirstOrder.dec_matInner_eq, MatrixChaos.frobNorm_sq_eq_sum_entries]
  simp [pow_two]

/-- `|U·Δ| ≤ |U| ‖Δ‖_op` for tuples. -/
theorem pgstep_sqrt_mul_op_le (U : Fin r → Mat d) (Δ : Mat d) :
    Real.sqrt (∑ j, matInner (U j * Δ) (U j * Δ)) ≤
      Real.sqrt (∑ j, matInner (U j) (U j)) * matrixOperatorNorm Δ := by
  have hop := matrixOperatorNorm_nonneg Δ
  rw [← Real.sqrt_sq hop, ← Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ by
    rw [pgstep_matInner_self]; positivity)]
  refine Real.sqrt_le_sqrt ?_
  simp only [pgstep_matInner_self]
  rw [mul_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _)
    ((pgstep_frobNorm_mul_op_le _ _).trans (le_of_eq (mul_comm _ _))) 2

/-- The test maps are bounded by `A_Θ = ‖f‖*`. -/
theorem pgstepTheta_le {f : (Fin N → Fin r → Mat d) → ℝ} (hfn : pgsemiNorm f ≠ ⊤) (ι : Fin N)
    (W : Fin N → Fin r → Mat d) (p : (Fin r → Mat d) × Mat d) :
    Real.sqrt (∑ j, matInner (pgstepTheta f ι W p j) (pgstepTheta f ι W p j)) ≤
      (pgsemiNorm f).toReal :=
  pgstepGrad_le hfn ι _

/-- The test maps are Lipschitz in `A` with `L_Θ = ‖f‖*`. -/
theorem pgstepTheta_lip {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (ι : Fin N) (W : Fin N → Fin r → Mat d) (U : Fin r → Mat d)
    (A A' : Mat d) :
    Real.sqrt (∑ j, matInner (pgstepTheta f ι W (U, A) j - pgstepTheta f ι W (U, A') j)
        (pgstepTheta f ι W (U, A) j - pgstepTheta f ι W (U, A') j)) ≤
      (pgsemiNorm f).toReal * Real.sqrt (∑ j, matInner (U j) (U j)) * matrixOperatorNorm (A - A') := by
  have h := pgstepGrad_sub_le hf hfn ι (Function.update W ι (fun j ↦ U j * A))
    (Function.update W ι (fun j ↦ U j * A'))
  have e : Function.update W ι (fun j ↦ U j * A) - Function.update W ι (fun j ↦ U j * A') =
      Pi.single ι (fun j ↦ U j * (A - A')) := by
    ext k j a b
    by_cases hk : k = ι
    · subst hk; simp [mul_sub]
    · simp [hk]
  rw [e, pgstep_frob_single] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pgstep_sqrt_mul_op_le U (A - A')) ENNReal.toReal_nonneg

/-- The test maps are jointly measurable in a random element and `(V, A)`. -/
theorem pgstepTheta_measurable {Ω' : Type*} [MeasurableSpace Ω'] {f : (Fin N → Fin r → Mat d) → ℝ}
    (hf : ContDiff ℝ 4 f) (ι : Fin N) {W : Ω' → Fin N → Fin r → Mat d} (hW : Measurable W) :
    Measurable fun q : Ω' × ((Fin r → Mat d) × Mat d) ↦ pgstepTheta f ι (W q.1) q.2 := by
  have hdf : Continuous (fun V ↦ fderiv ℝ f V) := hf.continuous_fderiv (by norm_num)
  have hE : Continuous fun p : (Fin N → Fin r → Mat d) × ((Fin r → Mat d) × Mat d) ↦
      Function.update p.1 ι (fun j ↦ p.2.1 j * p.2.2) := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = ι
    · subst hk
      simp only [Function.update_self]
      exact continuous_pi fun j ↦ ((continuous_apply j).comp (continuous_fst.comp
        continuous_snd)).matrix_mul (continuous_snd.comp continuous_snd)
    · simp only [Function.update_of_ne hk]
      exact (continuous_apply k).comp continuous_fst
  have hC : Continuous fun p : (Fin N → Fin r → Mat d) × ((Fin r → Mat d) × Mat d) ↦
      pgstepGrad f ι (Function.update p.1 ι (fun j ↦ p.2.1 j * p.2.2)) :=
    continuous_pi fun j ↦ continuous_pi fun a ↦ continuous_pi fun b ↦
      (hdf.comp hE).clm_apply continuous_const
  exact hC.measurable.comp (hW.comp measurable_fst |>.prodMk measurable_snd)

end IntermittentField
