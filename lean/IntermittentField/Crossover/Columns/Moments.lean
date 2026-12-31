module

public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Crossover.Columns.Symmetry
import AnomalousScaling.FirstOrder.Mean.Symmetry
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Directional and Frobenius moments of the cell matrices -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The subtype of matrices satisfying Superdiffusion's signed-permutation predicate. -/
abbrev Signed (d : ℕ) := {S : Mat d // IsSignedPermutationMatrix S}

private theorem columns_signed_mul {A B : Mat d}
    (hA : IsSignedPermutationMatrix A) (hB : IsSignedPermutationMatrix B) :
    IsSignedPermutationMatrix (A * B) := by
  classical
  obtain ⟨σ, a, ha, hA⟩ := hA
  obtain ⟨τ, b, hb, hB⟩ := hB
  refine ⟨τ.trans σ, fun j ↦ a (τ j) * b j, ?_, ?_⟩
  · intro j
    rcases ha (τ j) with h | h <;> rcases hb j with h' | h' <;> simp [h, h']
  · intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
    · rw [hA, hB, ite_eq_left rfl]
      split <;> simp_all
    · intro k _ hk
      rw [hB, ite_eq_right hk, mul_zero]
    · simp

/-- There are finitely many signed-permutation matrices in each dimension. -/
theorem columns_signed_finite : Finite (Signed d) := by
  classical
  let f (z : Equiv.Perm (Fin d) × (Fin d → Bool)) : Mat d :=
    Matrix.of fun i j ↦ if i = z.1 j then (if z.2 j then 1 else -1) else 0
  have hr (S : Signed d) : S.1 ∈ Set.range f := by
    obtain ⟨σ, a, ha, hS⟩ := S.2
    refine ⟨(σ, fun j ↦ decide (a j = 1)), ?_⟩
    ext i j
    rw [hS]
    rcases ha j with h | h <;> norm_num [f, h]
  exact Finite.of_injective (fun S : Signed d ↦ (⟨S.1, hr S⟩ : Set.range f))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : Set.range f ↦ z.1) h))

private def columns_signed_mul_equiv (T : Signed d) : Signed d ≃ Signed d where
  toFun S := ⟨T.1 * S.1, columns_signed_mul T.2 S.2⟩
  invFun S := ⟨T.1.transpose * S.1, columns_signed_mul T.2.transpose S.2⟩
  left_inv S := Subtype.ext (by
    change T.1.transpose * (T.1 * S.1) = S.1
    rw [← Matrix.mul_assoc, show T.1.transpose * T.1 = 1 from T.2.transpose_mul_self,
      Matrix.one_mul])
  right_inv S := Subtype.ext (by
    change T.1 * (T.1.transpose * S.1) = S.1
    rw [← Matrix.mul_assoc, show T.1 * T.1.transpose = 1 from T.2.mul_transpose_self,
      Matrix.one_mul])

private theorem columns_signed_orthogonal (S : Signed d) :
    S.1 ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ _).2 S.2.mul_transpose_self

private theorem columns_signed_sum_outer [NeZero d] [Fintype (Signed d)]
    (e : Vec d) (he : vecNorm e = 1) :
    (∑ S : Signed d, Matrix.vecMulVec (S.1.mulVec e) (S.1.mulVec e)) =
      ((Fintype.card (Signed d) : ℝ) / d) • (1 : Mat d) := by
  classical
  let F (v : Vec d) := Matrix.vecMulVec v v
  let A : Mat d := ∑ S : Signed d, F (S.1.mulVec e)
  have hc (T : Signed d) : T.1 * A * T.1.transpose = A := by
    dsimp only [A]
    rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [← (columns_signed_mul_equiv T).sum_comp (fun S ↦ F (S.1.mulVec e))]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change T.1 * F (S.1.mulVec e) * T.1.transpose = F ((T.1 * S.1).mulVec e)
    simp only [F, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, Matrix.mulVec_mulVec]
  obtain ⟨a, ha⟩ := isScalarMatrix_of_isSignFlipInvariant_of_isSwapInvariant
      (A := A) (fun i ↦ by
        simpa only [signFlipMatrix, Matrix.diagonal_transpose] using
          hc ⟨signFlipMatrix i, isSignedPermutationMatrix_signFlipMatrix i⟩)
      (fun i j ↦ by
        simpa only [Matrix.transpose_swap] using
          hc ⟨Matrix.swap ℝ i j, isSignedPermutationMatrix_swap i j⟩)
  have ht (S : Signed d) : Matrix.trace (F (S.1.mulVec e)) = 1 := by
    rw [show Matrix.trace (F (S.1.mulVec e)) = vecNormSq (S.1.mulVec e) by
      simp only [F, Matrix.trace_vecMulVec, vecNormSq, vecDot, dotProduct]]
    rw [← vecNorm_sq_eq_vecNormSq, show vecNorm (S.1.mulVec e) = 1 from
      (vecNorm_matVecMul_orthogonal (columns_signed_orthogonal S) e).trans he, one_pow]
  have htrace : Matrix.trace A = (Fintype.card (Signed d) : ℝ) := by
    simp [A, Matrix.trace_sum, ht]
  rw [ha, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htrace
  have ha' : a = (Fintype.card (Signed d) : ℝ) / d :=
    (eq_div_iff (by exact_mod_cast NeZero.ne d)).2 htrace
  exact ha.trans (congrArg (fun r : ℝ ↦ r • (1 : Mat d)) ha')

/-- The sum of `|B S e|²` over signed permutations `S` is the Frobenius square of `B`
times `|Signed d| / d`, for a unit vector `e`. -/
theorem columns_orbit_sq [NeZero d] [Fintype (Signed d)]
    (B : Mat d) (e : Vec d) (he : vecNorm e = 1) :
    ∑ S : Signed d, vecNormSq (B.mulVec (S.1.mulVec e)) =
      (Fintype.card (Signed d) : ℝ) / d * matrixFrobeniusNormSq B := by
  classical
  have ht (x : Vec d) : Matrix.trace (B * Matrix.vecMulVec x x * B.transpose) =
      vecNormSq (B.mulVec x) := by
    simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, Matrix.trace_vecMulVec, vecNormSq, vecDot, dotProduct]
  simp_rw [← ht]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    columns_signed_sum_outer e he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    matrixFrobeniusNormSq, pow_two]

private theorem columns_orbit_power [NeZero d] [Fintype (Signed d)] [Nonempty (Signed d)]
    (B : Mat d) (e : Vec d) (he : vecNorm e = 1) {p : ℝ} (hp : 2 ≤ p) :
    (d : ℝ) ^ (-p / 2) * matrixFrobeniusNorm B ^ p ≤
      (Fintype.card (Signed d) : ℝ)⁻¹ *
        ∑ S : Signed d, vecNorm (B.mulVec (S.1.mulVec e)) ^ p := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hcard : (0 : ℝ) < Fintype.card (Signed d) := by exact_mod_cast Fintype.card_pos
  let w : ℝ := (Fintype.card (Signed d) : ℝ)⁻¹
  have hw : ∑ _S : Signed d, w = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w] using
      mul_inv_cancel₀ hcard.ne'
  have hj := (convexOn_rpow (p := p / 2) (by linarith)).map_sum_le
    (t := (Finset.univ : Finset (Signed d))) (w := fun _ ↦ w)
    (p := fun S ↦ vecNormSq (B.mulVec (S.1.mulVec e)))
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw
    (fun S _ ↦ show 0 ≤ vecNormSq (B.mulVec (S.1.mulVec e)) from vecNormSq_nonneg _)
  have hs : ∑ S : Signed d, w • vecNormSq (B.mulVec (S.1.mulVec e)) =
      (d : ℝ)⁻¹ * matrixFrobeniusNormSq B := by
    simp only [smul_eq_mul, ← Finset.mul_sum, columns_orbit_sq B e he, w]
    field_simp
  have hpow (x : Vec d) : vecNormSq x ^ (p / 2) = vecNorm x ^ p := by
    rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg x)]
    ring_nf
  rw [hs] at hj
  simp_rw [hpow, smul_eq_mul, ← Finset.mul_sum] at hj
  rw [Real.mul_rpow (inv_nonneg.mpr hd.le) (matrixFrobeniusNormSq_nonneg B),
    Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at hj
  convert hj using 1
  · rw [matrixFrobeniusNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul (matrixFrobeniusNormSq_nonneg B)]
    ring_nf

/-- The order-`p` average of the signed-permutation orbit dominates the Frobenius
moment divided by the dimension at orders between one and two. -/
theorem columns_orbit_power_le_two [NeZero d] [Fintype (Signed d)] [Nonempty (Signed d)]
    (B : Mat d) (e : Vec d) (he : vecNorm e = 1) {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    (d : ℝ)⁻¹ * matrixFrobeniusNorm B ^ p ≤
      (Fintype.card (Signed d) : ℝ)⁻¹ *
        ∑ S : Signed d, vecNorm (B.mulVec (S.1.mulVec e)) ^ p := by
  classical
  have hcard : (0 : ℝ) < Fintype.card (Signed d) := by exact_mod_cast Fintype.card_pos
  have hf : 0 ≤ matrixFrobeniusNorm B := Real.sqrt_nonneg _
  by_cases hf₀ : matrixFrobeniusNorm B = 0
  · rw [hf₀, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
    exact mul_nonneg (inv_nonneg.mpr hcard.le)
      (Finset.sum_nonneg fun S _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) p)
  have hfpos := hf.lt_of_ne (Ne.symm hf₀)
  have hfsq : matrixFrobeniusNorm B ^ 2 = matrixFrobeniusNormSq B :=
    Real.sq_sqrt (matrixFrobeniusNormSq_nonneg B)
  have horbit (S : Signed d) :
      matrixFrobeniusNorm B ^ (p - 2) * vecNormSq (B.mulVec (S.1.mulVec e)) ≤
        vecNorm (B.mulVec (S.1.mulVec e)) ^ p := by
    let x := vecNorm (B.mulVec (S.1.mulVec e))
    have hx : 0 ≤ x := vecNorm_nonneg _
    have hxe : vecNorm (S.1.mulVec e) = 1 :=
      (vecNorm_matVecMul_orthogonal (columns_signed_orthogonal S) e).trans he
    have hsq := vecNormSq_matVecMul_le_matrixFrobeniusNormSq_mul_vecNormSq B (S.1.mulVec e)
    rw [← vecNorm_sq_eq_vecNormSq (S.1.mulVec e), hxe, one_pow, mul_one,
      ← vecNorm_sq_eq_vecNormSq, ← hfsq] at hsq
    have hxf : x ≤ matrixFrobeniusNorm B := (sq_le_sq₀ hx hf).mp hsq
    rw [← vecNorm_sq_eq_vecNormSq]
    change matrixFrobeniusNorm B ^ (p - 2) * x ^ 2 ≤ x ^ p
    rcases hx.eq_or_lt with hx₀ | hxpos
    · rw [← hx₀, Real.zero_rpow (by linarith : p ≠ 0), zero_pow (by decide), mul_zero]
    · calc
        _ ≤ x ^ (p - 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hxpos hxf (sub_nonpos.mpr hp₂)) (sq_nonneg x)
        _ = x ^ p := by
          rw [← Real.rpow_two x, ← Real.rpow_add hxpos, sub_add_cancel]
  calc
    _ = (Fintype.card (Signed d) : ℝ)⁻¹ *
        ∑ S : Signed d, matrixFrobeniusNorm B ^ (p - 2) * vecNormSq (B.mulVec (S.1.mulVec e)) := by
      rw [← Finset.mul_sum, columns_orbit_sq B e he, ← hfsq, ← Real.rpow_two (matrixFrobeniusNorm B)]
      rw [show (Fintype.card (Signed d) : ℝ)⁻¹ * (matrixFrobeniusNorm B ^ (p - 2) *
          ((Fintype.card (Signed d) : ℝ) / d * matrixFrobeniusNorm B ^ (2 : ℝ))) =
          (d : ℝ)⁻¹ * (matrixFrobeniusNorm B ^ (p - 2) * matrixFrobeniusNorm B ^ (2 : ℝ)) by
        rw [div_eq_mul_inv]
        calc
          _ = ((Fintype.card (Signed d) : ℝ)⁻¹ * Fintype.card (Signed d)) *
              ((d : ℝ)⁻¹ * (matrixFrobeniusNorm B ^ (p - 2) * matrixFrobeniusNorm B ^ (2 : ℝ))) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hcard.ne', one_mul],
        ← Real.rpow_add hfpos, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ horbit S)
      (inv_nonneg.mpr hcard.le)

private theorem columns_frob_transpose (B : Mat d) :
    matrixFrobeniusNormSq B.transpose = matrixFrobeniusNormSq B := by
  simp only [matrixFrobeniusNormSq, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem columns_signedPerm_moment_bounds_of_orbit (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hm : n + 2 ≤ m) {p : ℝ} (hp : 0 ≤ p)
    (e : Vec d) (he : vecNorm e = 1) (a : ℝ) (ha : 0 ≤ a)
    (hOrbit : ∀ [NeZero d] [Fintype (Signed d)] [Nonempty (Signed d)] (A : Mat d),
      a * matrixFrobeniusNorm A ^ p ≤ (Fintype.card (Signed d) : ℝ)⁻¹ *
        ∑ S : Signed d, vecNorm (A.mulVec (S.1.mulVec e)) ^ p) :
    haveI := neZero_of_model M
    let B (y : cellIndex d n (m - 2)) := cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp)
    let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ matrixFrobeniusNorm (B y ω) ^ p) ∂M.P.toMeasure
    let X := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p) ∂M.P.toMeasure
    let Y := structureFn M e p m n hm
    ENNReal.ofReal a * Z ≤ X ∧ X ≤ Z ∧
      ENNReal.ofReal a * Z ≤ Y ∧ Y ≤ Z := by
  classical
  let := neZero_of_model M
  let : Finite (Signed d) := columns_signed_finite
  let : Fintype (Signed d) := Fintype.ofFinite _
  let : Nonempty (Signed d) :=
    ⟨⟨signFlipMatrix ⟨0, by omega⟩, isSignedPermutationMatrix_signFlipMatrix _⟩⟩
  let I := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  let B (y : I) := cellMatrix M.nu_pos hm (z := 0) (z' := y.1)
    (by simpa only [sub_zero] using y.2)
  let J (f : Mat d → ℝ) := ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f (B y ω)) ∂M.P.toMeasure
  let Z (A : Mat d) := matrixFrobeniusNorm A ^ p
  let w : ℝ := (Fintype.card (Signed d) : ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hB (y : I) : Measurable (B y) := Measurable.of_eval fun i ↦
    Measurable.of_eval fun j ↦ measurable_cellMatrix M.nu_pos hm _ i j
  have havg (f : Mat d → ℝ) (hf : Measurable f) :
      Measurable fun ω ↦ cellAvg I fun y ↦ f (B y ω) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_sum _ fun y _ ↦ hf.comp (hB y)).div_const _
  have havg_le {f g : Mat d → ℝ} (h : ∀ A, f A ≤ g A) (ω : ℤ → ShellField d) :
      (cellAvg I fun y ↦ f (B y ω)) ≤ cellAvg I fun y ↦ g (B y ω) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ h (B y ω)) (Nat.cast_nonneg _)
  have hZ : Measurable Z := by
    refine (Real.continuous_rpow_const (by linarith : 0 ≤ p)).measurable.comp ?_
    unfold matrixFrobeniusNorm matrixFrobeniusNormSq
    fun_prop
  have hscale (ω : ℤ → ShellField d) :
      ENNReal.ofReal (cellAvg I fun y ↦ a * Z (B y ω)) =
        ENNReal.ofReal a * ENNReal.ofReal (cellAvg I fun y ↦ Z (B y ω)) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype, ← Finset.mul_sum, mul_div_assoc,
      ENNReal.ofReal_mul ha]
  have hcompare (tr : Bool) :
      let T (A : Mat d) := if tr then A.transpose else A
      let f (A : Mat d) := vecNorm (matVecMul (T A) e) ^ p
      ENNReal.ofReal a * J Z ≤ J f ∧ J f ≤ J Z := by
    dsimp only
    let T (A : Mat d) := if tr then A.transpose else A
    let f (A : Mat d) := vecNorm (matVecMul (T A) e) ^ p
    change ENNReal.ofReal a * J Z ≤ J f ∧ J f ≤ J Z
    let g (S : Signed d) (A : Mat d) := vecNorm ((T A).mulVec (S.1.mulVec e)) ^ p
    have hdir (x : Vec d) : Measurable fun A : Mat d ↦ vecNorm ((T A).mulVec x) ^ p := by
      refine (Real.continuous_rpow_const (by linarith : 0 ≤ p)).measurable.comp
        (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.measurable.comp ?_)
      cases tr <;> simp only [T, Bool.false_eq_true, reduceIte, ite_true] <;> fun_prop
    have hg (S : Signed d) : Measurable (g S) := hdir (S.1.mulVec e)
    have hf : Measurable f := hdir e
    have hinv (S : Signed d) : J (g S) = J f := by
      have hconj (A : Mat d) : f (S.1.transpose * A * S.1) = g S A := by
        have hmat : T (S.1.transpose * A * S.1) = S.1.transpose * T A * S.1 := by
          cases tr <;> simp [T, Matrix.transpose_mul, Matrix.mul_assoc]
        change vecNorm ((T (S.1.transpose * A * S.1)).mulVec e) ^ p = _
        rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact congrArg (· ^ p) (vecNorm_matVecMul_orthogonal
          (orthogonal_transpose_mem (columns_signed_orthogonal S)) _)
      have h := columns_signedPerm_lintegral hd hcstar M hM hRot hm S.2 hf
      simp_rw [hconj] at h
      exact h
    have hfrob (A : Mat d) : matrixFrobeniusNormSq (T A) = matrixFrobeniusNormSq A := by
      cases tr
      · rfl
      · exact columns_frob_transpose A
    have hupper (A : Mat d) : f A ≤ Z A := by
      have hs := vecNormSq_matVecMul_le_matrixFrobeniusNormSq_mul_vecNormSq (T A) e
      rw [← vecNorm_sq_eq_vecNormSq e, he, one_pow, mul_one, hfrob,
        ← vecNorm_sq_eq_vecNormSq] at hs
      exact Real.rpow_le_rpow (vecNorm_nonneg _) ((sq_le_sq₀ (vecNorm_nonneg _)
        (Real.sqrt_nonneg _)).mp (hs.trans_eq (Real.sq_sqrt (matrixFrobeniusNormSq_nonneg A)).symm))
        (by linarith)
    have hlower (A : Mat d) : a * Z A ≤ w * ∑ S, g S A := by
      simpa only [Z, w, g, matrixFrobeniusNorm, hfrob] using hOrbit (T A)
    have hnonneg (S : Signed d) (ω : ℤ → ShellField d) :
        0 ≤ cellAvg I (fun y ↦ g S (B y ω)) := by
      simp only [cellAvg, finsum_eq_sum_of_fintype]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
        (Nat.cast_nonneg _)
    have hmerge (ω : ℤ → ShellField d) :
        ENNReal.ofReal (cellAvg I fun y ↦ w * ∑ S, g S (B y ω)) =
        ENNReal.ofReal w * ∑ S, ENNReal.ofReal (cellAvg I fun y ↦ g S (B y ω)) := by
      have hs : (cellAvg I fun y ↦ w * ∑ S, g S (B y ω)) =
          w * ∑ S, cellAvg I fun y ↦ g S (B y ω) := by
        simp only [cellAvg, finsum_eq_sum_of_fintype, ← Finset.mul_sum, mul_div_assoc]
        congr 1
        rw [Finset.sum_comm]
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [hs, ENNReal.ofReal_mul hw.le, ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hnonneg S ω]
    refine ⟨?_, lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (havg_le hupper ω)⟩
    calc
      ENNReal.ofReal a * J Z =
          ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ a * Z (B y ω)) ∂M.P.toMeasure := by
        simp_rw [hscale]
        exact (lintegral_const_mul _ (havg Z hZ).ennreal_ofReal).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ w * ∑ S, g S (B y ω)) ∂M.P.toMeasure :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (havg_le hlower ω)
      _ = J f := by
        simp_rw [hmerge]
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun S _ ↦
          (havg (g S) (hg S)).ennreal_ofReal)]
        rw [lintegral_finsetSum _ (fun S _ ↦ (havg (g S) (hg S)).ennreal_ofReal)]
        change ENNReal.ofReal w * (∑ S, J (g S)) = J f
        simp_rw [hinv]
        have hcard : (0 : ℝ) < Fintype.card (Signed d) := by exact_mod_cast Fintype.card_pos
        have hcard' : (Fintype.card (Signed d) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (Signed d) ≠ 0)
        simp only [w, ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hcard'
          (ENNReal.natCast_ne_top _), one_mul]
  exact ⟨(hcompare false).1, (hcompare false).2, (hcompare true).1, (hcompare true).2⟩

/-- Lemma 6.1(3), directional comparison. Both directional moments belong to
`[d⁻ᵖᐟ² Zₚ, Zₚ]`, where `Zₚ` is the averaged Frobenius moment. -/
theorem columns_signedPerm_moment_bounds (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hm : n + 2 ≤ m) {p : ℝ} (hp : 2 ≤ p)
    (e : Vec d) (he : vecNorm e = 1) :
    haveI := neZero_of_model M
    let B (y : cellIndex d n (m - 2)) := cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp)
    let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ matrixFrobeniusNorm (B y ω) ^ p) ∂M.P.toMeasure
    let X := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p) ∂M.P.toMeasure
    let Y := structureFn M e p m n hm
    ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * Z ≤ X ∧ X ≤ Z ∧
      ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * Z ≤ Y ∧ Y ≤ Z :=
  columns_signedPerm_moment_bounds_of_orbit hd hcstar M hM hRot hm (by linarith) e he _
    (Real.rpow_nonneg (Nat.cast_nonneg d) _) (fun A ↦ columns_orbit_power A e he hp)

/-- The row and column moments at orders between one and two both belong to
`[Zₚ / d, Zₚ]`, where `Zₚ` is the averaged Frobenius moment. -/
theorem columns_signedPerm_moment_bounds_le_two (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hm : n + 2 ≤ m) {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (e : Vec d) (he : vecNorm e = 1) :
    haveI := neZero_of_model M
    let B (y : cellIndex d n (m - 2)) := cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp)
    let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ matrixFrobeniusNorm (B y ω) ^ p) ∂M.P.toMeasure
    let X := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p) ∂M.P.toMeasure
    let Y := structureFn M e p m n hm
    ENNReal.ofReal ((d : ℝ)⁻¹) * Z ≤ X ∧ X ≤ Z ∧
      ENNReal.ofReal ((d : ℝ)⁻¹) * Z ≤ Y ∧ Y ≤ Z :=
  columns_signedPerm_moment_bounds_of_orbit hd hcstar M hM hRot hm (by linarith) e he _
    (inv_nonneg.mpr (Nat.cast_nonneg d)) (fun A ↦ columns_orbit_power_le_two A e he hp hp₂)

end

end IntermittentField
