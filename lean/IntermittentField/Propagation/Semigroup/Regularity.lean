module

public import IntermittentField.Propagation.Semigroup.Norm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MatrixChaos.Frozen.integral_frobNorm_rpow_brownianSL_le
import MatrixChaos.Frozen.det_brownianSL
import MatrixChaos.Frozen.exists_isContinuousVersion_brownianSL
import MatrixChaos.Lengths.Gen.VolumeBounds
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Weighted regularity of Brownian propagation -/

public section

open MeasureTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

private theorem pgsemi_integral_derivatives {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → E → ℝ} {k : ℕ} (hF : ∀ ω, ContDiff ℝ k (F ω))
    {M : ℕ → Ω → ℝ} (hM : ∀ l ≤ k, Integrable (M l) μ)
    (hm : ∀ l ≤ k, ∀ x, AEStronglyMeasurable (fun ω ↦ iteratedFDeriv ℝ l (F ω) x) μ)
    (hbound : ∀ l ≤ k, ∀ ω x, ‖iteratedFDeriv ℝ l (F ω) x‖ ≤ M l ω) :
    ContDiff ℝ k (fun x ↦ ∫ ω, F ω x ∂μ) ∧
      ∀ l ≤ k, ∀ x, iteratedFDeriv ℝ l (fun x ↦ ∫ ω, F ω x ∂μ) x =
        ∫ ω, iteratedFDeriv ℝ l (F ω) x ∂μ := by
  let D (l : ℕ) (x : E) (ω : Ω) := iteratedFDeriv ℝ l (F ω) x
  have hi (l : ℕ) (hl : l ≤ k) (x : E) : Integrable (D l x) μ :=
    (hM l hl).mono' (hm l hl x) (Filter.Eventually.of_forall fun ω ↦ hbound l hl ω x)
  have hd (l : ℕ) (hl : l + 1 ≤ k) (x : E) :
      HasFDerivAt (fun x ↦ ∫ ω, D l x ω ∂μ)
        (∫ ω, fderiv ℝ (iteratedFDeriv ℝ l (F ω)) x ∂μ) x := by
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l + 1) ↦ E) ℝ
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ) (bound := M (l + 1))
      (F := fun x ω ↦ D l x ω)
      (F' := fun x ω ↦ fderiv ℝ (iteratedFDeriv ℝ l (F ω)) x)
      Filter.univ_mem (Filter.Eventually.of_forall (hm l (by omega))) (hi l (by omega) x) ?_
      (Filter.Eventually.of_forall fun ω y _ ↦ ?_) (hM _ hl)
      (Filter.Eventually.of_forall fun ω y _ ↦ ?_)
    · simp only [fderiv_iteratedFDeriv, Function.comp_apply]
      exact curry.continuous.comp_aestronglyMeasurable (hm _ hl x)
    · rw [norm_fderiv_iteratedFDeriv]
      exact hbound _ hl ω y
    · exact ((hF ω).differentiable_iteratedFDeriv (by exact_mod_cast (show l < k by omega)) y).hasFDerivAt
  have he (l : ℕ) (hl : l ≤ k) (x : E) :
      iteratedFDeriv ℝ l (fun y ↦ ∫ ω, F ω y ∂μ) x = ∫ ω, D l x ω ∂μ := by
    induction l generalizing x with
    | zero =>
      ext H
      rw [ContinuousMultilinearMap.integral_apply (hi 0 hl x), iteratedFDeriv_zero_apply]
      simp only [D, iteratedFDeriv_zero_apply]
    | succ l ih =>
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l + 1) ↦ E) ℝ
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        show iteratedFDeriv ℝ l (fun y ↦ ∫ ω, F ω y ∂μ) = (fun y ↦ ∫ ω, D l y ω ∂μ) from
          funext (ih (by omega)), (hd l hl x).fderiv]
      simp only [fderiv_iteratedFDeriv, Function.comp_apply]
      change curry.symm (∫ ω, curry (D (l + 1) x ω) ∂μ) = _
      have hcomm := ContinuousLinearEquiv.integral_comp_comm (μ := μ)
        (𝕜 := ℝ) (E := ContinuousMultilinearMap ℝ (fun _ : Fin (l + 1) ↦ E) ℝ)
        (F := E →L[ℝ] E [×l]→L[ℝ] ℝ) curry.toContinuousLinearEquiv
        (fun ω ↦ D (l + 1) x ω)
      change (∫ ω, curry (D (l + 1) x ω) ∂μ) = curry (∫ ω, D (l + 1) x ω ∂μ) at hcomm
      rw [hcomm]
      exact curry.symm_apply_apply _
  refine ⟨contDiff_iff_continuous_differentiable.2 ⟨?_, ?_⟩, he⟩
  · intro l hl
    have hl' : l ≤ k := by exact_mod_cast hl
    simp_rw [he l hl']
    exact continuous_of_dominated (hm l hl') (fun x ↦ Filter.Eventually.of_forall fun ω ↦
      hbound l hl' ω x) (hM l hl')
      (Filter.Eventually.of_forall fun ω ↦ (hF ω).continuous_iteratedFDeriv (by exact_mod_cast hl'))
  · intro l hl x
    have hl' : l + 1 ≤ k := by
      have : l < k := by exact_mod_cast hl
      omega
    simp_rw [he l (by omega)]
    exact (hd l hl' x).differentiableAt

private noncomputable def pgsemi_right {d N r : ℕ} (A : Fin N → Mat d) :
    (Fin N → Fin r → Mat d) →L[ℝ] (Fin N → Fin r → Mat d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V i j ↦ V i j * A i
      map_add' := fun V W ↦ funext fun i ↦ funext fun j ↦ Matrix.add_mul (V i j) (W i j) (A i)
      map_smul' := fun c V ↦ funext fun i ↦ funext fun j ↦ Matrix.smul_mul c (V i j) (A i) }

private theorem pgsemi_right_apply {d N r : ℕ} (A : Fin N → Mat d) (V : Fin N → Fin r → Mat d) :
    pgsemi_right A V = fun i j ↦ V i j * A i := rfl

private theorem pgsemi_continuous_right {d N r : ℕ} :
    Continuous (pgsemi_right (d := d) (N := N) (r := r)) := by
  let L : (Fin N → Mat d) →ₗ[ℝ] ((Fin N → Fin r → Mat d) →L[ℝ] (Fin N → Fin r → Mat d)) :=
    { toFun := pgsemi_right
      map_add' := by
        intro A B
        ext V i j : 3
        change V i j * (A i + B i) = V i j * A i + V i j * B i
        exact Matrix.mul_add _ _ _
      map_smul' := by
        intro c A
        ext V i j : 3
        change V i j * (c • A i) = c • (V i j * A i)
        exact Matrix.mul_smul _ _ _ }
  exact L.continuous_of_finiteDimensional

private theorem pgsemi_frob_right_le {d N r : ℕ} (V : Fin N → Fin r → Mat d) (A : Fin N → Mat d)
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) :
    pgsemiFrob (pgsemi_right A V) ≤ pgsemiFrob V * K := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (mul_nonneg (pgsemi_frob_nonneg _) hK)
  rw [pgsemi_frob_sq, mul_pow, pgsemi_frob_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [pgsemi_right_apply, ← mul_pow]
  exact pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _)
    ((MatrixChaos.frobNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hA i) (MatrixChaos.frobNorm_nonneg _))) 2

/-- Copywise right multiplication increases tuple Frobenius length by at most the
common bound on the matrix Frobenius lengths. -/
theorem pgsemi_frob_mul_right_le {d N r : ℕ} (V : Fin N → Fin r → Mat d) (A : Fin N → Mat d)
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) :
    pgsemiFrob (fun i j ↦ V i j * A i) ≤ pgsemiFrob V * K := by
  simpa only [pgsemi_right_apply] using pgsemi_frob_right_le V A hK hA

private theorem pgsemi_moment {d N : ℕ} (hd : 2 ≤ d) (hN : N ≤ 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    {u T : ℝ≥0} (hu : u ≤ T) {q : ℕ} (hq : 2 ≤ q) :
    let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
    let K (ω : Fin N → Ω) := 1 + ∑ i, MatrixChaos.frobNorm (MatrixChaos.brownianSL hG u (ω i))
    Integrable (fun ω ↦ K ω ^ q) μ ∧
      ∫ ω, K ω ^ q ∂μ ≤ 3 ^ q *
        (1 + 2 * ((d : ℝ) ^ ((q : ℝ) / 2) * Real.exp ((q : ℝ) * (q - 1) * T / 2))) := by
  intro μ K
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let F (i : Fin N) (ω : Fin N → Ω) :=
    MatrixChaos.frobNorm (MatrixChaos.brownianSL hG u (ω i))
  let C := (d : ℝ) ^ ((q : ℝ) / 2) * Real.exp ((q : ℝ) * (q - 1) * T / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hbase := MatrixChaos.integral_frobNorm_rpow_brownianSL_le hd hG hq' u
  simp only [Real.rpow_natCast] at hbase
  have hmeas : Measurable (fun ω ↦ MatrixChaos.frobNorm (MatrixChaos.brownianSL hG u ω) ^ q) := by
    have hc : Continuous (fun A : Mat d ↦ MatrixChaos.frobNorm A ^ q) := by
      simpa only [Real.rpow_natCast] using
        (MatrixChaos.continuous_frobNorm_rpow (q := (q : ℝ)) (Nat.cast_nonneg _))
    exact hc.measurable.comp (MatrixChaos.brownianSL hG u).measurable
  have hF (i : Fin N) : Integrable (fun ω ↦ F i ω ^ q) μ :=
    (measurePreserving_eval (μ := fun _ : Fin N ↦ P) i).integrable_comp_of_integrable hbase.1
  have hE (i : Fin N) : (∫ ω, F i ω ^ q ∂μ) ≤ C := by
    change (∫ ω, (fun x ↦ MatrixChaos.frobNorm (MatrixChaos.brownianSL hG u x) ^ q) (ω i) ∂μ) ≤ C
    have hmap := integral_map (measurePreserving_eval (μ := fun _ : Fin N ↦ P) i).aemeasurable
      hmeas.aestronglyMeasurable
    rw [(measurePreserving_eval (μ := fun _ : Fin N ↦ P) i).map_eq] at hmap
    rw [← hmap]
    refine hbase.2.trans ?_
    dsimp [C]
    gcongr
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hq'])
  let B (ω : Fin N → Ω) := 3 ^ q * (1 + ∑ i, F i ω ^ q)
  have hB : Integrable B μ :=
    ((integrable_const 1).add (integrable_finsetSum _ fun i _ ↦ hF i)).const_mul _
  have hle (ω : Fin N → Ω) : K ω ^ q ≤ B ω := by
    let Y : Fin (N + 1) → ℝ := Fin.cons 1 fun i ↦ F i ω
    have hY (i : Fin (N + 1)) : 0 ≤ Y i :=
      Fin.cases zero_le_one (fun j ↦ MatrixChaos.frobNorm_nonneg _) i
    have hs := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := Y) (fun i _ ↦ hY i) (q - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Finset.card_univ, Fintype.card_fin] at hs
    simp only [Fin.sum_univ_succ, Y, Fin.cons_zero, Fin.cons_succ, one_pow, Nat.cast_add, Nat.cast_one] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg zero_le_one
      (Finset.sum_nonneg fun i _ ↦ pow_nonneg (MatrixChaos.frobNorm_nonneg _) _)))
    calc
      ((N : ℝ) + 1) ^ (q - 1) ≤ 3 ^ (q - 1) := by
        have hN' : (N : ℝ) ≤ 2 := by exact_mod_cast hN
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 3 ^ q := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hKm : Measurable K := by
    have hnorm : Measurable (MatrixChaos.frobNorm (d := d)) := by
      simpa only [Real.rpow_one] using (MatrixChaos.continuous_frobNorm_rpow (q := 1) zero_le_one).measurable
    exact measurable_const.add (Finset.measurable_sum _ fun i _ ↦
      hnorm.comp ((MatrixChaos.brownianSL hG u).measurable.comp (measurable_pi_apply i)))
  have hK0 (ω) : 0 ≤ K ω := zero_le_one.trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ MatrixChaos.frobNorm_nonneg _))
  have hi : Integrable (fun ω ↦ K ω ^ q) μ :=
    hB.mono' (hKm.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hK0 ω) _)]; exact hle ω)
  refine ⟨hi, (integral_mono hi hB hle).trans ?_⟩
  simp only [B, integral_const_mul, integral_add (integrable_const _)
    (integrable_finsetSum _ fun i _ ↦ hF i), integral_finsetSum _ fun i _ ↦ hF i,
    integral_const, probReal_univ, one_smul]
  apply mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  calc
    _ ≤ ∑ _i : Fin N, C := Finset.sum_le_sum fun i _ ↦ hE i
    _ ≤ 2 * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hC

private theorem pgsemi_frob_le_norm {d N r : ℕ} (V : Fin N → Fin r → Mat d) :
    pgsemiFrob V ≤ (1 + (N : ℝ) * r * d * d) * ‖V‖ := by
  let c : ℝ := (N : ℝ) * r * d * d
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hm : 0 ≤ (1 + c) * ‖V‖ := by positivity
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hm
  rw [pgsemi_frob_sq]
  simp_rw [MatrixChaos.frobNorm_sq_eq_sum_entries]
  calc
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin r, ∑ _a : Fin d, ∑ _b : Fin d, ‖V‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      have h := (Matrix.norm_le_iff (norm_nonneg (V i j))).1 le_rfl a b
      rw [Real.norm_eq_abs] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.trans
        ((norm_le_pi_norm (V i) j).trans (norm_le_pi_norm V i))) 2
    _ = c * ‖V‖ ^ 2 := by
      simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ((1 + c) * ‖V‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hc, sq_nonneg c]) (sq_nonneg _)

private theorem pgsemi_derivative_norm_le {d N r : ℕ} {f : (Fin N → Fin r → Mat d) → ℝ}
    (hf : ContDiff ℝ 4 f) (hn : pgsemiNorm f ≠ ∞) {l : ℕ} (hl : l ≤ 4) (V : Fin N → Fin r → Mat d)
    (A : Fin N → Mat d) {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) :
    ‖iteratedFDeriv ℝ l (f ∘ pgsemi_right A) V‖ ≤
      (pgsemiNorm f).toReal * ((1 + (N : ℝ) * r * d * d) * K) ^ l := by
  let c : ℝ := 1 + (N : ℝ) * r * d * d
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (mul_nonneg hc hK) _)) fun H ↦ ?_
  have hcomp : iteratedFDeriv ℝ l (f ∘ pgsemi_right A) V =
      (iteratedFDeriv ℝ l f (pgsemi_right A V)).compContinuousLinearMap (fun _ ↦ pgsemi_right A) :=
    (pgsemi_right A).iteratedFDeriv_comp_right hf V (i := l) (by exact_mod_cast hl)
  rw [hcomp]
  change ‖iteratedFDeriv ℝ l f (pgsemi_right A V) (fun i ↦ pgsemi_right A (H i))‖ ≤ _
  rw [Real.norm_eq_abs]
  have h := pgsemi_weighted_eval_le hn hl (pgsemi_right A V) (fun i ↦ pgsemi_right A (H i))
  have hV : 1 ≤ (1 + pgsemiFrob (pgsemi_right A V)) ^ l :=
    one_le_pow₀ (le_add_of_nonneg_right (pgsemi_frob_nonneg _))
  calc
    _ ≤ _ := (le_mul_of_one_le_left (abs_nonneg _) hV).trans h
    _ ≤ (pgsemiNorm f).toReal * ∏ i, (c * K) * ‖H i‖ := by
      apply mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pgsemi_frob_nonneg _) ?_)
        ENNReal.toReal_nonneg
      intro i _
      rw [mul_right_comm c K]
      exact (pgsemi_frob_right_le _ _ hK hA).trans
        (mul_le_mul_of_nonneg_right (pgsemi_frob_le_norm _) hK)
    _ = _ := by
      change _ = (pgsemiNorm f).toReal * (c * K) ^ l * ∏ i, ‖H i‖
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]

private theorem pgsemi_continuous_iterated_right {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {L : X → E →L[ℝ] E}
    (hL : Continuous L) {f : E → ℝ} (hf : ContDiff ℝ 4 f) {l : ℕ} (hl : l ≤ 4) (x : E) :
    Continuous (fun a ↦ iteratedFDeriv ℝ l (f ∘ L a) x) := by
  simp_rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf x (by exact_mod_cast hl)]
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin l ↦ E) (fun _ : Fin l ↦ E) ℝ
  change Continuous (fun a ↦ C (fun _ ↦ L a) (iteratedFDeriv ℝ l f (L a x)))
  exact (C.cont.comp (continuous_pi fun _ ↦ hL)).clm_apply
    ((hf.continuous_iteratedFDeriv (by exact_mod_cast hl)).comp (hL.clm_apply continuous_const))

private theorem pgsemi_inverse_weight_le {d N r : ℕ} (V : Fin N → Fin r → Mat d)
    (A : Fin N → Mat d) (hdet : ∀ i, (A i).det = 1) {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) :
    1 + pgsemiFrob V ≤ (1 + pgsemiFrob (pgsemi_right A V)) *
      ((1 + d * (Nat.factorial (d - 1) : ℝ)) * K ^ (d - 1)) := by
  let c : ℝ := d * (Nat.factorial (d - 1) : ℝ)
  let B : ℝ := (1 + c) * K ^ (d - 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK)
  have hInv (i : Fin N) : MatrixChaos.frobNorm (A i)⁻¹ ≤ B := by
    have h := MatrixChaos.Lengths.frobNorm_inv_le_of_det (A i)
    rw [hdet i, abs_one, inv_one, one_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _) (hA i) _) hc).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (zero_le_one.trans hK) _)
  have hInvV : pgsemi_right (fun i ↦ (A i)⁻¹) (pgsemi_right A V) = V := by
    funext i j
    simp only [pgsemi_right_apply]
    exact Matrix.mul_nonsing_inv_cancel_right (A i) _ (hdet i ▸ isUnit_one)
  have hlen := pgsemi_frob_right_le (pgsemi_right A V) (fun i ↦ (A i)⁻¹)
    (zero_le_one.trans hB) hInv
  rw [hInvV] at hlen
  change _ ≤ (1 + pgsemiFrob (pgsemi_right A V)) * B
  rw [add_mul, one_mul]
  exact add_le_add hB hlen

private theorem pgsemi_weighted_right_le {d N r : ℕ} (hd : 2 ≤ d) {f : (Fin N → Fin r → Mat d) → ℝ}
    (hf : ContDiff ℝ 4 f) (hn : pgsemiNorm f ≠ ∞) {l : ℕ} (hl : l ≤ 4) (V : Fin N → Fin r → Mat d)
    (H : Fin l → Fin N → Fin r → Mat d) (hH : ∀ i, pgsemiFrob (H i) ≤ 1)
    (A : Fin N → Mat d) (hdet : ∀ i, (A i).det = 1) {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) :
    (1 + pgsemiFrob V) ^ l * |iteratedFDeriv ℝ l (f ∘ pgsemi_right A) V H| ≤
      (pgsemiNorm f).toReal * (1 + d * (Nat.factorial (d - 1) : ℝ)) ^ (4 : ℕ) * K ^ (4 * d) := by
  let c : ℝ := 1 + d * (Nat.factorial (d - 1) : ℝ)
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hK0 := zero_le_one.trans hK
  have hcomp : iteratedFDeriv ℝ l (f ∘ pgsemi_right A) V =
      (iteratedFDeriv ℝ l f (pgsemi_right A V)).compContinuousLinearMap (fun _ ↦ pgsemi_right A) :=
    (pgsemi_right A).iteratedFDeriv_comp_right hf V (i := l) (by exact_mod_cast hl)
  rw [hcomp]
  let V' := pgsemi_right A V
  let H' := fun i ↦ pgsemi_right A (H i)
  let y := |iteratedFDeriv ℝ l f V' H'|
  change (1 + pgsemiFrob V) ^ l * y ≤ _
  have hunit (i : Fin l) : pgsemiFrob (H' i) ≤ K :=
    (pgsemi_frob_right_le _ _ hK0 hA).trans (mul_le_of_le_one_left hK0 (hH i))
  have hprod : ∏ i, pgsemiFrob (H' i) ≤ K ^ l := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ pgsemi_frob_nonneg (H' i)) (fun i _ ↦ hunit i)
  calc
    _ ≤ ((1 + pgsemiFrob V') * (c * K ^ (d - 1))) ^ l * y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (by linarith only [pgsemi_frob_nonneg V]) (pgsemi_inverse_weight_le V A hdet hK hA) _) (abs_nonneg _)
    _ = (c * K ^ (d - 1)) ^ l * ((1 + pgsemiFrob V') ^ l * y) := by rw [mul_pow]; ring
    _ ≤ (c * K ^ (d - 1)) ^ l * ((pgsemiNorm f).toReal * K ^ l) :=
      mul_le_mul_of_nonneg_left ((pgsemi_weighted_eval_le hn hl V' H').trans
        (mul_le_mul_of_nonneg_left hprod ENNReal.toReal_nonneg)) (by positivity)
    _ = (pgsemiNorm f).toReal * c ^ l * K ^ ((d - 1) * l + l) := by
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    _ ≤ _ := by
      have hexp : (d - 1) * l + l ≤ 4 * d := by
        cases d with
        | zero => omega
        | succ d =>
          rw [Nat.add_sub_cancel, ← Nat.succ_mul, mul_comm 4]
          exact Nat.mul_le_mul_left _ hl
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hl) ENNReal.toReal_nonneg)
        (pow_le_pow_right₀ hK hexp) (pow_nonneg hK0 _) (by positivity)

/-- The Brownian semigroup preserves four derivatives and the weighted norm, uniformly on
bounded time intervals. The bound is independent of the number of matrices in each copy. -/
theorem pgsemi_contDiff_norm_le (d : ℕ) (hd : 2 ≤ d) (T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
        (u : ℝ≥0), u ≤ T →
          ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ →
            ContDiff ℝ 4 (pgsemiP hG u f) ∧ pgsemiNorm (pgsemiP hG u f) ≤ ENNReal.ofReal C * pgsemiNorm f := by
  let q : ℕ := 4 * d
  let U : ℝ := 3 ^ q * (1 + 2 * ((d : ℝ) ^ ((q : ℝ) / 2) *
    Real.exp ((q : ℝ) * (q - 1) * T / 2)))
  let c : ℝ := 1 + d * (Nat.factorial (d - 1) : ℝ)
  refine ⟨c ^ 4 * U, by dsimp [c, U]; positivity, ?_⟩
  intro N r hN Ω mΩ P hP G hG u hu f hf hn
  let E := Fin N → Fin r → Mat d
  let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
  let A (ω : Fin N → Ω) (i : Fin N) := MatrixChaos.brownianSL hG u (ω i)
  let K (ω : Fin N → Ω) := 1 + ∑ i, MatrixChaos.frobNorm (A ω i)
  let F (ω : Fin N → Ω) : E → ℝ := f ∘ pgsemi_right (A ω)
  have hK (ω : Fin N → Ω) : 1 ≤ K ω := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ MatrixChaos.frobNorm_nonneg _)
  have hA (ω : Fin N → Ω) (i : Fin N) : MatrixChaos.frobNorm (A ω i) ≤ K ω :=
    (Finset.single_le_sum (fun j _ ↦ MatrixChaos.frobNorm_nonneg (A ω j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hq : 4 ≤ q := by dsimp [q]; omega
  obtain ⟨hKi, hKe⟩ := pgsemi_moment (N := N) hd hN hG hu (q := q) (by omega)
  change Integrable (fun ω ↦ K ω ^ q) μ at hKi
  change (∫ ω, K ω ^ q ∂μ) ≤ U at hKe
  let b : ℝ := 1 + (N : ℝ) * r * d * d
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  let M (_ : ℕ) (ω : Fin N → Ω) := (pgsemiNorm f).toReal * b ^ 4 * K ω ^ q
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : OpensMeasurableSpace (Fin N → Mat d) :=
    inferInstanceAs (OpensMeasurableSpace (Fin N → Fin d → Fin d → ℝ))
  let : TopologicalSpace.PseudoMetrizableSpace (Fin N → Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin N → Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Fin N → Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin d → Fin d → ℝ))
  have hmA : Measurable A := measurable_pi_iff.mpr fun i ↦
    (MatrixChaos.brownianSL hG u).measurable.comp (measurable_pi_apply i)
  have hm (l : ℕ) (hl : l ≤ 4) (x : E) :
      AEStronglyMeasurable (fun ω ↦ iteratedFDeriv ℝ l (F ω) x) μ :=
    (pgsemi_continuous_iterated_right (pgsemi_continuous_right (d := d) (N := N) (r := r))
      hf hl x).comp_aestronglyMeasurable hmA.aestronglyMeasurable
  have hM (l : ℕ) : Integrable (M l) μ := hKi.const_mul _
  have hbound (l : ℕ) (hl : l ≤ 4) (ω : Fin N → Ω) (x : E) :
      ‖iteratedFDeriv ℝ l (F ω) x‖ ≤ M l ω := by
    refine (pgsemi_derivative_norm_le hf hn hl x (A ω) (zero_le_one.trans (hK ω)) (hA ω)).trans ?_
    change (pgsemiNorm f).toReal * (b * K ω) ^ l ≤ _
    rw [mul_pow]
    simp only [M, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_right₀ hb hl) (pow_le_pow_right₀ (hK ω) (hl.trans hq))
        (pow_nonneg (zero_le_one.trans (hK ω)) _) (pow_nonneg (zero_le_one.trans hb) _))
      ENNReal.toReal_nonneg
  have hF (ω : Fin N → Ω) : ContDiff ℝ 4 (F ω) :=
    hf.comp (pgsemi_right (A ω)).contDiff
  obtain ⟨hPdiff, hD⟩ := pgsemi_integral_derivatives (k := 4) hF (fun l _ ↦ hM l) hm hbound
  refine ⟨hPdiff, ?_⟩
  have hdet : ∀ᵐ ω ∂μ, ∀ i, (A ω i).det = 1 := by
    obtain ⟨Y, hY⟩ := MatrixChaos.exists_isContinuousVersion_brownianSL hG
    have hdet₀ : ∀ᵐ ω ∂P, (MatrixChaos.brownianSL hG u ω).det = 1 := by
      filter_upwards [MatrixChaos.det_brownianSL hd hG hY, hY.2.2 u] with ω h₁ h₂
      rw [← h₂]
      exact h₁ u
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin N ↦ P) i).quasiMeasurePreserving.ae hdet₀
  unfold pgsemiNorm
  refine iSup_le fun l ↦ iSup_le fun V ↦ iSup_le fun H ↦ ?_
  have hl : (l : ℕ) ≤ 4 := by omega
  let w := (1 + pgsemiFrob V) ^ (l : ℕ)
  let B := (pgsemiNorm f).toReal * c ^ 4
  have hw : 0 ≤ w := pow_nonneg (by linarith only [pgsemi_frob_nonneg V]) _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hIi : Integrable (fun ω ↦ iteratedFDeriv ℝ (l : ℕ) (F ω) V) μ :=
    (hM l).mono' (hm l hl V) (Filter.Eventually.of_forall fun ω ↦ hbound l hl ω V)
  have hE : iteratedFDeriv ℝ (l : ℕ) (pgsemiP hG u f) V H =
      ∫ ω, iteratedFDeriv ℝ (l : ℕ) (F ω) V H ∂μ := by
    change iteratedFDeriv ℝ (l : ℕ) (fun x ↦ ∫ ω, F ω x ∂μ) V H = _
    rw [hD _ hl, ContinuousMultilinearMap.integral_apply hIi]
  have hweighted : w * |iteratedFDeriv ℝ (l : ℕ) (pgsemiP hG u f) V H| ≤ c ^ 4 * U * (pgsemiNorm f).toReal := by
    rw [hE, ← abs_of_nonneg hw, ← abs_mul, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hKi.const_mul B) ?_).trans ?_
    · filter_upwards [hdet] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      exact pgsemi_weighted_right_le hd hf hn hl V H H.property (A ω) hω (hK ω) (hA ω)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hKe hB).trans_eq (by dsimp only [B]; ring)
  have hcoe := ENNReal.ofReal_le_ofReal hweighted
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (c ^ 4 * U) * pgsemiNorm f
  have hC : 0 ≤ c ^ 4 * U := by dsimp [c, U]; positivity
  rwa [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hn] at hcoe

end IntermittentField
