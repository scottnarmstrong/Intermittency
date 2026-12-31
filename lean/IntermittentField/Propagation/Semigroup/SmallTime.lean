module

public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Propagation.Semigroup.Regularity
import MatrixChaos.Angular.SmallTime.Expansion
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.identDistrib_brownianSL
import MatrixChaos.Frozen.matrixIntegral_brownianSL
import MatrixChaos.Tensor.Gaussian.SecondMoments
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Algebra.Order.Chebyshev

/-! # The short-time generator estimate

The weighted Taylor estimate and the Euler-product moment bounds yield the
short-time estimate in Lemma 7.5 with error of order `u ^ (3 / 2)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise
namespace IntermittentField
variable {d N r : ℕ}
/-- Tuples of `N` independent copies of `r` matrices. -/
abbrev PgTuple (d N r : ℕ) := Fin N → Fin r → Mat d
/-- The weighted norm bounds the `l`-th derivative on directions measured relative to `1 + |W|`. -/
theorem pgsemi_eval_relative {f : PgTuple d N r → ℝ} (hn : pgsemiNorm f ≠ ∞)
    {l : ℕ} (hl : l ≤ 4) (W : PgTuple d N r) (H : Fin l → PgTuple d N r) (K : Fin l → ℝ)
    (hH : ∀ i, pgsemiFrob (H i) ≤ (1 + pgsemiFrob W) * K i) :
    |iteratedFDeriv ℝ l f W H| ≤ (pgsemiNorm f).toReal * ∏ i, K i := by
  have hw : 0 < 1 + pgsemiFrob W := by linarith only [pgsemi_frob_nonneg W]
  apply le_of_mul_le_mul_left _ (pow_pos hw l)
  refine (pgsemi_weighted_eval_le hn hl W H).trans ?_
  calc
    _ ≤ (pgsemiNorm f).toReal * ∏ i, ((1 + pgsemiFrob W) * K i) :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pgsemi_frob_nonneg _) (fun i _ ↦ hH i))
        ENNReal.toReal_nonneg
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

private theorem pgsemi_line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 4 f) (V H : E) {l : ℕ} (hl : l ≤ 4) (t : ℝ) :
    iteratedDeriv l (fun s : ℝ ↦ f (V + s • H)) t =
      iteratedFDeriv ℝ l f (V + t • H) (fun _ ↦ H) := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) H
  change iteratedDeriv l ((fun x ↦ f (V + x)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right (f := fun x ↦ f (V + x))
      (hf.comp (contDiff_const.add contDiff_id)) t (i := l) (by exact_mod_cast hl),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [L]
/-- On the segment from `V` to `V (1 + A)`, `|A| ≤ 1 / 2`, the length stays above `|V| / 2`. -/
theorem pgsemi_line_frob_le (V : PgTuple d N r) (A : Fin N → Mat d) {K t : ℝ}
    (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) (hK : K ≤ 1 / 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pgsemiFrob V / 2 ≤ pgsemiFrob (V + t • (fun i j ↦ V i j * A i)) := by
  let H : PgTuple d N r := fun i j ↦ V i j * A i
  let W := V + t • H
  have hi (i : Fin N) (j : Fin r) :
      MatrixChaos.frobNorm (V i j) / 2 ≤ MatrixChaos.frobNorm (W i j) := by
    have h := MatrixChaos.frobNorm_add_le (W i j) ((-t) • H i j)
    have he : W i j + (-t) • H i j = V i j := by
      change V i j + t • H i j + (-t) • H i j = V i j
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [he, MatrixChaos.frobNorm_smul_eq, abs_neg, abs_of_nonneg ht.1] at h
    have hH : MatrixChaos.frobNorm (H i j) ≤ MatrixChaos.frobNorm (V i j) / 2 := by
      refine (MatrixChaos.frobNorm_mul_le _ _).trans ?_
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left ((hA i).trans hK) (MatrixChaos.frobNorm_nonneg (V i j))
    have htH := mul_le_of_le_one_left (MatrixChaos.frobNorm_nonneg (H i j)) ht.2
    linarith only [h, hH, htH]
  have hs : pgsemiFrob V ^ 2 ≤ (2 * pgsemiFrob W) ^ 2 := by
    rw [mul_pow, pgsemi_frob_sq, pgsemi_frob_sq]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _) (by linarith only [hi i j]) 2
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg (by norm_num) (pgsemi_frob_nonneg W)) hs

private theorem pgsemi_eval_two {f : PgTuple d N r → ℝ} (hn : pgsemiNorm f ≠ ∞)
    (V : PgTuple d N r) {A B : Fin N → Mat d} {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) (hB : ∀ i, MatrixChaos.frobNorm (B i) ≤ J) :
    |fderiv ℝ (fderiv ℝ f) V (fun i j ↦ V i j * A i) (fun i j ↦ V i j * B i)| ≤
      (pgsemiNorm f).toReal * (K * J) := by
  let H : Fin 2 → PgTuple d N r := ![fun i j ↦ V i j * A i, fun i j ↦ V i j * B i]
  let M : Fin 2 → ℝ := ![K, J]
  have hh (i : Fin 2) : pgsemiFrob (H i) ≤ (1 + pgsemiFrob V) * M i := by
    fin_cases i
    · exact (pgsemi_frob_mul_right_le V A hK hA).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hK)
    · exact (pgsemi_frob_mul_right_le V B hJ hB).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hJ)
  have h := pgsemi_eval_relative hn (by omega) V H M hh
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
  exact h
private theorem pgsemi_taylor {f : PgTuple d N r → ℝ} (hf : ContDiff ℝ 4 f) (hn : pgsemiNorm f ≠ ∞)
    (V : PgTuple d N r) (A : Fin N → Mat d) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ K) :
    let H : PgTuple d N r := fun i j ↦ V i j * A i
    |f (V + H) - f V - fderiv ℝ f V H - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) V H H| ≤
      22 * (pgsemiNorm f).toReal * K ^ 3 := by
  intro H
  let B := (pgsemiNorm f).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  by_cases hk : K ≤ 1 / 2
  · let g (t : ℝ) := f (V + t • H)
    have hg : ContDiff ℝ 4 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    let S := Set.Icc (0 : ℝ) 1
    have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
    have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ S := ⟨zero_le_one, le_rfl⟩
    have hd (l : ℕ) (hl : l ≤ 4) (t : ℝ) (ht : t ∈ S) :
        iteratedDerivWithin l g S t = iteratedFDeriv ℝ l f (V + t • H) (fun _ ↦ H) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hS (hg.of_le (by exact_mod_cast hl)).contDiffAt ht]
      exact pgsemi_line_deriv hf V H hl t
    have hc (t : ℝ) (ht : t ∈ S) : ‖iteratedDerivWithin 3 g S t‖ ≤ B * (2 * K) ^ 3 := by
      rw [hd 3 (by omega) t ht, Real.norm_eq_abs]
      have hF := pgsemi_line_frob_le V A hA hk ht
      have hh : pgsemiFrob H ≤ (1 + pgsemiFrob (V + t • H)) * (2 * K) :=
        (pgsemi_frob_mul_right_le V A hK hA).trans (by
          calc
            pgsemiFrob V * K ≤ (2 * (1 + pgsemiFrob (V + t • H))) * K :=
              mul_le_mul_of_nonneg_right (by linarith only [hF]) hK
            _ = _ := by ring)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        pgsemi_eval_relative hn (l := 3) (by omega) (V + t • H) (fun _ ↦ H)
          (fun _ ↦ 2 * K) (fun _ ↦ hh)
    have h := taylor_mean_remainder_bound (n := 2) zero_le_one
      (hg.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).contDiffOn h1 hc
    have ht : taylorWithinEval g 2 S 0 1 =
        f V + fderiv ℝ f V H + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) V H H := by
      rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval,
        hd 2 (by omega) 0 h0, hd 1 (by omega) 0 h0]
      norm_num [g, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply]
      rfl
    change ‖g 1 - taylorWithinEval g 2 S 0 1‖ ≤ _ at h
    rw [Real.norm_eq_abs, ht] at h
    simp only [g, one_smul] at h
    rw [show f (V + H) - f V - fderiv ℝ f V H - 1 / 2 * fderiv ℝ (fderiv ℝ f) V H H =
      f (V + H) - (f V + fderiv ℝ f V H + 1 / 2 * fderiv ℝ (fderiv ℝ f) V H H) by ring]
    refine h.trans ?_
    norm_num
    nlinarith only [mul_nonneg hB (pow_nonneg hK 3)]
  · have h₁ := pgsemi_eval_relative hn (l := 1) (by omega) V (fun _ ↦ H) (fun _ ↦ K)
      (fun _ ↦ (pgsemi_frob_mul_right_le V A hK hA).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hK))
    rw [iteratedFDeriv_one_apply, Fin.prod_univ_one] at h₁
    have h₂ := pgsemi_eval_two hn V hK hK hA hA
    have ha := pgsemi_abs_le_norm hn (V + H)
    have hb := pgsemi_abs_le_norm hn V
    have hK2 : 1 ≤ 2 * K := by linarith
    have hK3 : K ^ 2 ≤ 2 * K ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_right hK2 (sq_nonneg K)]
    have hK4 : K ≤ 4 * K ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hK2 hK, hK3]
    have hK5 : 1 ≤ 8 * K ^ 3 := by linarith only [hK2, hK4]
    change |fderiv ℝ (fderiv ℝ f) V H H| ≤ B * (K * K) at h₂
    have hab := (abs_sub (f (V + H)) (f V)).trans (add_le_add ha hb)
    have ht := (abs_sub (f (V + H) - f V) (fderiv ℝ f V H)).trans (add_le_add hab h₁)
    have hq : |1 / 2 * fderiv ℝ (fderiv ℝ f) V H H| ≤ 1 / 2 * (B * (K * K)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
    refine (abs_sub _ _).trans ((add_le_add ht hq).trans ?_)
    change B + B + B * K + 1 / 2 * (B * (K * K)) ≤ 22 * B * K ^ 3
    have hc : 2 + K + K * K / 2 ≤ 22 * K ^ 3 := by nlinarith only [hK3, hK4, hK5, pow_nonneg hK 3]
    calc
      _ = B * (2 + K + K * K / 2) := by ring
      _ ≤ B * (22 * K ^ 3) := mul_le_mul_of_nonneg_left hc hB
      _ = _ := by ring

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private theorem pgsemi_integral_eval (i : Fin N) {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) :
    (∫ ω : Fin N → Ω, g (ω i) ∂Measure.pi (fun _ ↦ P)) = ∫ ω, g ω ∂P := by
  have hp := measurePreserving_eval (μ := fun _ : Fin N ↦ P) i
  exact (integral_map hp.aemeasurable (hp.map_eq.symm ▸ hg)).symm.trans
    (congrArg (fun m ↦ ∫ ω, g ω ∂m) hp.map_eq)

/-- Moments of the sum over at most two independent copies of a nonnegative random variable. -/
theorem pgsemi_pi_moment (hN : N ≤ 2) {X : Ω → ℝ} (hm : Measurable X)
    (hX : ∀ ω, 0 ≤ X ω) (q : ℕ) {C : ℝ}
    (hi : Integrable (fun ω ↦ X ω ^ (q + 1)) P) (hI : (∫ ω, X ω ^ (q + 1) ∂P) ≤ C) :
    let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
    let K (ω : Fin N → Ω) := ∑ i, X (ω i)
    Integrable (fun ω ↦ K ω ^ (q + 1)) μ ∧ (∫ ω, K ω ^ (q + 1) ∂μ) ≤ 2 ^ (q + 1) * C := by
  intro μ K
  let S (ω : Fin N → Ω) := ∑ i, X (ω i) ^ (q + 1)
  have hK : Measurable K := Finset.measurable_sum _ fun i _ ↦ hm.comp (measurable_pi_apply i)
  have hS (i : Fin N) : Integrable (fun ω ↦ X (ω i) ^ (q + 1)) μ :=
    (measurePreserving_eval (μ := fun _ : Fin N ↦ P) i).integrable_comp_of_integrable hi
  have hdom : Integrable (fun ω ↦ 2 ^ q * S ω) μ :=
    (integrable_finsetSum _ fun i _ ↦ hS i).const_mul _
  have hle (ω : Fin N → Ω) : K ω ^ (q + 1) ≤ 2 ^ q * S ω := by
    refine (pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i : Fin N ↦ X (ω i))
      (fun i _ ↦ hX _) q).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN) q)
      (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hX (ω i)) _)
  have hKi := hdom.mono' (hK.pow_const (q + 1)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ ↦ hX (ω i)) _)]
      exact hle ω)
  refine ⟨hKi, (integral_mono hKi hdom hle).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hS i]
  have hE (i : Fin N) := pgsemi_integral_eval i hi.aestronglyMeasurable
  change 2 ^ q * (∑ i : Fin N, ∫ ω : Fin N → Ω, X (ω i) ^ (q + 1) ∂Measure.pi (fun _ ↦ P)) ≤ _
  simp_rw [hE]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
  calc
    _ ≤ 2 ^ q * (2 * C) := by
      gcongr <;> first | exact_mod_cast hN | exact integral_nonneg fun ω ↦ pow_nonneg (hX ω) _
    _ = _ := by ring

private abbrev PgEntry (d N : ℕ) := Fin N × (Fin d × Fin d)
private noncomputable def pgsemi_basis (V : PgTuple d N r) (p : PgEntry d N) : PgTuple d N r :=
  fun i j ↦ if i = p.1 then V i j * Matrix.single p.2.1 p.2.2 1 else 0

private theorem pgsemi_displacement_sum (V : PgTuple d N r) (A : Fin N → Mat d) :
    (fun i j ↦ V i j * A i) =
      ∑ p : PgEntry d N, A p.1 p.2.1 p.2.2 • pgsemi_basis V p := by
  funext i j
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, pgsemi_basis, smul_ite,
    smul_zero, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [← Matrix.mul_sum]
  have he : (∑ a, ∑ b, Matrix.single a b (A i a b)) = A i := Matrix.sum_sum_single (A i)
  exact congrArg (V i j * ·) he.symm

variable {G : ℝ≥0 → Ω → Mat d}
/-- Linear functions of `V (F_u - 1)` are integrable with mean zero. -/
theorem pgsemi_integral_linear (hd : 2 ≤ d)
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (u : ℝ≥0) (V : PgTuple d N r)
    (L : PgTuple d N r →L[ℝ] ℝ) :
    let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
    let H (ω : Fin N → Ω) : PgTuple d N r := fun i j ↦ V i j * (MatrixChaos.brownianSL hG u (ω i) - 1)
    Integrable (fun ω ↦ L (H ω)) μ ∧ (∫ ω, L (H ω) ∂μ) = 0 := by
  intro μ H
  let X (p : PgEntry d N) (ω : Ω) := (MatrixChaos.brownianSL hG u ω - 1) p.2.1 p.2.2
  obtain ⟨hi, hI⟩ := MatrixChaos.matrixIntegral_brownianSL hd hG u
  have hX (p : PgEntry d N) : Integrable (X p) P ∧ ∫ ω, X p ω ∂P = 0 := by
    change Integrable (fun ω ↦ MatrixChaos.brownianSL hG u ω p.2.1 p.2.2 - (1 : Mat d) p.2.1 p.2.2) P ∧ _
    refine ⟨(hi _ _).sub (integrable_const _), ?_⟩
    change (∫ ω, MatrixChaos.brownianSL hG u ω p.2.1 p.2.2 - (1 : Mat d) p.2.1 p.2.2 ∂P) = 0
    rw [integral_sub (hi _ _) (integrable_const _), integral_const, probReal_univ, one_smul]
    have he := congrArg (fun A : Mat d ↦ A p.2.1 p.2.2) hI
    exact sub_eq_zero.mpr he
  have hsum (ω : Fin N → Ω) : L (H ω) =
      ∑ p : PgEntry d N, X p (ω p.1) * L (pgsemi_basis V p) := by
    change L (fun i j ↦ V i j * (MatrixChaos.brownianSL hG u (ω i) - 1)) = _
    rw [pgsemi_displacement_sum, map_sum]
    simp only [map_smul, smul_eq_mul, X]
  simp_rw [hsum]
  have hterm (p : PgEntry d N) : Integrable (fun ω : Fin N → Ω ↦ X p (ω p.1) * L (pgsemi_basis V p)) μ :=
    ((measurePreserving_eval (μ := fun _ : Fin N ↦ P) p.1).integrable_comp_of_integrable (hX p).1).mul_const _
  refine ⟨integrable_finsetSum _ fun p _ ↦ hterm p, ?_⟩
  rw [integral_finsetSum _ fun p _ ↦ hterm p]
  apply Finset.sum_eq_zero
  intro p _
  rw [integral_mul_const]
  have he := pgsemi_integral_eval p.1 (hX p).1.aestronglyMeasurable
  change (∫ ω : Fin N → Ω, X p (ω p.1) ∂Measure.pi (fun _ ↦ P)) * _ = 0
  rw [he, (hX p).2, zero_mul]

private theorem pgsemi_integral_gaussian_quadratic
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (u : ℝ≥0) (V : PgTuple d N r)
    (f : PgTuple d N r → ℝ) :
    let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
    let H (ω : Fin N → Ω) : PgTuple d N r := fun i j ↦ V i j * G u (ω i)
    (1 / 2 : ℝ) * (∫ ω, fderiv ℝ (fderiv ℝ f) V (H ω) (H ω) ∂μ) = (u : ℝ) * pgsemiL f V := by
  classical
  intro μ H
  let L := fderiv ℝ (fderiv ℝ f) V
  let B := pgsemi_basis V
  let X (p : PgEntry d N) (ω : Fin N → Ω) := G u (ω p.1) p.2.1 p.2.2
  have hx (p : PgEntry d N) : MemLp (X p) 2 μ :=
    ((hG.cov u).1 p.2.1 p.2.2).1.comp_measurePreserving
      (measurePreserving_eval (μ := fun _ : Fin N ↦ P) p.1)
  have hcov (p q : PgEntry d N) :
      (∫ ω, X p ω * X q ω ∂μ) =
        if p.1 = q.1 then (u : ℝ) * MatrixChaos.chat d p.2.1 p.2.2 q.2.1 q.2.2 else 0 := by
    split_ifs with hpq
    · let g (ω : Ω) := G u ω p.2.1 p.2.2 * G u ω q.2.1 q.2.2
      have hm := (MatrixChaos.Tensor.integrable_entry_mul_of_hasCov (hG.cov u) p.2.1 p.2.2 q.2.1 q.2.2).aestronglyMeasurable
      have he (ω : Fin N → Ω) : X p ω * X q ω = g (ω p.1) := by simp only [X, g, hpq]
      simp_rw [he]
      exact (pgsemi_integral_eval p.1 hm).trans
        (MatrixChaos.Tensor.integral_entry_mul_of_hasCov (hG.cov u) _ _ _ _)
    · have hGind := iIndepFun_pi (μ := fun _ : Fin N ↦ P) (X := fun _ ↦ G u) (fun _ ↦ (hG.measurable u).aemeasurable)
      have hind : IndepFun (X p) (X q) μ :=
        (hGind.indepFun hpq).comp
          ((measurable_pi_apply p.2.2).comp (measurable_pi_apply p.2.1))
          ((measurable_pi_apply q.2.2).comp (measurable_pi_apply q.2.1))
      rw [hind.integral_fun_mul_eq_mul_integral (hx p).aestronglyMeasurable (hx q).aestronglyMeasurable]
      have hp := (hG.cov u).1 p.2.1 p.2.2
      change (∫ ω : Fin N → Ω, G u (ω p.1) p.2.1 p.2.2 ∂μ) * _ = 0
      rw [pgsemi_integral_eval _ hp.1.aestronglyMeasurable, hp.2, zero_mul]
  have hsum (ω : Fin N → Ω) : L (H ω) (H ω) =
      ∑ p : PgEntry d N, ∑ q : PgEntry d N, (X p ω * X q ω) * L (B p) (B q) := by
    have hH : H ω = ∑ p : PgEntry d N, X p ω • B p := pgsemi_displacement_sum V _
    rw [hH]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hi (p q : PgEntry d N) : Integrable (fun ω ↦ (X p ω * X q ω) * L (B p) (B q)) μ :=
    ((hx p).integrable_mul (hx q)).mul_const _
  change (1 / 2 : ℝ) * (∫ ω, L (H ω) (H ω) ∂μ) = _
  simp_rw [hsum, integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hi p q),
    integral_finsetSum _ (fun q _ ↦ hi _ q), integral_mul_const, hcov]
  rw [pgsemiL]
  simp only [Fintype.sum_prod_type, B, L, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.sum_const_zero, Finset.mem_univ, ite_true]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  unfold pgsemi_basis
  ring

omit [IsProbabilityMeasure P] in
private theorem pgsemi_driver_sq (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (u : ℝ≥0) :
    let D : ℝ := ∑ a, ∑ b, |MatrixChaos.chat d a b a b|
    Integrable (fun ω ↦ MatrixChaos.frobNorm (G u ω) ^ 2) P ∧
      (∫ ω, MatrixChaos.frobNorm (G u ω) ^ 2 ∂P) ≤ D * (u : ℝ) := by
  intro D
  have hc := hG.cov u
  have hL (a b : Fin d) := (hc.1 a b).1
  refine ⟨MatrixChaos.EulerL2.integrable_sq_frobNorm hL, ?_⟩
  change MatrixChaos.EulerL2.energy P (G u) ≤ _
  rw [MatrixChaos.EulerL2.energy_eq_sum hL]
  dsimp only [D]
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  have he := MatrixChaos.Tensor.integral_entry_mul_of_hasCov hc a b a b
  change (∫ ω, G u ω a b * G u ω a b ∂P) = (u : ℝ) * MatrixChaos.chat d a b a b at he
  simp only [pow_two, he]
  rw [mul_comm (u : ℝ)]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) u.coe_nonneg
end Moments

/-- Right multiplication of a fixed tuple by random matrices is measurable. -/
theorem pgsemi_measurable_displacement {Ξ : Type*} [MeasurableSpace Ξ]
    (V : PgTuple d N r) {A : Ξ → Fin N → Mat d} (hA : Measurable A) :
    Measurable (fun ω i j ↦ V i j * A ω i) := by
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hc : Continuous (fun M : Fin N → Mat d ↦ (fun i j ↦ V i j * M i : PgTuple d N r)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_const.mul (continuous_apply i)
  exact hc.measurable.comp hA

private theorem pgsemi_tuple_opens : OpensMeasurableSpace (PgTuple d N r) :=
  inferInstanceAs (OpensMeasurableSpace (Fin N → Fin r → Fin d → Fin d → ℝ))

/-- Continuous functions of a tuple are measurable. -/
theorem pgsemi_test_measurable {f : PgTuple d N r → ℝ} (hf : Continuous f) : Measurable f :=
  @Continuous.measurable _ _ _ _ pgsemi_tuple_opens _ _ _ _ hf

private theorem pgsemi_quad_integral {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    {f : PgTuple d N r → ℝ} (hn : pgsemiNorm f ≠ ∞) (V : PgTuple d N r)
    {A B : Ξ → Fin N → Mat d} (hA : Measurable A) (hB : Measurable B)
    {K J : Ξ → ℝ} (hK : MemLp K 2 μ) (hJ : MemLp J 2 μ)
    (hk : ∀ ω, 0 ≤ K ω) (hj : ∀ ω, 0 ≤ J ω)
    (ha : ∀ ω i, MatrixChaos.frobNorm (A ω i) ≤ K ω)
    (hb : ∀ ω i, MatrixChaos.frobNorm (B ω i) ≤ J ω) :
    let Q (ω : Ξ) := fderiv ℝ (fderiv ℝ f) V (fun i j ↦ V i j * A ω i) (fun i j ↦ V i j * B ω i)
    Integrable Q μ ∧ |∫ ω, Q ω ∂μ| ≤ (pgsemiNorm f).toReal *
      (Real.sqrt (∫ ω, K ω ^ 2 ∂μ) * Real.sqrt (∫ ω, J ω ^ 2 ∂μ)) := by
  intro Q
  have hp : OpensMeasurableSpace (PgTuple d N r × PgTuple d N r) :=
    @Prod.opensMeasurableSpace _ _ _ _ pgsemi_tuple_opens _ _ pgsemi_tuple_opens
      ⟨Or.inl (inferInstanceAs (SecondCountableTopology (Fin N → Fin r → Fin d → Fin d → ℝ)))⟩
  have hBorel := @Continuous.measurable _ _ _ _ hp _ _ _ _ (fderiv ℝ (fderiv ℝ f) V).continuous₂
  have hm : Measurable Q := hBorel.comp
    ((pgsemi_measurable_displacement V hA).prodMk (pgsemi_measurable_displacement V hB))
  have hi : Integrable (fun ω ↦ (pgsemiNorm f).toReal * (K ω * J ω)) μ :=
    (hK.integrable_mul hJ).const_mul _
  have hq (ω : Ξ) : |Q ω| ≤ (pgsemiNorm f).toReal * (K ω * J ω) :=
    pgsemi_eval_two hn V (hk ω) (hj ω) (ha ω) (hb ω)
  have hQi := hi.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hq ω)
  refine ⟨hQi, abs_integral_le_integral_abs.trans ((integral_mono hQi.abs hi hq).trans ?_)⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hk) (Filter.Eventually.of_forall hj)
    (by simpa only [ENNReal.ofReal_ofNat] using hK) (by simpa only [ENNReal.ofReal_ofNat] using hJ)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh

section SmallTime
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Mat d}
private theorem pgsemi_small_time (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 → ∀ u : ℝ≥0, u ≤ 1 →
      ∀ {f : PgTuple d N r → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ → ∀ V,
        |pgsemiP hG u f V - f V - (u : ℝ) * pgsemiL f V| ≤
          C * (pgsemiNorm f).toReal * (u : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C₂, hC₂, H₂⟩ := MatrixChaos.integral_frobNorm_brownianSL_sub_one_rpow_le hd hG 2 le_rfl
  obtain ⟨C₃, hC₃, H₃⟩ := MatrixChaos.integral_frobNorm_brownianSL_sub_one_rpow_le hd hG 3 (by norm_num)
  obtain ⟨D, hD, HD⟩ := MatrixChaos.integral_frobNorm_brownianSL_sub_one_sub_sq_le hd hG
  let E : ℝ := ∑ a, ∑ b, |MatrixChaos.chat d a b a b|
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M := Real.sqrt (4 * D) * Real.sqrt (4 * C₂) + Real.sqrt (4 * E) * Real.sqrt (4 * D)
  refine ⟨1 + 176 * C₃ + M, by dsimp [M]; positivity, ?_⟩
  intro N r hN u hu f hf hn V
  let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
  let A (ω : Ω) : Mat d := MatrixChaos.brownianSL hG u ω - 1
  let Y := G u
  let Z (ω : Ω) := A ω - Y ω
  let K (X : Ω → Mat d) (ω : Fin N → Ω) := ∑ i, MatrixChaos.frobNorm (X (ω i))
  let H (X : Ω → Mat d) (ω : Fin N → Ω) : PgTuple d N r := fun i j ↦ V i j * X (ω i)
  let L := fderiv ℝ f V
  let B := fderiv ℝ (fderiv ℝ f) V
  let b := (pgsemiNorm f).toReal
  let v := (u : ℝ) ^ ((3 : ℝ) / 2)
  have hv : 0 ≤ v := Real.rpow_nonneg u.coe_nonneg _
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : MeasurableSub₂ (Mat d) := inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have ha : Measurable A := (MatrixChaos.brownianSL hG u).measurable.sub measurable_const
  have hy : Measurable Y := hG.measurable u
  have hz : Measurable Z := ha.sub hy
  have hmX {X : Ω → Mat d} (hm : Measurable X) : Measurable (fun ω ↦ MatrixChaos.frobNorm (X ω)) :=
    have hnorm : Measurable (MatrixChaos.frobNorm (d := d)) := by
      simpa only [Real.rpow_one] using (MatrixChaos.continuous_frobNorm_rpow (q := 1) zero_le_one).measurable
    hnorm.comp hm
  have hK {X : Ω → Mat d} (hm : Measurable X) : Measurable (K X) :=
    Finset.measurable_sum _ fun i _ ↦ (hmX hm).comp (measurable_pi_apply i)
  have hk (X : Ω → Mat d) (ω : Fin N → Ω) : 0 ≤ K X ω :=
    Finset.sum_nonneg fun _ _ ↦ MatrixChaos.frobNorm_nonneg _
  have hentry (X : Ω → Mat d) (ω : Fin N → Ω) (i : Fin N) :
      MatrixChaos.frobNorm (X (ω i)) ≤ K X ω :=
    Finset.single_le_sum (f := fun i ↦ MatrixChaos.frobNorm (X (ω i)))
      (fun _ _ ↦ MatrixChaos.frobNorm_nonneg _) (Finset.mem_univ i)
  have hLift {X : Ω → Mat d} (hm : Measurable X) :
      Measurable (fun (ω : Fin N → Ω) i ↦ X (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)
  have hx₂ := H₂ u hu
  norm_num only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hx₂
  have hx₃ := H₃ u hu
  simp only [Real.rpow_ofNat] at hx₃
  have hmoment {X : Ω → Mat d} (hm : Measurable X) {c : ℝ}
      (hi : Integrable (fun ω ↦ MatrixChaos.frobNorm (X ω) ^ 2) P)
      (he : (∫ ω, MatrixChaos.frobNorm (X ω) ^ 2 ∂P) ≤ c) :
      MemLp (K X) 2 μ ∧ (∫ ω, K X ω ^ 2 ∂μ) ≤ 4 * c := by
    have h := pgsemi_pi_moment hN (hmX hm) (fun _ ↦ MatrixChaos.frobNorm_nonneg _) 1 hi he
    exact ⟨(memLp_two_iff_integrable_sq (hK hm).aestronglyMeasurable).2 h.1, by norm_num only [show (2 : ℝ)^2 = 4 by norm_num] at h; exact h.2⟩
  obtain ⟨hA₂, hA₂'⟩ := hmoment ha hx₂.1 hx₂.2
  obtain ⟨hA₃, hA₃'⟩ := pgsemi_pi_moment hN (hmX ha) (fun _ ↦ MatrixChaos.frobNorm_nonneg _) 2
    hx₃.1 (show (∫ ω, MatrixChaos.frobNorm (A ω) ^ 3 ∂P) ≤ C₃ * v from hx₃.2)
  obtain ⟨hY₂, hY₂'⟩ := hmoment hy (pgsemi_driver_sq hG u).1 (pgsemi_driver_sq hG u).2
  obtain ⟨hZ₂, hZ₂'⟩ := hmoment hz (HD u hu).1 (HD u hu).2
  have hq {X W : Ω → Mat d} (hx : Measurable X) (hw : Measurable W)
      (hX : MemLp (K X) 2 μ) (hW : MemLp (K W) 2 μ) :
      Integrable (fun ω ↦ B (H X ω) (H W ω)) μ ∧
        |∫ ω, B (H X ω) (H W ω) ∂μ| ≤
          b * (Real.sqrt (∫ ω, K X ω ^ 2 ∂μ) * Real.sqrt (∫ ω, K W ω ^ 2 ∂μ)) :=
    pgsemi_quad_integral hn V (hLift hx) (hLift hw) hX hW (hk X) (hk W) (hentry X) (hentry W)
  have hAA := (hq ha ha hA₂ hA₂).1
  have hYY := (hq hy hy hY₂ hY₂).1
  have hZA := hq hz ha hZ₂ hA₂
  have hYZ := hq hy hz hY₂ hZ₂
  have hsqrt {I c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hI : I ≤ 4 * (c * s)) :
      Real.sqrt I ≤ Real.sqrt (4 * c) * Real.sqrt s := by
    rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hc), mul_assoc]
    exact Real.sqrt_le_sqrt hI
  have hsA := hsqrt hC₂ u.coe_nonneg hA₂'
  have hsY := hsqrt hE u.coe_nonneg hY₂'
  have hsZ := hsqrt hD (sq_nonneg (u : ℝ)) hZ₂'
  rw [Real.sqrt_sq u.coe_nonneg] at hsZ
  have htime : (u : ℝ) * Real.sqrt u = v := by
    dsimp only [v]
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg
      u.coe_nonneg zero_le_one (by norm_num), Real.rpow_one]
  have hdiff : |(∫ ω, B (H A ω) (H A ω) ∂μ) - (∫ ω, B (H Y ω) (H Y ω) ∂μ)| ≤ M * b * v := by
    have hsub (ω : Fin N → Ω) : H Z ω = H A ω - H Y ω := by
      funext i j
      exact Matrix.mul_sub _ _ _
    have he (ω : Fin N → Ω) : B (H A ω) (H A ω) - B (H Y ω) (H Y ω) =
        B (H Z ω) (H A ω) + B (H Y ω) (H Z ω) := by
      simp only [hsub, map_sub, sub_apply]
      ring
    rw [← integral_sub hAA hYY]
    simp_rw [he]
    rw [integral_add hZA.1 hYZ.1]
    refine (abs_add_le _ _).trans ((add_le_add hZA.2 hYZ.2).trans ?_)
    calc
      _ ≤ b * ((Real.sqrt (4 * D) * u) * (Real.sqrt (4 * C₂) * Real.sqrt u)) +
          b * ((Real.sqrt (4 * E) * Real.sqrt u) * (Real.sqrt (4 * D) * u)) := by
        gcongr
      _ = M * b * v := by dsimp only [M]; rw [← htime]; ring
  let j (ω : Fin N → Ω) := f (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i))
  let e (ω : Fin N → Ω) := j ω - f V - L (H A ω) - (1 / 2 : ℝ) * B (H A ω) (H A ω)
  have hj : Integrable j μ :=
    Integrable.of_bound ((pgsemi_test_measurable hf.continuous).comp
      (pgsemi_measurable_displacement V (hLift (MatrixChaos.brownianSL hG u).measurable))).aestronglyMeasurable b
      (Filter.Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (pgsemi_abs_le_norm hn _))
  have hlin : Integrable (fun ω ↦ L (H A ω)) μ ∧ (∫ ω, L (H A ω) ∂μ) = 0 :=
    pgsemi_integral_linear hd hG u V L
  have he : Integrable e μ := ((hj.sub (integrable_const _)).sub hlin.1).sub (hAA.const_mul _)
  have hbound (ω : Fin N → Ω) : |e ω| ≤ 22 * b * K A ω ^ 3 := by
    have hjp : V + H A ω = (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i)) := by
      funext i j
      change V i j + V i j * (MatrixChaos.brownianSL hG u (ω i) - 1) = _
      rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    have h := pgsemi_taylor hf hn V (fun i ↦ A (ω i)) (hk A ω) (hentry A ω)
    change |f (V + H A ω) - f V - L (H A ω) - (1 / 2 : ℝ) * B (H A ω) (H A ω)| ≤ _ at h
    rwa [hjp] at h
  have hI : |∫ ω, e ω ∂μ| ≤ 176 * C₃ * b * v := by
    refine abs_integral_le_integral_abs.trans ((integral_mono he.abs (hA₃.const_mul (22 * b)) hbound).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hA₃' (by positivity)).trans_eq (by ring)
  have hmain : ∫ ω, e ω ∂μ = pgsemiP hG u f V - f V - (1 / 2 : ℝ) * ∫ ω, B (H A ω) (H A ω) ∂μ := by
    have hc : Integrable (fun _ : Fin N → Ω ↦ f V) μ := integrable_const _
    have hjl := integral_sub (hj.sub hc) hlin.1
    have h := integral_sub ((hj.sub hc).sub hlin.1) (hAA.const_mul (1 / 2 : ℝ))
    simp only [Pi.sub_apply] at hjl h
    dsimp only [e]
    rw [h, hjl, hlin.2, sub_zero, integral_sub hj hc, integral_const, probReal_univ, one_smul,
      integral_const_mul]
    rfl
  have hgen : (1 / 2 : ℝ) * (∫ ω, B (H Y ω) (H Y ω) ∂μ) = (u : ℝ) * pgsemiL f V :=
    pgsemi_integral_gaussian_quadratic hG u V f
  rw [← hgen, show pgsemiP hG u f V - f V - (1 / 2 : ℝ) * (∫ ω, B (H Y ω) (H Y ω) ∂μ) =
      (∫ ω, e ω ∂μ) + (1 / 2 : ℝ) * ((∫ ω, B (H A ω) (H A ω) ∂μ) - ∫ ω, B (H Y ω) (H Y ω) ∂μ) by
        rw [hmain]; ring]
  have hhalf : |(1 / 2 : ℝ) * ((∫ ω, B (H A ω) (H A ω) ∂μ) - ∫ ω, B (H Y ω) (H Y ω) ∂μ)| ≤
      1 / 2 * (M * b * v) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact mul_le_mul_of_nonneg_left hdiff (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add hI hhalf).trans ?_)
  change 176 * C₃ * b * v + 1 / 2 * (M * b * v) ≤ (1 + 176 * C₃ + M) * b * v
  have hM : 0 ≤ M := by dsimp [M]; positivity
  nlinarith only [mul_nonneg hM (mul_nonneg hb hv), mul_nonneg hb hv]
end SmallTime

private theorem pgsemi_identDistrib_eval {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (i : Fin N) :
    IdentDistrib (Function.eval i) id (Measure.pi (fun _ ↦ ν)) ν :=
  ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id,
    (measurePreserving_eval (μ := fun _ : Fin N ↦ ν) i).map_eq.trans Measure.map_id.symm⟩

/-- The semigroup `𝒫_u` does not depend on the realization of the Brownian driver. -/
theorem pgsemi_driver_eq {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω}
    [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {G : ℝ≥0 → Ω → Mat d}
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (u : ℝ≥0) {f : PgTuple d N r → ℝ}
    (hf : Continuous f) (V : PgTuple d N r) : pgsemiP hG u f V = pgsemiP hG₀ u f V := by
  have hbase := (MatrixChaos.identDistrib_brownianSL hG hG₀ (fun _ : Fin 1 ↦ u)).comp
    (measurable_pi_apply 0)
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hcopy (i : Fin N) :=
    ((pgsemi_identDistrib_eval P i).comp (MatrixChaos.brownianSL hG u).measurable).trans
      (hbase.trans (((pgsemi_identDistrib_eval P₀ i).comp (MatrixChaos.brownianSL hG₀ u).measurable).symm))
  have htuple := IdentDistrib.pi hcopy
    (iIndepFun_pi (fun _ ↦ hbase.aemeasurable_fst)) (iIndepFun_pi (fun _ ↦ hbase.aemeasurable_snd))
  have hm : Measurable (fun A : Fin N → Mat d ↦ f (fun i j ↦ V i j * A i)) :=
    (pgsemi_test_measurable hf).comp (pgsemi_measurable_displacement V measurable_id)
  exact (htuple.comp hm).integral_eq

/-- The generator error in Lemma 7.5 is of order `u ^ (3 / 2)` on bounded time intervals,
uniformly in the tuple size and the realization of the Brownian driver. -/
theorem pgsemi_sub_generator_le (d : ℕ) (hd : 2 ≤ d) (T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
        (u : ℝ≥0), u ≤ T →
          ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ → ∀ V,
            |pgsemiP hG u f V - f V - (u : ℝ) * pgsemiL f V| ≤
              C * (pgsemiNorm f).toReal * (u : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨Ω₀, m₀, P₀, G₀, hp₀, hG₀⟩ :=
    MatrixChaos.exists_isSlBrownian hd (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  let := m₀
  let := hp₀
  obtain ⟨C₀, hC₀, H₀⟩ := pgsemi_small_time hd hG₀
  obtain ⟨C₁, hC₁, H₁⟩ := pgsemi_generator_le d
  refine ⟨C₀ + (2 + T * C₁), by positivity, ?_⟩
  intro N r hN Ω mΩ P hP G hG u hu f hf hn V
  have hb : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  have hv : 0 ≤ (u : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg u.coe_nonneg _
  by_cases hs : u ≤ 1
  · rw [pgsemi_driver_eq hG hG₀ u hf.continuous V]
    exact (H₀ hN u hs hf hn V).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb) hv)
  · have ha : |pgsemiP hG u f V| ≤ (pgsemiNorm f).toReal := by
      have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Fin N ↦ P))
        (f := fun ω ↦ f (fun i j ↦ V i j * MatrixChaos.brownianSL hG u (ω i)))
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (pgsemi_abs_le_norm hn _))
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one, pgsemiP] using h
    have hg := H₁ hN hn V
    have hu' : (u : ℝ) ≤ T := NNReal.coe_le_coe.2 hu
    have hr : 1 ≤ (u : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (NNReal.coe_le_coe.2 (le_of_not_ge hs)) (by norm_num)
    have hj : |(u : ℝ) * pgsemiL f V| ≤ T * (C₁ * (pgsemiNorm f).toReal) := by
      rw [abs_mul, abs_of_nonneg u.coe_nonneg]
      exact mul_le_mul hu' hg (abs_nonneg _) T.coe_nonneg
    have hab := (abs_sub _ _).trans (add_le_add ha (pgsemi_abs_le_norm hn V))
    refine (abs_sub _ _).trans ((add_le_add hab hj).trans ?_)
    calc
      _ = (2 + T * C₁) * (pgsemiNorm f).toReal := by ring
      _ ≤ (2 + T * C₁) * (pgsemiNorm f).toReal * (u : ℝ) ^ ((3 : ℝ) / 2) :=
        le_mul_of_one_le_right (by positivity) hr
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hb) hv

end IntermittentField
