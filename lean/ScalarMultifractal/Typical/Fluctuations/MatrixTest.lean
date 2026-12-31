module

public import AnomalousScaling.Exports.MatrixOperatorNormP3
public import MatrixChaos.Frozen.Defs.frobNorm
public import ScalarMultifractal.Typical.Fluctuations.ScalarTest
public import ScalarMultifractal.Typical.Fluctuations.TestNorm
import IntermittentField.Propagation.Law.Smooth
import IntermittentField.Propagation.Semigroup.Norm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The test functions of the matrices (Proposition 10.11, Step 2)

Source: `sections/10b-heights.tex:139`. The function `A ↦ f̂(e^{-H} |A ξ|^2)`, cut off at
`|A|_F ≈ e^{3 H}`, has a finite norm `‖·‖_*`, at most `C e^{66 H}`; the cutoff costs at most
`C e^{-5 H} |A|_F^2`. The cutoff is a smooth function of `|A|_F^2`. -/

public section

open Set Homogenization Homogenization.Book.Ch02 IntermittentField
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Typical.Fluctuations

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of a continuous linear functional. -/
private theorem norm_iteratedFDeriv_clm_le (l : E →L[ℝ] ℝ) {A : ℝ} (hA : ‖l‖ ≤ A) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i l x‖ ≤ A * (1 + ‖x‖) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hf : fderiv ℝ l = fun _ ↦ l := funext fun x ↦ l.fderiv
  have h1 : A ≤ A * (1 + ‖x‖) := le_mul_of_one_le_right hA0 (by linarith [norm_nonneg x])
  match i with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    exact (l.le_of_opNorm_le hA x).trans (mul_le_mul_of_nonneg_left (by linarith) hA0)
  | 1 =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hf]
    exact hA.trans h1
  | k + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, hf, iteratedFDeriv_succ_const]
    simpa using hA0.trans h1

/-- The derivatives of a sum of squares of linear functionals. -/
private theorem sum_sq_bounds {ι : Type*} [Fintype ι] {e : ι → E → ℝ}
    (he : ∀ k, IsLinearMap ℝ (e k)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ k x, |e k x| ≤ A * ‖x‖) :
    ContDiff ℝ 4 (fun y ↦ ∑ k, e k y * e k y) ∧ ∀ (x : E) (i : ℕ), i ≤ 4 →
      ‖iteratedFDeriv ℝ i (fun y ↦ ∑ k, e k y * e k y) x‖ ≤ Fintype.card ι *
        (16 * (A * (1 + ‖x‖)) * (A * (1 + ‖x‖))) := by
  let l (k : ι) : E →L[ℝ] ℝ := ((he k).mk' (e k)).mkContinuous A (hA k)
  have hl (k : ι) : ‖l k‖ ≤ A := LinearMap.mkContinuous_norm_le _ hA0 _
  change ContDiff ℝ 4 (fun y ↦ ∑ k, l k y * l k y) ∧ ∀ (x : E) (i : ℕ), i ≤ 4 →
    ‖iteratedFDeriv ℝ i (fun y ↦ ∑ k, l k y * l k y) x‖ ≤ _
  refine ⟨ContDiff.sum fun k _ ↦ (l k).contDiff.mul (l k).contDiff, fun x i hi ↦ ?_⟩
  have h1 (k : ι) : ContDiff ℝ i fun y ↦ l k y * l k y := (l k).contDiff.mul (l k).contDiff
  rw [iteratedFDeriv_sum fun k _ ↦ h1 k, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ ?_).trans_eq (by
    rw [Finset.card_univ, nsmul_eq_mul]))
  have h2 (j : ℕ) (_ : j ≤ 4) : ‖iteratedFDerivWithin ℝ j (l k) univ x‖ ≤ A * (1 + ‖x‖) := by
    rw [iteratedFDerivWithin_univ]
    exact norm_iteratedFDeriv_clm_le (l k) (hl k) x j
  have h3 := norm_iteratedFDerivWithin_mul_le_of_le uniqueDiffOn_univ (l k).contDiff.contDiffOn
    (l k).contDiff.contDiffOn (mem_univ x) h2 h2 i hi
  rwa [iteratedFDerivWithin_univ] at h3

/-- The product of two functions of small multiples of two sums of squares. -/
private theorem norm_iteratedFDeriv_prod_le {F X : ℝ → ℝ} (hF : ContDiff ℝ 4 F)
    (hX : ContDiff ℝ 4 X) {q p : E → ℝ}
    (hq : ContDiff ℝ 4 q) (hp : ContDiff ℝ 4 p) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) {x : E} {D A B : ℝ}
    (hD : 1 ≤ D) (h1 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i q x‖ ≤ D)
    (h2 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i p x‖ ≤ D)
    (h3 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i F (a * q x)‖ ≤ A)
    (h4 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i X (b * p x)‖ ≤ B)
    (n : ℕ) (hn : n ≤ 4) :
    ‖iteratedFDeriv ℝ n (fun y ↦ F (a * q y) * X (b * p y)) x‖ ≤ 16 * (24 * A * D ^ 4) *
      (24 * B * D ^ 4) := by
  have key {G : ℝ → ℝ} (hG : ContDiff ℝ 4 G) {r : E → ℝ} (hr : ContDiff ℝ 4 r) {c K : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1)
      (h1 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i r x‖ ≤ D)
        (h3 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i G (c * r x)‖ ≤ K)
      (i : ℕ) (hi : i ≤ 4) : ‖iteratedFDerivWithin ℝ i (fun y ↦ G (c * r y)) univ x‖ ≤
        24 * K * D ^ 4 := by
    refine norm_iteratedFDerivWithin_comp_le_of_le uniqueDiffOn_univ hG
      (contDiff_const.mul hr).contDiffOn (mem_univ x) hD h3
      (fun j _ hj ↦ ?_) i hi
    have h5 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c) (i := j)
      (hr.of_le (by exact_mod_cast hj)).contDiffAt (x := x)
    simp only [smul_eq_mul] at h5
    rw [iteratedFDerivWithin_univ, h5, norm_smul, Real.norm_of_nonneg hc]
    calc _ ≤ 1 * D := mul_le_mul hc1 (h1 j hj) (norm_nonneg _) one_pos.le
      _ = D := one_mul D
  have h := norm_iteratedFDerivWithin_mul_le_of_le uniqueDiffOn_univ
    (hF.comp (contDiff_const.mul hq)).contDiffOn
    (hX.comp (contDiff_const.mul hp)).contDiffOn (mem_univ x) (key hF hq ha ha1 h1 h3)
    (key hX hp hb hb1 h2 h4) n hn
  rwa [iteratedFDerivWithin_univ] at h

/-- The arithmetic of the exponents. -/
private theorem final_bound {r H C B D D₀ : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3 * Real.exp (3 * H))
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hD₀ : 1 ≤ D₀) (hD : D = D₀ * r ^ 2) (i : ℕ) (hi : i ≤ 4) :
    r ^ i * (16 * (24 * (C * (1 + D)) * D ^ 4) * (24 * B * D ^ 4)) ≤ 18432 * C * B * D₀ ^ 9 *
      3 ^ 22 * Real.exp (66 * H) := by
  have hr0 : 0 < r := by linarith
  have hD1 : 1 ≤ D := by rw [hD]; exact one_le_mul_of_one_le_of_one_le hD₀ (one_le_pow₀ hr)
  have h1 : r ^ i ≤ r ^ 4 := pow_le_pow_right₀ hr hi
  have h2 : r ^ 22 ≤ 3 ^ 22 * Real.exp (66 * H) := by
    calc _ ≤ (3 * Real.exp (3 * H)) ^ 22 := pow_le_pow_left₀ hr0.le hr' _
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  calc _ ≤ r ^ 4 * (16 * (24 * (C * (D + D)) * D ^ 4) * (24 * B * D ^ 4)) := by
        refine mul_le_mul h1
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC) (by norm_num))
            (by positivity)) (by norm_num))
            (by positivity)) (by positivity) (by positivity)
    _ = 18432 * C * B * D₀ ^ 9 * r ^ 22 := by rw [hD]; ring
    _ ≤ 18432 * C * B * D₀ ^ 9 * (3 ^ 22 * Real.exp (66 * H)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

private theorem contDiff_cutoff {F χ : ℝ → ℝ} (hF : ContDiff ℝ 4 F) (hχ : ContDiff ℝ 4 χ)
    {q p : E → ℝ} (hq : ContDiff ℝ 4 q)
    (hp : ContDiff ℝ 4 p) (a b : ℝ) : ContDiff ℝ 4 fun y ↦ F (a * q y) * χ (b * p y) :=
  (hF.comp (contDiff_const.mul hq)).mul (hχ.comp (contDiff_const.mul hp))

/-- The cut-off test function: all derivatives, with the weight `(1 + r)^i`. -/
private theorem cutoff_bound {F χ : ℝ → ℝ} (hF : ContDiff ℝ 4 F) (hχ : ContDiff ℝ 4 χ) {C B : ℝ}
    (hC : 0 ≤ C)
    (hF' : ∀ y, 0 ≤ y → ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i F y‖ ≤ C * (1 + y))
    (hB : ∀ y, ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i χ y‖ ≤ B)
    (hχ0 : ∀ y, 2 ≤ y → χ y = 0) {q p : E → ℝ} {r H D₀ : ℝ} (hH : 0 ≤ H) (hq : ContDiff ℝ 4 q)
    (hp : ContDiff ℝ 4 p) (hq0 : ∀ x, 0 ≤ q x)
    (hr : 0 ≤ r) (hD₀ : 1 ≤ D₀) {x : E} (hpr : p x = r ^ 2)
    (h1 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i q x‖ ≤ D₀ * (1 + r) ^ 2)
    (h2 : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i p x‖ ≤ D₀ * (1 + r) ^ 2) (i : ℕ) (hi : i ≤ 4) :
    (1 + r) ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ F (Real.exp (-H) * q y) *
      χ (Real.exp (-(6 * H)) * p y)) x‖ ≤
      18432 * C * B * D₀ ^ 9 * 3 ^ 22 * Real.exp (66 * H) := by
  have ha : Real.exp (-H) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hb : Real.exp (-(6 * H)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 (by norm_num))
  by_cases h : Real.exp (-(6 * H)) * p x ≤ 3
  · have h3 : 1 + r ≤ 3 * Real.exp (3 * H) := by
      have h2 : r ^ 2 ≤ (2 * Real.exp (3 * H)) ^ 2 := by
        have h3 : Real.exp (6 * H) * Real.exp (-(6 * H)) = 1 := by rw [← Real.exp_add]; simp
        have h4 := mul_le_mul_of_nonneg_left h (Real.exp_pos (6 * H)).le
        rw [← mul_assoc, h3, one_mul, hpr] at h4
        rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 * H) = 6 * H by push_cast; ring]
        linarith [Real.exp_pos (6 * H)]
      have h5 := le_of_sq_le_sq h2 (by positivity)
      linarith [Real.one_le_exp (show 0 ≤ 3 * H by linarith)]
    have h6 := h1 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hq0 x)] at h6
    have hD := norm_iteratedFDeriv_prod_le hF hχ hq hp (Real.exp_pos _).le ha (Real.exp_pos _).le
      hb (x := x)
      (A := C * (1 + D₀ * (1 + r) ^ 2))
        (one_le_mul_of_one_le_of_one_le hD₀ (one_le_pow₀ (by linarith))) h1 h2
      (fun j hj ↦ (hF' _ (mul_nonneg (Real.exp_pos _).le (hq0 x)) j hj).trans
        (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ((mul_le_of_le_one_left (hq0 x) ha).trans h6)) hC)) (fun j hj ↦
          hB _ j hj) i hi
    exact (mul_le_mul_of_nonneg_left hD (by positivity)).trans
      (final_bound (by linarith) h3 hC hB0 hD₀ rfl i hi)
  · have h1 : (fun y ↦ F (Real.exp (-H) * q y) * χ (Real.exp (-(6 * H)) * p y)) =ᶠ[nhds x] fun _ ↦
      0 := by
      have h2 : Continuous fun y ↦ Real.exp (-(6 * H)) * p y := continuous_const.mul hp.continuous
      filter_upwards
        [h2.continuousAt.eventually (lt_mem_nhds (show (2 : ℝ) < _ by linarith [not_le.1 h]))] with
        y hy
      rw [hχ0 _ hy.le, mul_zero]
    rw [(h1.iteratedFDeriv ℝ i).eq_of_nhds]
    have h2 : ‖iteratedFDeriv ℝ i (fun _ : E ↦ (0 : ℝ)) x‖ = 0 := by simp
    rw [h2, mul_zero]
    positivity

end General

variable {d : ℕ}

/-- The space of one matrix, as the domain of `testNorm`. -/
private abbrev Lift (d : ℕ) := Fin 1 → Fin 1 → Mat d

/-- A linear functional of the entries. -/
private theorem entrySum_bounds (i : Fin d) {ξ : Vec d} (h : ∀ j, |ξ j| ≤ 1) :
    IsLinearMap ℝ (fun W : Lift d ↦ ∑ j, W 0 0 i j * ξ j) ∧ ∀ W : Lift d, |∑ j, W 0 0 i j * ξ j| ≤
      d * ‖W‖ := by
  refine ⟨⟨fun W V ↦ by simp [add_mul, Finset.sum_add_distrib], fun c W ↦ by
    simp [Finset.mul_sum, mul_assoc]⟩, fun W ↦ ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖W‖ fun j _ ↦
    ?_).trans_eq (by simp))
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (h j)).trans ?_
  exact ((Matrix.norm_entry_le_entrywise_sup_norm (W 0 0)).trans (norm_le_pi_norm (W 0) 0)).trans
    (norm_le_pi_norm W 0)

/-- The two quadratic forms and the bounds of their derivatives. -/
private theorem quadratic_bounds (hd : 1 ≤ d) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    ContDiff ℝ 4 (fun W : Lift d ↦ vecNorm (matVecMul (W 0 0) ξ) ^ 2) ∧
      ContDiff ℝ 4 (fun W : Lift d ↦ MatrixChaos.frobNorm (W 0 0) ^ 2) ∧
    ∀ (W : Lift d) (i : ℕ), i ≤ 4 →
      ‖iteratedFDeriv ℝ i (fun W : Lift d ↦ vecNorm (matVecMul (W 0 0) ξ) ^ 2) W‖ ≤ 16 * d ^ 4 *
        (1 + pgsemiFrob W) ^ 2 ∧
      ‖iteratedFDeriv ℝ i (fun W : Lift d ↦ MatrixChaos.frobNorm (W 0 0) ^ 2) W‖ ≤ 16 * d ^ 4 *
        (1 + pgsemiFrob W) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hξ1 (j : Fin d) : |ξ j| ≤ 1 := by
    have h1 := vecNorm_sq_eq_vecNormSq ξ
    rw [hξ, one_pow] at h1
    have h2 : ξ j * ξ j ≤ 1 := by
      rw [h1]
      exact Finset.single_le_sum (f := fun j ↦ ξ j * ξ j) (fun j _ ↦ mul_self_nonneg _)
        (Finset.mem_univ j)
    exact abs_le_one_iff_mul_self_le_one.2 h2
  have e1 : (fun W : Lift d ↦ vecNorm (matVecMul (W 0 0) ξ) ^ 2) =
      fun W ↦ ∑ i, (∑ j, W 0 0 i j * ξ j) * ∑ j, W 0 0 i j * ξ j := by
    funext W
    rw [vecNorm_sq_eq_vecNormSq]
    rfl
  have e2 : (fun W : Lift d ↦ MatrixChaos.frobNorm (W 0 0) ^ 2) = fun W ↦ ∑ k : Fin d × Fin d,
      (∑ j, W 0 0 k.1 j * (Pi.single k.2 1 : Vec d) j) * ∑ j, W 0 0 k.1 j *
        (Pi.single k.2 1 : Vec d) j := by
    funext W
    rw [MatrixChaos.frobNorm_sq_eq_sum_entries, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Pi.single_apply, sq]
  have hs (b : Fin d) (j : Fin d) : |(Pi.single b 1 : Vec d) j| ≤ 1 := by
    by_cases h : j = b
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  obtain ⟨s1, b1⟩ := sum_sq_bounds (fun i ↦ (entrySum_bounds i hξ1).1) (Nat.cast_nonneg d) fun i ↦
    (entrySum_bounds i hξ1).2
  obtain ⟨s2, b2⟩ := sum_sq_bounds (fun k : Fin d × Fin d ↦ (entrySum_bounds k.1 (hs k.2)).1)
    (Nat.cast_nonneg d)
    fun k ↦ (entrySum_bounds k.1 (hs k.2)).2
  rw [← e1] at s1 b1
  rw [← e2] at s2 b2
  refine ⟨s1, s2, fun W i hi ↦ ?_⟩
  have hW0 : 0 ≤ ‖W‖ := norm_nonneg W
  have hW : 1 + ‖W‖ ≤ 1 + pgsemiFrob W := by linarith [pglaw_norm_le_frob W]
  have h4 : (d : ℝ) * (1 + ‖W‖) ≤ d * (1 + pgsemiFrob W) :=
    mul_le_mul_of_nonneg_left hW (by positivity)
  have h7 : (0 : ℝ) ≤ d * (1 + ‖W‖) := by positivity
  have h5 : (d * (1 + ‖W‖)) * (d * (1 + ‖W‖)) ≤ (d * (1 + pgsemiFrob W)) *
    (d * (1 + pgsemiFrob W)) :=
    mul_le_mul h4 h4 h7 (h7.trans h4)
  constructor
  · refine (b1 W i hi).trans ?_
    rw [Fintype.card_fin]
    calc _ = (d : ℝ) * (16 * ((d * (1 + ‖W‖)) * (d * (1 + ‖W‖)))) := by ring
      _ ≤ d ^ 2 * (16 * ((d * (1 + pgsemiFrob W)) * (d * (1 + pgsemiFrob W)))) :=
          mul_le_mul (le_self_pow₀ hd1 (by norm_num)) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  · refine (b2 W i hi).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    calc _ = (d : ℝ) ^ 2 * (16 * ((d * (1 + ‖W‖)) * (d * (1 + ‖W‖)))) := by ring
      _ ≤ d ^ 2 * (16 * ((d * (1 + pgsemiFrob W)) * (d * (1 + pgsemiFrob W)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

/-- A bound of the norm `‖·‖_*` by the operator norms of the derivatives. -/
private theorem testNorm_le {g : Mat d → ℝ} {K : ℝ}
    (h : ∀ W : Lift d, ∀ i : ℕ, i ≤ 4 → (1 + pgsemiFrob W) ^ i *
      ‖iteratedFDeriv ℝ i (fun W : Lift d ↦ g (W 0 0)) W‖ ≤ K) :
    testNorm g ≤ ENNReal.ofReal K := by
  refine iSup_le fun l ↦ iSup_le fun W ↦ iSup_le fun V ↦
    ENNReal.ofReal_le_ofReal (le_trans ?_ (h W l (by omega)))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [pgsemi_frob_nonneg W]) _)
  have h1 := (iteratedFDeriv ℝ (l : ℕ) (fun W : Lift d ↦ g (W 0 0)) W).le_opNorm V.1
  refine h1.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg (V.1 i)) fun i _ ↦
    (pglaw_norm_le_frob (V.1 i)).trans (V.2 i)

/-- A smooth cutoff on the half line. -/
private theorem exists_cutoff : ∃ (χ : ℝ → ℝ) (B : ℝ), 0 ≤ B ∧ ContDiff ℝ 4 χ ∧
    (∀ y, ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i χ y‖ ≤ B) ∧
    (∀ y, 2 ≤ y → χ y = 0) ∧ ∀ v, 0 ≤ v → |χ v - 1| ≤ v := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB0, hB⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv (𝕜 := ℝ) χ.contDiff 4
  refine ⟨χ, B, hB0, χ.contDiff, fun y i hi ↦ hB i hi y,
    fun y hy ↦ χ.zero_of_le_dist (by rw [Real.dist_0_eq_abs]; exact hy.trans (le_abs_self _)),
      fun v hv0 ↦ ?_⟩
  rcases le_or_gt v 1 with h | h
  · rw [χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_of_nonneg hv0])]
    simpa using hv0
  · rw [abs_le]
    constructor <;> linarith [χ.nonneg (x := v), χ.le_one (x := v)]

/-- The cost of the cutoff at one matrix. -/
private theorem cutoff_cost {F χ : ℝ → ℝ} {C K H m y s : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hmH : 2 * m ≤ H) (hy : |F y| ≤ C * Real.exp (2 * m))
    (hs : 0 ≤ s) (hχ : ∀ v, 0 ≤ v → |χ v - 1| ≤ v) :
    |F y * χ (Real.exp (-(6 * H)) * s) - F y| ≤ (K + C) * Real.exp (-(5 * H)) * s := by
  have hv0 : 0 ≤ Real.exp (-(6 * H)) * s := by positivity
  rw [show F y * χ (Real.exp (-(6 * H)) * s) - F y = F y * (χ (Real.exp (-(6 * H)) * s) - 1) by
    ring, abs_mul]
  calc _ ≤ C * Real.exp (2 * m) * (Real.exp (-(6 * H)) * s) := mul_le_mul hy (hχ _ hv0)
         (abs_nonneg _) (by positivity)
    _ ≤ C * Real.exp H * (Real.exp (-(6 * H)) * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmH) hC) hv0
    _ = C * Real.exp (-(5 * H)) * s := by
        have : Real.exp H * Real.exp (-(6 * H)) = Real.exp (-(5 * H)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← this]; ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hs

/-- The smoothness of a function of one matrix from the lifted function. -/
private theorem contDiff_of_lift {g : Mat d → ℝ} (h : ContDiff ℝ 4 fun W : Lift d ↦ g (W 0 0))
    : ContDiff ℝ 4 g := by
  have hL : ContDiff ℝ 4 fun A : Mat d ↦ ((fun _ _ ↦ A : Lift d)) := contDiff_pi.2 fun _ ↦
    contDiff_pi.2 fun _ ↦ contDiff_id
  exact h.comp hL

private theorem frob_lift (W : Lift d) : pgsemiFrob W = MatrixChaos.frobNorm (W 0 0) := by
  rw [← pgsemiFrob_const (W 0 0)]
  congr 1
  funext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]

/-- **The test function of the matrices.** For `f` smooth with compact support there is, for each
unit vector `ξ`, a function `g` with `‖g‖_* ≤ C e^{66 H}` which differs from
`A ↦ f̂(e^{-H} |A ξ|^2)`, `f̂(y) = y f((log y - m) / σ)`, by at most `C e^{-5 H} |A|_F^2`. -/
theorem exists_matrix_test (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ H m σ : ℝ, 0 ≤ H → 1 ≤ σ → R * σ ≤ m → 2 * m ≤ H → ∀ ξ : Vec d,
      vecNorm ξ = 1 →
      ∃ g : Mat d → ℝ, ContDiff ℝ 4 g ∧ testNorm g ≤ ENNReal.ofReal (C * Real.exp (66 * H)) ∧
        ∀ A : Mat d, |g A - logTest f m σ (Real.exp (-H) * vecNorm (matVecMul A ξ) ^ 2)| ≤
          C * Real.exp (-(5 * H)) * MatrixChaos.frobNorm A ^ 2 := by
  obtain ⟨C, R, hC, hR, H1⟩ := exists_logTest_bounds hf hc
  obtain ⟨χ, B, hB0, hχ, hB, hχ0, hχ1⟩ := exists_cutoff
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD₀1 : (1 : ℝ) ≤ 16 * d ^ 4 := by have : (1 : ℝ) ≤ d ^ 4 := one_le_pow₀ hd1; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 18432 * C * B * (16 * d ^ 4) ^ 9 * 3 ^ 22 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + C, R, by positivity, hR, fun H m σ hH hσ hm hmH ξ hξ ↦ ?_⟩
  obtain ⟨s1, s2, -, s4⟩ := H1 m σ hσ hm
  obtain ⟨q1, q2, hq⟩ := quadratic_bounds hd hξ
  refine ⟨fun A ↦ logTest f m σ (Real.exp (-H) * vecNorm (matVecMul A ξ) ^ 2) *
    χ (Real.exp (-(6 * H)) * MatrixChaos.frobNorm A ^ 2),
    contDiff_of_lift (contDiff_cutoff s1 hχ q1 q2 _ _), ?_,
    fun A ↦ cutoff_cost hC.le hK0 hmH (s4 _ (by positivity)) (sq_nonneg _) hχ1⟩
  refine (testNorm_le (K := K * Real.exp (66 * H)) fun W i hi ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  rw [hK]
  exact cutoff_bound s1 hχ hC.le s2 hB hχ0 hH q1 q2 (fun _ ↦ sq_nonneg _)
    (pgsemi_frob_nonneg W) hD₀1 (by rw [frob_lift]) (fun j hj ↦ (hq W j hj).1)
    (fun j hj ↦ (hq W j hj).2) i hi

end ScalarMultifractal.Typical.Fluctuations
