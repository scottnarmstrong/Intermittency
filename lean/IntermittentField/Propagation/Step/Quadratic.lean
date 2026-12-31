module

public import IntermittentField.Propagation.Step.Taylor
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Proof.Recurrence.Sampling

/-! # The quadratic form of a multiplicative increment

For `x : Fin N → Fin r → Mat d` and `t : Fin N → Mat d`, the increment `x·t = (x_{ij} t_i)` is the
sum of the coordinate directions `pgstepDir x k a b` (the argument of `pgsemiL`), weighted by the
entries of `t`; so `D²f(x)[x·t, x·t]` is a quadratic form in the entries of `t`.

**Odd functionals of a symmetric independent increment.** If `X` is independent of `T`, and `T` has the same law as `−T`, then the mean of an odd function
`G (X, T)` vanishes (the terms of orders one and three in Step 5, `04:134`).
-/

public section

open Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- The direction `V_{kj} E_{ab}` in the copy `k` (zero in the other copies). -/
@[expose] def pgstepDir (x : Fin N → Fin r → Mat d) (k : Fin N) (a b : Fin d) :
    Fin N → Fin r → Mat d :=
  fun k' j ↦ if k' = k then x k' j * Matrix.single a b 1 else 0

/-- The increment `x·t` is the sum of the coordinate directions weighted by the entries of `t`. -/
theorem pgstep_mul_eq_sum_dir (x : Fin N → Fin r → Mat d) (t : Fin N → Mat d) :
    (fun k j ↦ x k j * t k) = ∑ k, ∑ a, ∑ b, t k a b • pgstepDir x k a b := by
  classical
  funext k j
  simp only [Finset.sum_apply, Pi.smul_apply, pgstepDir]
  have h : ∀ k0 : Fin N, ∑ a, ∑ b, t k0 a b • (if k = k0 then x k j * Matrix.single a b 1 else 0 :
      Mat d) = if k = k0 then x k j * t k0 else 0 := by
    intro k0
    by_cases hk : k = k0
    · subst hk
      simp only [ite_true]
      have : t k = ∑ a, ∑ b, t k a b • Matrix.single a b (1 : ℝ) := by
        ext i j'
        simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      conv_rhs => rw [this]
      simp only [Finset.mul_sum, Matrix.mul_smul]
    · simp [hk]
  simp_rw [h]
  simp

/-- `D²f(x)[x·t, x·t]` is a quadratic form in the entries of `t`. -/
theorem pgstep_second_eq_sum (f : (Fin N → Fin r → Mat d) → ℝ) (x : Fin N → Fin r → Mat d)
    (t : Fin N → Mat d) :
    fderiv ℝ (fderiv ℝ f) x (fun k j ↦ x k j * t k) (fun k j ↦ x k j * t k) =
      ∑ k, ∑ a, ∑ b, ∑ k', ∑ c, ∑ e, t k a b * t k' c e *
        fderiv ℝ (fderiv ℝ f) x (pgstepDir x k a b) (pgstepDir x k' c e) := by
  have h1 (u : Fin N → Fin r → Mat d) : fderiv ℝ (fderiv ℝ f) x (fun k j ↦ x k j * t k) u =
      ∑ k, ∑ a, ∑ b, t k a b * fderiv ℝ (fderiv ℝ f) x (pgstepDir x k a b) u := by
    rw [pgstep_mul_eq_sum_dir]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  have h2 (v : Fin N → Fin r → Mat d) : fderiv ℝ (fderiv ℝ f) x v (fun k j ↦ x k j * t k) =
      ∑ k', ∑ c, ∑ e, t k' c e * fderiv ℝ (fderiv ℝ f) x v (pgstepDir x k' c e) := by
    conv_lhs => rw [pgstep_mul_eq_sum_dir]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h1]
  simp only [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- The second derivative on two coordinate directions is bounded by `‖f‖*`. -/
theorem pgstep_second_dir_le {f : (Fin N → Fin r → Mat d) → ℝ} (hf : pgsemiNorm f ≠ ⊤)
    (x : Fin N → Fin r → Mat d) (k k' : Fin N) (a b c e : Fin d) :
    |fderiv ℝ (fderiv ℝ f) x (pgstepDir x k a b) (pgstepDir x k' c e)| ≤ (pgsemiNorm f).toReal := by
  let H : Fin 2 → Fin N → Fin r → Mat d := ![pgstepDir x k a b, pgstepDir x k' c e]
  have h := pgsemi_weighted_eval_le hf (by omega : 2 ≤ 4) x H
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
  have hd (k0 : Fin N) (a b : Fin d) : pgsemiFrob (pgstepDir x k0 a b) ≤ pgsemiFrob x :=
    pgsemi_frob_mul_single_le x k0 a b
  have hx := pgsemi_frob_nonneg x
  have hpos : 0 < (1 + pgsemiFrob x) ^ 2 := by positivity
  have h1 := hd k a b
  have h2 := hd k' c e
  have h3 : pgsemiFrob (H 0) * pgsemiFrob (H 1) ≤ (1 + pgsemiFrob x) ^ 2 := by
    have := mul_le_mul (h1.trans (by linarith : pgsemiFrob x ≤ 1 + pgsemiFrob x))
      (h2.trans (by linarith : pgsemiFrob x ≤ 1 + pgsemiFrob x)) (pgsemi_frob_nonneg _) (by positivity)
    simpa [H, sq] using this
  have : |fderiv ℝ (fderiv ℝ f) x (H 0) (H 1)| ≤ (pgsemiNorm f).toReal := by
    refine le_of_mul_le_mul_left (h.trans ?_) hpos
    exact mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg |>.trans_eq (by ring)
  simpa [H] using this

section
open MeasureTheory ProbabilityTheory

/-- A vector of independent symmetric components is symmetric. -/
theorem pgstep_identDistrib_neg {Ω ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, Neg (β i)] [∀ i, MeasurableNeg (β i)]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ∀ i, Ω → β i}
    (hT : ∀ i, Measurable (T i)) (hind : iIndepFun T μ)
    (hsym : ∀ i, IdentDistrib (fun ω ↦ -T i ω) (T i) μ μ) :
    IdentDistrib (fun ω i ↦ -T i ω) (fun ω i ↦ T i ω) μ μ := by
  have hneg : iIndepFun (fun i ω ↦ -T i ω) μ :=
    hind.comp (fun i x ↦ -x) (fun i ↦ measurable_neg)
  have e1 := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hT i).neg.aemeasurable)).1 hneg
  have e2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hT i).aemeasurable)).1 hind
  refine ⟨aemeasurable_pi_iff.2 fun i ↦ (hT i).neg.aemeasurable,
    aemeasurable_pi_iff.2 fun i ↦ (hT i).aemeasurable, ?_⟩
  refine e1.trans (Eq.trans ?_ e2.symm)
  congr 1
  funext i
  exact (hsym i).map_eq

/-- The mean of an odd function of `(X, T)` vanishes when `X ⟂ T` and `T` is symmetric. -/
theorem pgstep_integral_odd {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSpace β] [Neg β] [MeasurableNeg β]
    {X : Ω → α} {T : Ω → β} (hX : Measurable X) (hT : Measurable T) (hind : IndepFun X T μ)
    (hsym : IdentDistrib (fun ω ↦ -T ω) T μ μ) {G : α × β → ℝ}
    (hG : MeasureTheory.StronglyMeasurable G) (hodd : ∀ x t, G (x, -t) = -G (x, t))
    (hi : Integrable (fun ω ↦ G (X ω, T ω)) μ) : ∫ ω, G (X ω, T ω) ∂μ = 0 := by
  rw [AnomalousScaling.Proof.recurrence_integral_indepFun hX.aemeasurable hT.aemeasurable hind hG hi]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  have h1 : ∫ ω', G (X ω, T ω') ∂μ = ∫ ω', G (X ω, -T ω') ∂μ :=
    ((hsym.comp (hG.comp_measurable (measurable_prodMk_left (x := X ω))).measurable).integral_eq).symm
  simp only [hodd, integral_neg] at h1
  simp only [Pi.zero_apply]
  linarith

end

end IntermittentField
