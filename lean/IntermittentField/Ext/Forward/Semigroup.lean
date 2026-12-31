module

public import IntermittentField.Ext.Forward.Operator
public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Propagation.Law.Smooth
import IntermittentField.Propagation.Law.Time
import IntermittentField.Propagation.Semigroup.Law
import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Semigroup.Regularity
import IntermittentField.Propagation.Semigroup.SmallTime
import IntermittentField.Propagation.Step.Step23

/-! # The Brownian semigroup as a solution of the backward equation

The covariance generator of right multiplication is an operator of `fwdOp` type, and `𝒫_σ f` has weighted
bounds and satisfies `𝒫_{σ+δ} f = 𝒫_σ f + δ 𝓛 𝒫_σ f + O(δ^{3/2})`, uniformly on bounded time intervals.
-/

public section

open MeasureTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- The coefficients `Ĉ_{abce} / 2` of the generator. -/
@[expose] noncomputable def fwdCoef (d N : ℕ) (p : Fin N × Fin d × Fin d × Fin d × Fin d) : ℝ :=
  1 / 2 * MatrixChaos.chat d p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

/-- Right multiplication of the copy `i` by `E_{ab}`. -/
@[expose] noncomputable def fwdDir (r : ℕ) (i : Fin N) (a b : Fin d) :
    (Fin N → Fin r → Mat d) →L[ℝ] (Fin N → Fin r → Mat d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V k j ↦ if k = i then V k j * Matrix.single a b 1 else 0
      map_add' := fun V W ↦ by
        funext k j
        by_cases h : k = i
        · simp only [h, ite_true, Pi.add_apply, Matrix.add_mul]
        · simp only [h, ite_false, Pi.add_apply, add_zero]
      map_smul' := fun c V ↦ by
        funext k j
        by_cases h : k = i
        · simp only [h, ite_true, Pi.smul_apply, Matrix.smul_mul, RingHom.id_apply]
        · simp only [h, ite_false, Pi.smul_apply, smul_zero, RingHom.id_apply] }

/-- The covariance generator is a second order operator with linear coefficients. -/
theorem pgsemiL_eq_fwdOp (f : (Fin N → Fin r → Mat d) → ℝ) :
    pgsemiL f = fwdOp (fwdCoef d N) (fun p ↦ fwdDir r p.1 p.2.1 p.2.2.1)
      (fun p ↦ fwdDir r p.1 p.2.2.2.1 p.2.2.2.2) f := by
  funext V
  simp only [pgsemiL, fwdOp, fwdCoef, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rfl

private theorem fwd_frob_le_norm : ∃ c : ℝ, 0 ≤ c ∧
    ∀ V : Fin N → Fin r → Mat d, pgsemiFrob V ≤ c * ‖V‖ := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : Fin N → Fin r → Mat d) 1).exists_bound_of_continuousOn
    pgstep_frob_continuous.continuousOn
  have h0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨c, h0, fun V ↦ ?_⟩
  by_cases hV : ‖V‖ = 0
  · rw [norm_eq_zero.1 hV]
    have := pgsemi_frob_smul (0 : ℝ) (0 : Fin N → Fin r → Mat d)
    simpa using this.le
  · have h1 := hc (‖V‖⁻¹ • V) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hV])
    have hp : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hV)
    rw [Real.norm_of_nonneg (pgsemi_frob_nonneg _), pgsemi_frob_smul,
      abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp] at h1
    linarith

/-- A function of class `C⁴` with finite weighted norm has weighted bounds, linearly in the norm. -/
theorem exists_fwdBound_of_pgsemiNorm (d N r : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ f : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 f → ∀ M : ℝ, 0 ≤ M →
      pgsemiNorm f ≤ ENNReal.ofReal M → FwdBound (c * M) f := by
  obtain ⟨c, hc, hfr⟩ := fwd_frob_le_norm (d := d) (N := N) (r := r)
  refine ⟨(1 + c) ^ 2, by positivity, fun f hf M hM hn ↦
    ⟨hf.of_le (by norm_num), fun i hi V ↦ ?_⟩⟩
  have hn' : pgsemiNorm f ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
  have hnM : (pgsemiNorm f).toReal ≤ M := ENNReal.toReal_le_of_le_ofReal hM hn
  have hw : 0 < (1 + ‖V‖) ^ i := by positivity
  rw [← le_div_iff₀' hw]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun H ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hw, Real.norm_eq_abs]
  calc
    _ ≤ (1 + pgsemiFrob V) ^ i * |iteratedFDeriv ℝ i f V H| := by
      gcongr
      exact pglaw_norm_le_frob V
    _ ≤ (pgsemiNorm f).toReal * ∏ k, pgsemiFrob (H k) :=
      pgsemi_weighted_eval_le hn' (by omega) V H
    _ ≤ M * ∏ k, ((1 + c) * ‖H k‖) := by
      refine mul_le_mul hnM (Finset.prod_le_prod₀ (fun _ _ ↦ pgsemi_frob_nonneg _) fun k _ ↦ ?_)
        (Finset.prod_nonneg fun _ _ ↦ pgsemi_frob_nonneg _) hM
      exact (hfr _).trans (by nlinarith [norm_nonneg (H k)])
    _ = (1 + c) ^ i * M * ∏ k, ‖H k‖ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    _ ≤ (1 + c) ^ 2 * M * ∏ k, ‖H k‖ := by
      gcongr
      exact le_add_of_nonneg_right hc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Mat d}

/-- Weighted bounds for `𝒫_σ f` and its short-time expansion, uniformly for `σ + δ ≤ S`. -/
theorem exists_pgsemiP_bounds (hd : 2 ≤ d) (hN : N ≤ 2)
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (S : ℝ≥0)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ B K : ℝ, (∀ σ ≤ S, FwdBound B (pgsemiP hG σ f)) ∧
      ∀ σ δ, σ + δ ≤ S → ∀ V, |pgsemiP hG (σ + δ) f V - pgsemiP hG σ f V -
        (δ : ℝ) * pgsemiL (pgsemiP hG σ f) V| ≤ K * ((δ : ℝ) * √(δ : ℝ)) := by
  have hn : pgsemiNorm f ≠ ∞ := pglaw_norm_ne_top hf hc
  obtain ⟨C₁, hC₁, H₁⟩ := pgsemi_contDiff_norm_le d hd S
  obtain ⟨C₂, hC₂, H₂⟩ := pgsemi_sub_generator_le d hd S
  obtain ⟨c, -, H₃⟩ := exists_fwdBound_of_pgsemiNorm d N r
  let M := C₁ * (pgsemiNorm f).toReal
  have hM : 0 ≤ M := mul_nonneg hC₁.le ENNReal.toReal_nonneg
  have hb (σ : ℝ≥0) (hσ : σ ≤ S) : pgsemiNorm (pgsemiP hG σ f) ≤ ENNReal.ofReal M := by
    refine (H₁ hN hG σ hσ hf hn).2.trans_eq ?_
    rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_toReal hn]
  refine ⟨c * M, C₂ * M, fun σ hσ ↦ H₃ _ (H₁ hN hG σ hσ hf hn).1 M hM (hb σ hσ),
    fun σ δ hσδ V ↦ ?_⟩
  have hσ : σ ≤ S := le_self_add.trans hσδ
  have hadd : pgsemiP hG (σ + δ) f = pgsemiP hG δ (pgsemiP hG σ f) := by
    rw [add_comm]
    exact pgsemi_add hd hG δ σ (pglaw_measurable hf.continuous) (pgsemi_abs_le_norm hn)
  have hn' : pgsemiNorm (pgsemiP hG σ f) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb σ hσ)
  have hpow : (δ : ℝ) ^ ((3 : ℝ) / 2) = (δ : ℝ) * √(δ : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg δ.coe_nonneg zero_le_one (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hadd, ← hpow]
  refine (H₂ hN hG δ (le_add_self.trans hσδ) (H₁ hN hG σ hσ hf hn).1 hn' V).trans ?_
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hM (hb σ hσ)

end IntermittentField
