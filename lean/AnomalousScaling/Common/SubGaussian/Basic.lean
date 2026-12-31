module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

/-!
# The sub-Gaussian norm

AZ, Section 3.1: `‖X‖_{ψ₂} = inf {t > 0 : E exp (X² / t²) ≤ 2}`, with values in `[0, ∞]`
(the infimum of the empty set is `∞`). For a random vector or matrix `X` it is the norm of `|X|`
(AZ, Section 5): here `|·|` is the norm `‖·‖` of the carrier of `X`. A carrier whose `‖·‖` is not
AZ's `|·|` (a Pi type has the sup norm) is used through the function `fun ω => |X ω|`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AnomalousScaling.SubGaussian

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The sub-Gaussian norm `‖X‖_{ψ₂}` of `X` under `μ`. -/
@[expose] noncomputable def psi2Norm [Norm E] (X : Ω → E) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 < t)
    (_ : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / t ^ 2)) ∂μ ≤ 2), ENNReal.ofReal t

/-- An admissible scale bounds the norm. -/
theorem psi2Norm_le_of_lintegral_le [Norm E] {X : Ω → E} {t : ℝ} (ht : 0 < t)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / t ^ 2)) ∂μ ≤ 2) :
    psi2Norm X μ ≤ ENNReal.ofReal t :=
  iInf_le_of_le t (iInf_le_of_le ht (iInf_le _ h))

/-- To bound an extended number by `f 0`, it suffices to bound it by `f ε` for all `ε > 0`. -/
theorem le_ofReal_of_forall_pos {x : ℝ≥0∞} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal (f ε)) : x ≤ ENNReal.ofReal (f 0) :=
  ge_of_tendsto (((ENNReal.continuous_ofReal.comp hf).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_mem_nhdsWithin.mono h)

/-- To bound `x` by `C a`, it suffices to bound it by `C b` for every finite `b > a`. -/
theorem le_ofReal_mul_of_forall_gt {x a : ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (h : ∀ b : ℝ, 0 < b → a < ENNReal.ofReal b → x ≤ ENNReal.ofReal (C * b)) :
    x ≤ ENNReal.ofReal C * a := by
  have hC' : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hC') (.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  rcases eq_or_ne d ⊤ with rfl | hdt
  · exact le_top
  have := h _ (ENNReal.toReal_pos (pos_of_gt hd).ne' hdt) (by rwa [ENNReal.ofReal_toReal hdt])
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hdt, mul_comm] at this
  exact (ENNReal.div_le_iff_le_mul (.inl hC') (.inl ENNReal.ofReal_ne_top)).2 this

section Norm

variable [NormedAddCommGroup E] [NormedAddCommGroup F] {X Y : Ω → E} {b : ℝ}

/-- Every scale strictly above the norm is admissible. -/
theorem lintegral_exp_sq_le_two_of_lt (h : psi2Norm X μ < ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / b ^ 2)) ∂μ ≤ 2 := by
  simp only [psi2Norm, iInf_lt_iff] at h
  obtain ⟨t, ht, hX, htb⟩ := h
  have htb' : t ≤ b := (ENNReal.ofReal_lt_ofReal_iff'.1 htb).1.le
  refine le_trans (lintegral_mono fun ω => ?_) hX
  gcongr

/-- A finite norm plus any positive number is an admissible scale. -/
theorem lintegral_exp_sq_le_two_of_ne_top (h : psi2Norm X μ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / ((psi2Norm X μ).toReal + ε) ^ 2)) ∂μ ≤ 2 := by
  refine lintegral_exp_sq_le_two_of_lt ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal h]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- Monotonicity under `‖X‖ ≤ ‖Y‖` almost everywhere. -/
theorem psi2Norm_mono_ae {Y : Ω → F} (h : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ ‖Y ω‖) :
    psi2Norm X μ ≤ psi2Norm Y μ := by
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hY => ?_
  refine psi2Norm_le_of_lintegral_le ht (le_trans (lintegral_mono_ae ?_) hY)
  filter_upwards [h] with ω hω
  gcongr

theorem psi2Norm_congr_norm_ae {Y : Ω → F} (h : ∀ᵐ ω ∂μ, ‖X ω‖ = ‖Y ω‖) :
    psi2Norm X μ = psi2Norm Y μ :=
  le_antisymm (psi2Norm_mono_ae (h.mono fun _ e => e.le))
    (psi2Norm_mono_ae (h.mono fun _ e => e.ge))

theorem psi2Norm_congr_ae (h : X =ᵐ[μ] Y) : psi2Norm X μ = psi2Norm Y μ :=
  psi2Norm_congr_norm_ae (h.mono fun _ e => congrArg norm e)

/-- The norm of a vector- or matrix-valued variable is the norm of `‖X‖`. -/
theorem psi2Norm_norm (X : Ω → E) : psi2Norm (fun ω => ‖X ω‖) μ = psi2Norm X μ :=
  psi2Norm_congr_norm_ae (.of_forall fun _ => norm_norm _)

/-- A scale at or above the norm is admissible. -/
theorem lintegral_exp_sq_le_two_of_le (hX : AEStronglyMeasurable X μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / b ^ 2)) ∂μ ≤ 2 := by
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / (b + 1 / (n + 1)) ^ 2))
  have hf (n : ℕ) : ∫⁻ ω, f n ω ∂μ ≤ 2 := by
    refine lintegral_exp_sq_le_two_of_lt (h.trans_lt ?_)
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hlim (ω : Ω) : Tendsto (fun n => f n ω) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / b ^ 2)))) := by
    have hs : Tendsto (fun n : ℕ => b + 1 / ((n : ℝ) + 1)) atTop (𝓝 b) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add b
    exact ENNReal.tendsto_ofReal
      ((tendsto_const_nhds.div (hs.pow 2) (pow_ne_zero 2 hb.ne')).rexp)
  have hm (n : ℕ) : AEMeasurable (f n) μ := by
    have := hX.norm.aemeasurable
    fun_prop
  calc _ = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂μ :=
        lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂μ) atTop := lintegral_liminf_le' hm
    _ ≤ 2 := liminf_le_of_frequently_le' (Frequently.of_forall hf)

theorem psi2Norm_zero [IsProbabilityMeasure μ] : psi2Norm (fun _ : Ω => (0 : E)) μ = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← ENNReal.ofReal_zero]
  refine le_ofReal_of_forall_pos (f := id) continuous_id fun ε hε =>
    psi2Norm_le_of_lintegral_le hε ?_
  simp

/-- The triangle inequality. -/
theorem psi2Norm_add_le (hX : AEStronglyMeasurable X μ) :
    psi2Norm (fun ω => X ω + Y ω) μ ≤ psi2Norm X μ + psi2Norm Y μ := by
  by_cases hXt : psi2Norm X μ = ⊤
  · simp [hXt]
  by_cases hYt : psi2Norm Y μ = ⊤
  · simp [hYt]
  set a := (psi2Norm X μ).toReal with ha
  set c := (psi2Norm Y μ).toReal with hc
  have hsum : psi2Norm X μ + psi2Norm Y μ = ENNReal.ofReal (a + 0 + (c + 0)) := by
    rw [add_zero, add_zero, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hXt, ENNReal.ofReal_toReal hYt]
  rw [hsum]
  refine le_ofReal_of_forall_pos (f := fun ε => a + ε + (c + ε)) (by fun_prop) fun ε hε => ?_
  have h1 := lintegral_exp_sq_le_two_of_ne_top hXt hε
  have h2 := lintegral_exp_sq_le_two_of_ne_top hYt hε
  rw [← ha] at h1
  rw [← hc] at h2
  have hs : 0 < a + ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
  have ht : 0 < c + ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
  generalize a + ε = s at h1 hs ⊢
  generalize c + ε = t at h2 ht ⊢
  refine psi2Norm_le_of_lintegral_le (add_pos hs ht) ?_
  set w := s / (s + t) with hw
  set v := t / (s + t) with hv
  have hw0 : 0 ≤ w := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hwv : w + v = 1 := by rw [hw, hv, ← add_div, div_self (add_pos hs ht).ne']
  have hpt (ω : Ω) : Real.exp (‖X ω + Y ω‖ ^ 2 / (s + t) ^ 2) ≤
      w * Real.exp (‖X ω‖ ^ 2 / s ^ 2) + v * Real.exp (‖Y ω‖ ^ 2 / t ^ 2) := by
    have hq : ‖X ω + Y ω‖ / (s + t) ≤ w * (‖X ω‖ / s) + v * (‖Y ω‖ / t) := by
      have : w * (‖X ω‖ / s) + v * (‖Y ω‖ / t) = (‖X ω‖ + ‖Y ω‖) / (s + t) := by
        rw [hw, hv]
        field_simp
      rw [this]
      gcongr
      exact norm_add_le _ _
    have hsq := (pow_le_pow_left₀ (by positivity) hq 2).trans
      ((Even.convexOn_pow (𝕜 := ℝ) even_two).2 (Set.mem_univ (‖X ω‖ / s))
        (Set.mem_univ (‖Y ω‖ / t)) hw0 hv0 hwv)
    simp only [div_pow, smul_eq_mul] at hsq
    exact (Real.exp_le_exp.2 hsq).trans
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hw0 hv0 hwv)
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / s ^ 2))) μ := by
    have := hX.norm.aemeasurable
    fun_prop
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal w * ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / s ^ 2)) +
          ENNReal.ofReal v * ENNReal.ofReal (Real.exp (‖Y ω‖ ^ 2 / t ^ 2)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        dsimp only
        rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hv0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ ENNReal.ofReal w * 2 + ENNReal.ofReal v * 2 := by
        rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = 2 := by
        rw [← add_mul, ← ENNReal.ofReal_add hw0 hv0, hwv, ENNReal.ofReal_one, one_mul]

/-- The triangle inequality for a finite sum. -/
theorem psi2Norm_sum_le [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {X : ι → Ω → E}
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) :
    psi2Norm (fun ω => ∑ i ∈ s, X i ω) μ ≤ ∑ i ∈ s, psi2Norm (X i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psi2Norm_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hX
    exact (psi2Norm_add_le hX.1).trans (add_le_add_right (ih hX.2) _)

end Norm

section Smul

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [IsProbabilityMeasure μ]

private theorem psi2Norm_const_smul_le (c : ℝ) (X : Ω → E) :
    psi2Norm (fun ω => c • X ω) μ ≤ ENNReal.ofReal |c| * psi2Norm X μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [psi2Norm_zero]
  have hc' : 0 < |c| := abs_pos.2 hc
  refine le_ofReal_mul_of_forall_gt hc' fun b hb h => ?_
  refine psi2Norm_le_of_lintegral_le (mul_pos hc' hb) ?_
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (lintegral_exp_sq_le_two_of_lt h)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc'.ne')]

/-- Homogeneity: `‖c X‖_{ψ₂} = |c| ‖X‖_{ψ₂}`. -/
theorem psi2Norm_const_smul (c : ℝ) (X : Ω → E) :
    psi2Norm (fun ω => c • X ω) μ = ENNReal.ofReal |c| * psi2Norm X μ := by
  refine le_antisymm (psi2Norm_const_smul_le c X) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h := psi2Norm_const_smul_le (μ := μ) c⁻¹ (fun ω => c • X ω)
  simp only [inv_smul_smul₀ hc] at h
  calc _ ≤ ENNReal.ofReal |c| * (ENNReal.ofReal |c⁻¹| * psi2Norm (fun ω => c • X ω) μ) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c), abs_inv,
          mul_inv_cancel₀ (abs_ne_zero.2 hc), ENNReal.ofReal_one, one_mul]

end Smul

end AnomalousScaling.SubGaussian
