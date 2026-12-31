module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # Second order operators with linear coefficients

The operator `f ↦ ∑ i, c i * D²f(x)[b i x, b' i x]` on a finite-dimensional space, and the
cutoff of a function with weighted derivative bounds, as in the proof of *Matrix multiplicative
chaos*, Proposition 2.9 (`06-pf-brownian.tex:38`).
-/

public section

open Filter Topology

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The operator `f ↦ ∑ i, c i * D²f(x)[b i x, b' i x]`. -/
@[expose] noncomputable def fwdOp (c : ι → ℝ) (b b' : ι → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, c i * fderiv ℝ (fderiv ℝ f) x (b i x) (b' i x)

/-- `f` is of class `C²` and `(1 + |x|)^i |D^i f(x)| ≤ B` for `i ≤ 2`. -/
@[expose] def FwdBound (B : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ i ≤ 2, ∀ x, (1 + ‖x‖) ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ B

private theorem fwd_hess_norm (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- The operator maps `C²` functions to continuous functions. -/
theorem continuous_fwdOp (c : ι → ℝ) (b b' : ι → E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fwdOp c b b' f) := by
  have hH : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((hH.clm_apply (b i).continuous).clm_apply (b' i).continuous)

/-- The operator is bounded by the weighted size of the second derivative. -/
theorem abs_fwdOp_le (c : ι → ℝ) (b b' : ι → E →L[ℝ] E) (f : E → ℝ) (x : E) :
    |fwdOp c b b' f x| ≤
      (∑ i, |c i| * (‖b i‖ * ‖b' i‖)) * ((1 + ‖x‖) ^ 2 * ‖iteratedFDeriv ℝ 2 f x‖) := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hx : ‖x‖ ≤ 1 + ‖x‖ := by linarith
  have h1 : ‖b i x‖ ≤ ‖b i‖ * (1 + ‖x‖) :=
    ((b i).le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h2 : ‖b' i x‖ ≤ ‖b' i‖ * (1 + ‖x‖) :=
    ((b' i).le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  rw [← Real.norm_eq_abs, ← fwd_hess_norm]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖b i x‖ * ‖b' i x‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * (‖b i‖ * (1 + ‖x‖)) * (‖b' i‖ * (1 + ‖x‖)) := by gcongr
    _ = _ := by ring

/-- Functions with weighted bounds have a bounded image. -/
theorem FwdBound.abs_fwdOp_le {B : ℝ} {f : E → ℝ} (hf : FwdBound B f) (c : ι → ℝ)
    (b b' : ι → E →L[ℝ] E) (x : E) :
    |fwdOp c b b' f x| ≤ (∑ i, |c i| * (‖b i‖ * ‖b' i‖)) * B :=
  (IntermittentField.abs_fwdOp_le c b b' f x).trans
    (mul_le_mul_of_nonneg_left (hf.2 2 le_rfl x) (by positivity))

/-- Functions with weighted bounds are bounded. -/
theorem FwdBound.abs_le {B : ℝ} {f : E → ℝ} (hf : FwdBound B f) (x : E) : |f x| ≤ B := by
  simpa using hf.2 0 (by omega) x

/-- A compactly supported `C²` function has weighted bounds. -/
theorem exists_fwdBound {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ FwdBound B f := by
  have h (i : Fin 3) : ∃ B : ℝ, ∀ x, ‖(1 + ‖x‖) ^ (i : ℕ) • iteratedFDeriv ℝ (i : ℕ) f x‖ ≤ B := by
    have hi : ((i : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h1 : Continuous (iteratedFDeriv ℝ (i : ℕ) f) := hf.continuous_iteratedFDeriv hi
    have h2 : Continuous fun x : E ↦ (1 + ‖x‖) ^ (i : ℕ) := by fun_prop
    have h3 : HasCompactSupport (iteratedFDeriv ℝ (i : ℕ) f) := hc.iteratedFDeriv _
    exact (h2.smul h1).bounded_above_of_compact_support h3.smul_left
  choose B hB using h
  refine ⟨∑ i, |B i|, by positivity, hf, fun i hi x ↦ ?_⟩
  have h1 := hB ⟨i, by omega⟩ x
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  exact (h1.trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j ↦ |B j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))

/-- Cutoff: a function with weighted bounds is a pointwise limit of compactly supported `C²`
functions, with convergence of the operator and with common bounds. -/
theorem FwdBound.exists_cutoff [FiniteDimensional ℝ E] {B : ℝ} {f : E → ℝ} (hf : FwdBound B f) :
    ∃ (C : ℝ) (g : ℕ → E → ℝ), (∀ n, FwdBound C (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      ∀ x, ∀ᶠ n in atTop, g n =ᶠ[𝓝 x] f := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨A, hA, hχ⟩ := exists_fwdBound (χ.contDiff (n := 2)) χ.hasCompactSupport
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf.abs_le 0)
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 < a n := by positivity
  have ha1 (n : ℕ) : a n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  let θ (n : ℕ) (x : E) : ℝ := χ (a n • x)
  have hθ (n : ℕ) : FwdBound A (θ n) := by
    refine ⟨χ.contDiff.comp (contDiff_const_smul _), fun i hi x ↦ ?_⟩
    have h : iteratedFDeriv ℝ i (θ n) x = a n ^ i • iteratedFDeriv ℝ i χ (a n • x) :=
      congrFun (iteratedFDeriv_comp_const_smul (i := i) (a n) χ.contDiff) x
    rw [h, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ i)
      (norm_nonneg _)) (hχ.2 i hi (a n • x))
    rw [norm_smul, Real.norm_of_nonneg (ha n).le]
    nlinarith [ha1 n]
  refine ⟨4 * A * B, fun n x ↦ θ n x * f x, fun n ↦ ⟨(hθ n).1.mul hf.1, fun i hi x ↦ ?_⟩,
    fun n ↦ ?_, fun x ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (hθ n).1 hf.1 x
      (by exact_mod_cast hi)) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have h1 := (hθ n).2 j (hji.trans hi) x
        have h2 := hf.2 (i - j) ((Nat.sub_le _ _).trans hi) x
        calc
          _ = (i.choose j : ℝ) * (((1 + ‖x‖) ^ j * ‖iteratedFDeriv ℝ j (θ n) x‖) *
              ((1 + ‖x‖) ^ (i - j) * ‖iteratedFDeriv ℝ (i - j) f x‖)) := by
            rw [← pow_mul_pow_sub (1 + ‖x‖) hji]; ring
          _ ≤ _ := by gcongr
      _ = 2 ^ i * (A * B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      _ ≤ 2 ^ 2 * (A * B) := by gcongr; norm_num
      _ = _ := by ring
  · have : HasCompactSupport (θ n) := χ.hasCompactSupport.comp_smul (ha n).ne'
    exact this.mul_right
  · obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have hx : ‖a n • x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (ha n).le, inv_mul_lt_one₀ (by positivity)]
      have : (m : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have ho : {y : E | ‖a n • y‖ < 1} ∈ 𝓝 x :=
      (isOpen_lt (continuous_norm.comp (continuous_const_smul _)) continuous_const).mem_nhds hx
    filter_upwards [ho] with y hy
    have : θ n y = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact le_of_lt hy)
    rw [this, one_mul]

end IntermittentField
