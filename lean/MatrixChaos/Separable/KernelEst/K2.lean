module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Separable.KernelEst.Log
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MatrixChaos.Kernel.K2
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness and exact cutoff identities for (K2) kernels

A (K2) kernel `κ₀ φ * φ̃` is smooth, compactly supported, with bounded derivatives of every
order. Since it vanishes outside the unit ball, `K_t(x, y)` stops growing at the time
`log(1/|x - y|)` (`sections/10-pf-noise.tex:10, 24`). Nonnegativity and the vanishing of `k₀`
itself are in `MatrixChaos.Kernel.K2`. -/

public section

open MeasureTheory Set Metric
open scoped NNReal Convolution

namespace MatrixChaos.Separable

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}

/-- A (K2) kernel is smooth. -/
theorem contDiff_of_satisfiesK2 (h : SatisfiesK2 k₀ κ₀ φ) : ContDiff ℝ (⊤ : ℕ∞) k₀ := by
  obtain ⟨-, hφ, hc, -, -, -, hk⟩ := h
  have hconv : ContDiff ℝ (⊤ : ℕ∞)
      (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun y => φ (-y)) :=
    HasCompactSupport.contDiff_convolution_right _ (hc.comp_homeomorph (Homeomorph.neg _))
      hφ.continuous.locallyIntegrable (hφ.comp contDiff_neg)
  have heq : k₀ = fun z => κ₀ * (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun y => φ (-y)) z :=
    funext fun z => by simp [hk, convolution_def, neg_sub]
  rw [heq]
  exact contDiff_const.mul hconv

/-- A (K2) kernel has compact support. -/
theorem hasCompactSupport_of_satisfiesK2 (h : SatisfiesK2 k₀ κ₀ φ) : HasCompactSupport k₀ :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun _ hz =>
    Kernel.k2_eq_zero h (le_of_lt (by simpa using hz))


/-- The exact cutoff identity: if `|x - y| ≥ e^{-r}` then `K_t(x, y) = K_r(x, y)` for all
`t ≥ r`. -/
theorem kernelK_eq_of_satisfiesK2 (h : SatisfiesK2 k₀ κ₀ φ) {r t : ℝ≥0} (hrt : r ≤ t)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : Real.exp (-r) ≤ ‖x - y‖) :
    kernelK k₀ t x y = kernelK k₀ r x y := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hrt
  rw [kernelK_add (contDiff_of_satisfiesK2 h).continuous, add_eq_left]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans (by simp)
  rw [uIcc_of_le u.coe_nonneg] at hs
  refine Kernel.k2_eq_zero h ?_
  rw [← smul_sub, smul_smul, ← Real.exp_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hxy (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith [hs.1])

/-- `K_t(x, y) = 0` if `|x - y| ≥ 1`. -/
theorem kernelK_eq_zero_of_satisfiesK2 (h : SatisfiesK2 k₀ κ₀ φ) (t : ℝ≥0)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : 1 ≤ ‖x - y‖) : kernelK k₀ t x y = 0 := by
  rw [kernelK_eq_of_satisfiesK2 h (zero_le (a := t)) (by simpa using hxy)]
  simp [kernelK]

/-- For a (K2) kernel, `0 ≤ K_t(x, y) ≤ κ₀ t`. -/
theorem kernelK_mem_Icc_of_satisfiesK2 (h : SatisfiesK2 k₀ κ₀ φ) (t : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) : kernelK k₀ t x y ∈ Icc 0 (κ₀ * t) := by
  refine ⟨intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ => Kernel.k2_nonneg h _, ?_⟩
  rw [← Kernel.k2_apply_zero h]
  exact (le_abs_self _).trans (abs_kernelK_le (Kernel.k2_isPosDefKernel h) t x y)

/-- `t ↦ K_t(x, y)` is nondecreasing if `k₀ ≥ 0` (`sections/08-pf-separable.tex:35`). -/
theorem monotone_kernelK (hk : Continuous k₀) (h0 : ∀ z, 0 ≤ k₀ z)
    (x y : EuclideanSpace ℝ (Fin d)) : Monotone fun t : ℝ≥0 => kernelK k₀ t x y := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  dsimp only
  rw [kernelK_add hk]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg u.coe_nonneg fun _ _ => h0 _)

end MatrixChaos.Separable
