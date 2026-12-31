module

public import IntermittentField.Frozen.Defs.IsInviscidLimit
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Inviscid.Limit.Uniform
public import LagrangianIntermittency.Frozen.Defs.continuousSolution

import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Ext.Scale.FaceH1
import IntermittentField.Inviscid.Limit.Dict
import LagrangianIntermittency.Paths.Measurable.Solution

/-!
# The selection supremum

`sections/12-paths.tex:24-28` and `:38`. The supremum of `‖u^t - u^{t'}‖_{L^∞(□_m)}` over the viscosities `t, t' ≤ ν`
(`ivlim_osc`, the variable of *The intermittent field*, Theorem 3.1) bounds, everywhere on the closed cube, the
distances of the continuous representatives to each other and to the inviscid limit, and the distances of the cell
matrices.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Paths.Rate

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A continuous function is bounded on the closed cube by the essential supremum. -/
private theorem enorm_le_eLpNorm_top {m : ℤ} {f g : Vec d → ℝ} (hf : Continuous f)
    (hfg : f =ᵐ[volume.restrict (cube 0 m)] g) {x : Vec d} (hx : x ∈ closure (cube 0 m)) :
    ‖f x‖ₑ ≤ eLpNorm g ⊤ (volume.restrict (cube 0 m)) := by
  by_cases h : eLpNorm g ⊤ (volume.restrict (cube 0 m)) = ⊤
  · exact le_top.trans_eq h.symm
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal (ivlim_abs_le_of_linf hf.continuousOn ENNReal.toReal_nonneg
    (by rw [eLpNorm_congr_ae hfg, ENNReal.ofReal_toReal h]) x hx)

/-- The representatives at two viscosities `t, t' ≤ ν`. -/
theorem enorm_continuousSolution_sub_le (M : ABKModel d) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d)
    {ν t t' : {v : ℝ // 0 < v}} (ht : t.1 ≤ ν.1) (ht' : t'.1 ≤ ν.1) {x : Vec d} (hx : x ∈ closure (cube 0 m)) :
    ‖continuousSolution { M with nu := t.1, nu_pos := t.2 } m ξ ω x -
      continuousSolution { M with nu := t'.1, nu_pos := t'.2 } m ξ ω x‖ₑ ≤ ivlim_osc m ξ ω ν.1 := by
  obtain ⟨h1, -, h2⟩ := Paths.isContinuousRep_continuousSolution { M with nu := t.1, nu_pos := t.2 } m ξ ω
  obtain ⟨h1', -, h2'⟩ := Paths.isContinuousRep_continuousSolution { M with nu := t'.1, nu_pos := t'.2 } m ξ ω
  exact (enorm_le_eLpNorm_top (h1.sub h1') (h2.sub h2') hx).trans
    (ivlim_le_osc ⟨ht, ht'⟩)

/-- The representative at the viscosity `t ≤ ν` and the inviscid limit. -/
theorem enorm_continuousSolution_sub_inviscid_le (M : ABKModel d) {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    {u : Vec d → ℝ} (hu : IsInviscidLimit m ξ ω u) {ν t : {v : ℝ // 0 < v}} (ht : t.1 ≤ ν.1) {x : Vec d}
    (hx : x ∈ closure (cube 0 m)) :
    ‖continuousSolution { M with nu := t.1, nu_pos := t.2 } m ξ ω x - u x‖ₑ ≤ ivlim_osc m ξ ω ν.1 := by
  have := ivlim_neBot
  have hlim := hu.2.2.const_add (ivlim_osc m ξ ω ν.1)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  have hev : ∀ᶠ t' : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), t'.1 ≤ ν.1 :=
    tendsto_comap.eventually (nhdsWithin_le_nhds (Iic_mem_nhds ν.2))
  filter_upwards [hev] with t' ht'
  obtain ⟨h1, -, h2⟩ := Paths.isContinuousRep_continuousSolution { M with nu := t'.1, nu_pos := t'.2 } m ξ ω
  have h3 := enorm_le_eLpNorm_top (h1.sub hu.1) (h2.sub (ae_eq_refl u)) hx
  rw [← sub_add_sub_cancel _ (continuousSolution { M with nu := t'.1, nu_pos := t'.2 } m ξ ω x) (u x)]
  exact (enorm_add_le _ _).trans (add_le_add (enorm_continuousSolution_sub_le M m ξ ω ht ht' hx) h3)

omit [NeZero d] in
/-- The averages over a face of two continuous functions. -/
private theorem abs_cubeFaceAvg_sub_le {c : Vec d} {n : ℤ} {a : Fin d} {s δ : ℝ} {f g : Vec d → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hs : |s - c a| ≤ (3 : ℝ) ^ n / 2) (h : ∀ x ∈ closure (cube c n), |f x - g x| ≤ δ) :
    |cubeFaceAvg c n a s f - cubeFaceAvg c n a s g| ≤ δ := by
  have hD := cube_isDomain c n
  have hr : (0 : ℝ) < (3 : ℝ) ^ n / 2 := by positivity
  have hup : Continuous fun x : Vec d ↦ Function.update x a s := continuous_id.update a continuous_const
  have hi {f : Vec d → ℝ} (hf : Continuous f) : IntegrableOn (fun x ↦ f (Function.update x a s)) (cube c n) :=
    ((hf.comp hup).continuousOn.integrableOn_compact hD.2.1.isCompact_closure).mono_set subset_closure
  have hv : 0 < (volume (cube c n)).toReal :=
    ENNReal.toReal_pos (hD.1.measure_pos volume hD.2.2).ne' hD.2.1.measure_lt_top.ne
  rw [cubeFaceAvg, cubeFaceAvg, volumeAverage, volumeAverage, ← mul_sub, ← integral_sub (hi hf) (hi hg), abs_mul,
    abs_of_pos (inv_pos.2 hv), inv_mul_le_iff₀ hv, mul_comm]
  refine norm_setIntegral_le_of_norm_le_const (μ := volume) (C := δ)
    (f := fun x ↦ f (Function.update x a s) - g (Function.update x a s)) hD.2.1.measure_lt_top fun x hx ↦ ?_
  rw [Real.norm_eq_abs]
  refine h _ ?_
  rw [Dimension.cube_eq_ball, Metric.mem_ball, dist_pi_lt_iff hr] at hx
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_pi_le_iff hr.le]
  intro j
  by_cases hj : j = a
  · subst hj; rwa [Function.update_self, Real.dist_eq]
  · rw [Function.update_of_ne hj]; exact (hx j).le

/-- **The columns of the cell matrices** at two viscosities `t, t' ≤ ν`. -/
theorem norm_cubeMatrix_col_sub_le (M : ABKModel d) {m n : ℤ} {c : Vec d} (hQ : cube c n ⊆ cube 0 m) (k : Fin d)
    {ω : ℤ → ShellField d} {ν t t' : {v : ℝ // 0 < v}} (ht : t.1 ≤ ν.1) (ht' : t'.1 ≤ ν.1)
    (hS : ivlim_osc m (Pi.single k 1) ω ν.1 ≠ ⊤) :
    ‖(fun i ↦ cubeMatrix t.2 m 0 (cube c n) ω i k) - fun i ↦ cubeMatrix t'.2 m 0 (cube c n) ω i k‖ ≤
      2 * ((3 : ℝ) ^ n)⁻¹ * (ivlim_osc m (Pi.single k 1) ω ν.1).toReal := by
  obtain ⟨h1, h2, h3⟩ :=
    Paths.isContinuousRep_continuousSolution { M with nu := t.1, nu_pos := t.2 } m (Pi.single k 1) ω
  obtain ⟨h1', h2', h3'⟩ :=
    Paths.isContinuousRep_continuousSolution { M with nu := t'.1, nu_pos := t'.2 } m (Pi.single k 1) ω
  rw [scale_cubeMatrix_col_eq_faceGrad hQ k h1 h2 h3, scale_cubeMatrix_col_eq_faceGrad hQ k h1' h2' h3',
    pi_norm_le_iff_of_nonneg (by positivity)]
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hd (x : Vec d) (hx : x ∈ closure (cube c n)) := ENNReal.toReal_mono hS
    (enorm_continuousSolution_sub_le M m (Pi.single k 1) ω ht ht' (closure_mono hQ hx))
  simp only [toReal_enorm, Real.norm_eq_abs] at hd
  intro i
  have e1 := abs_cubeFaceAvg_sub_le (a := i) (s := c i + (3 : ℝ) ^ n / 2) h1 h1'
    (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]) hd
  have e2 := abs_cubeFaceAvg_sub_le (a := i) (s := c i - (3 : ℝ) ^ n / 2) h1 h1'
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]) hd
  rw [Pi.sub_apply, cubeFaceGrad, cubeFaceGrad, ← mul_sub, sub_sub_sub_comm, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 h3n)]
  calc _ ≤ ((3 : ℝ) ^ n)⁻¹ * ((ivlim_osc m (Pi.single k 1) ω ν.1).toReal +
        (ivlim_osc m (Pi.single k 1) ω ν.1).toReal) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add e1 e2)) (inv_pos.2 h3n).le
    _ = _ := by ring

end ScalarMultifractal.Paths.Rate
