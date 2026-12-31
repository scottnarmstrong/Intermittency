module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import IntermittentField.Inviscid.Negative.Path.Solution

/-!
# The mean of the gradient of an `H¹₀` function vanishes

`sections/07-inviscid.tex:157`: `∫_D ∇w = 0` for `w ∈ H¹₀(D)`, the fact behind `P_0 F^ν = e` in
(e.inv.negative). A compactly supported smooth `ψ` has `∫ ∂_i ψ = 0`, and the `L²(U)`-approximation
of `∂_i w` by `∂_i ψ_n` passes to `L¹(U)` on a set of finite measure.
-/

public section

open MeasureTheory Homogenization Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem ivneg_integral_fderiv_eq_zero {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (v : Vec d) : ∫ x, fderiv ℝ ψ x v = 0 := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hcont : Continuous fun x ↦ fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ)
    (g := fun _ : Vec d ↦ (1 : ℝ)) (v := v)
    (by simpa using hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
    (by simp) (by simpa using hψ.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ ↦ hd x) (fun x _ ↦ differentiableAt_const _)
  simpa using h.symm

/-- **`∫_U ∂_i w = 0`** for `w ∈ H¹₀(U)`, `U` of finite measure. -/
theorem ivneg_integral_grad_eq_zero {U : Set (Vec d)} (hU : volume U ≠ ⊤) (w : H10Function U)
    (i : Fin d) : ∫ x in U, w.toH1Function.grad x i = 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hU.lt_top⟩
  have hg : MemLp (fun x ↦ w.toH1Function.grad x i) 2 (volume.restrict U) :=
    w.toH1Function.gradMemL2 i
  have hzero : ∀ n, ∫ x in U, fderiv ℝ (w.approx n) x (basisVec i) = 0 := fun n ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact ivneg_integral_fderiv_eq_zero (w.approx_smooth n) (w.approx_hasCompactSupport n) _
    · intro x hx
      have : x ∉ tsupport (w.approx n) := fun h ↦ hx (w.approx_support_subset n h)
      rw [fderiv_of_notMem_tsupport ℝ this]; rfl
  have hint : ∀ n, Integrable (fun x ↦ fderiv ℝ (w.approx n) x (basisVec i)) (volume.restrict U) :=
    fun n ↦ ((((w.approx_smooth n).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((w.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict
  have hL1 : Tendsto (fun n ↦ ∫⁻ x in U, ‖fderiv ℝ (w.approx n) x (basisVec i) -
      w.toH1Function.grad x i‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      (h := fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (w.approx n) x (basisVec i) - w.toH1Function.grad x i)
        2 (volume.restrict U) * (volume.restrict U) Set.univ ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) ?_ (fun _ ↦ bot_le) fun n ↦ ?_
    · simpa using ENNReal.Tendsto.mul_const (w.tendsto_approx_grad i) (Or.inr (by finiteness))
    · have hm : AEStronglyMeasurable (fun x ↦ fderiv ℝ (w.approx n) x (basisVec i) -
          w.toH1Function.grad x i) (volume.restrict U) :=
        (hint n).aestronglyMeasurable.sub hg.aestronglyMeasurable
      show _ ≤ eLpNorm _ 2 _ * _
      rw [← eLpNorm_one_eq_lintegral_enorm hm]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hm
  have hlim := tendsto_integral_of_L1 _ hg.aestronglyMeasurable (Eventually.of_forall hint) hL1
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end IntermittentField
