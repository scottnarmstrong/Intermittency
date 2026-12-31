module

public import AnomalousScaling.Frozen.Defs.sigmaLE
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Measurability.Stability
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.Measure.Interior.Quad
import IntermittentField.Inviscid.MeasureProps.Props.Approx
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Uniqueness.Viscous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Comparison
import ScalarMultifractal.One.Blocks.Factor

/-! # Locality of the energy measure (Section 14.1, Step 2b)

Source: `sections/14b-one.tex:56-60`, `M_W` is `𝓕_{≤w}(W̄)`-measurable. For the unit cube: the integrals of
continuous functions against the energy measure are almost sure limits, along sequences `ν ↓ 0`, of
integrals which depend only on the shells `k ≤ 0` on the closed cube. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- The solution depends only on the values of the field in the domain. -/
private theorem gradMatrix_congr [NeZero d] {ν : ℝ} (hν : 0 < ν) {m : ℤ} {ω ω' : ℤ → ShellField d}
    (h : ∀ x ∈ cube 0 m, coeffField ν m ω x = coeffField ν m ω' x) :
    gradMatrix hν m ω = gradMatrix hν m ω' := by
  obtain ⟨lam, hlam, hell⟩ := (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1).2
  have hs (k : Fin d) := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_solutionZeroTrace_gradient (l := pure ()) (cube_isDomain 0 m)
      (a := fun _ : Unit ↦ coeffField ν m ω) (b := coeffField ν m ω')
      (fun _ ↦ coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1)
      (coeffField_isUniformlyElliptic hν m ω' (cube_isDomain 0 m).2.1) hlam
      (fun _ ↦ hell)
      (TendstoUniformlyOn.congr_right (f := coeffField ν m ω)
        (fun u hu ↦ .of_forall fun _ x _ ↦ refl_mem_uniformity hu) h)
      (Pi.single k 1) 0)
  funext x
  ext i k
  simp only [gradMatrix, Matrix.of_apply, solutionGrad, hs k]

/-- Almost sure convergence of the integrals along a sequence `ν_n ↓ 0`. -/
private theorem exists_seq_tendsto_integral [NeZero d] (M : ABKModel d)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    {f : Vec d → ℝ} (hf : Continuous f) : ∃ ν : ℕ → {v : ℝ // 0 < v}, ∀ᵐ ω ∂M.P.toMeasure,
      Tendsto (fun n ↦ ivprop_S (ivmeasC_A M (ν n) ω f - ∫ᵛ x, f x ∂•μ ω)) atTop (𝓝 0) := by
  have := ivlim_neBot
  obtain ⟨u, hu⟩ := exists_seq_tendsto (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v})
  have h := (ivprop_conv M hμ hf one_pos).comp hu
  have hm (n : ℕ) : Measurable fun ω ↦ ivprop_S (ivmeasC_A M (u n) ω f - ∫ᵛ x, f x ∂•μ ω) := by
    have h1 := ivprop_measurable_Z M hμ hf
    refine Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ Measurable.abs ?_
    refine Measurable.sub ?_ ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp h1))
    simp only [ivmeasC_A_apply]
    exact (ivuniq_measurable_energyIntegral (u n).2 0 hf a b).const_mul _
  have hc : TendstoInMeasure M.P.toMeasure
      (fun n ω ↦ ivprop_S (ivmeasC_A M (u n) ω f - ∫ᵛ x, f x ∂•μ ω)) atTop fun _ ↦ 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (Tendsto.congr (fun n : ℕ ↦ ?_) h)
    rw [eLpNorm_one_eq_lintegral_enorm ((hm n).aestronglyMeasurable.sub aestronglyMeasurable_const)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [Pi.sub_apply, sub_zero, ENNReal.rpow_one, Real.enorm_of_nonneg (ivprop_S_nonneg _)]
  obtain ⟨ns, -, hns⟩ := hc.exists_seq_tendsto_ae
  exact ⟨u ∘ ns, hns⟩

/-- **The energy measure of the unit cube is local**: `𝓜(E)` is `𝓕_{≤0}(D̄)`-measurable. -/
theorem measurable_sigmaLE_energyMeasure (M : ABKModel d)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    {E : Set (Vec d)} (hE : MeasurableSet E) :
    Measurable[sigmaLE M 0 (closure (cube 0 0))] fun ω ↦ μ ω E := by
  have := neZero_of_model M
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  obtain ⟨f, hf, hd⟩ := ivuniq_exists_dense hK
  choose ν hν using fun k ↦ exists_seq_tendsto_integral M hμ (hf k)
  refine measurable_sigmaLE_of_local M (hμ.2.1 E hE)
    ((ae_all_iff.2 hν).and (Cutoff.ae_lowerTailGood M)) fun ω hω ω' hω' h ↦ ?_
  have hJ (v : {v : ℝ // 0 < v}) : gradMatrix v.2 0 ω = gradMatrix v.2 0 ω' :=
    gradMatrix_congr v.2 fun x hx ↦ QuenchedIntermittency.OrderLowerFinal.coeffField_eq_of_shells_eq
      v.1 hω.2 hω'.2 fun k hk ↦ h k hk x (subset_closure hx)
  refine congrArg (fun m : VectorMeasure (Vec d) (Mat d) ↦ m E)
    (ivuniq_eq_of_dense hK (hμ.1 ω) (hμ.1 ω') hf hd fun k ↦ ?_)
  have h1 := hω.1 k
  have h2 := hω'.1 k
  have hA (n : ℕ) : ivmeasC_A M (ν k n) ω' (f k) = ivmeasC_A M (ν k n) ω (f k) := by
    ext a b
    rw [ivmeasC_A_apply, ivmeasC_A_apply, hJ]
  simp only [hA] at h2
  have h0 : ivprop_S (∫ᵛ x, f k x ∂•μ ω - ∫ᵛ x, f k x ∂•μ ω') ≤ 0 := by
    refine ge_of_tendsto' (add_zero (0 : ℝ) ▸ h2.add h1) fun n ↦ ?_
    have h3 := ivprop_S_sub_le (∫ᵛ x, f k x ∂•μ ω - ∫ᵛ x, f k x ∂•μ ω')
      (ivmeasC_A M (ν k n) ω (f k) - ∫ᵛ x, f k x ∂•μ ω')
    rwa [sub_sub_sub_cancel_right, ← ivprop_S_neg (_ - ivmeasC_A M (ν k n) ω (f k)), neg_sub] at h3
  ext a b
  exact sub_eq_zero.1 (abs_nonpos_iff.1 ((ivprop_abs_le_S _ a b).trans h0))

end ScalarMultifractal.One.Blocks
