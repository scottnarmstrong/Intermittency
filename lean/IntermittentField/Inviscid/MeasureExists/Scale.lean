module

public import IntermittentField.Inviscid.MeasureExists.Grad
public import IntermittentField.Inviscid.Limit.Scale
public import IntermittentField.Inviscid.Cells.Structure
public import IntermittentField.Inviscid.Bridge.Diffusivity
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import AnomalousScaling.Block.Block.Matrix

/-!
# Scaling of the energy measure in `m` (Definition 3.2, (e.A.measure) for general `m`)

`ivmex_scale`: if `μ₀` is an energy measure at scale `0`, then
`μ_m ω = 3^{dm} (pushforward of μ₀(T_m ω) by x ↦ 3^m x)`, i.e. `μ_m ω (3^m E) = 3^{dm} μ₀(T_m ω)(E)`, is an energy
measure at scale `m`. The proof is the change of variables `x = 3^m y` in the `L^p` convergence, with the
gradient identity `ivmex_gradMatrix_dilate`, the invariance `ivscale_molecularRatio` of the molecular
fraction, and the invariance of `ℙ` under `T_m`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Fresh Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

variable [NeZero d]

/-- The change of variables `x = 3^m y` in the weighted integral of `JᵗJ`. -/
theorem ivmex_scale_entries (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) (ν : {v : ℝ // 0 < v}) (f : Vec d → ℝ) :
    Matrix.of (fun a b ↦ ∫ x in cube (0 : Vec d) m,
      f x * ((gradMatrix ν.2 m ω x).transpose * gradMatrix ν.2 m ω x) a b) =
    ((3 : ℝ) ^ m) ^ d • Matrix.of (fun a b ↦ ∫ y in cube (0 : Vec d) 0,
      f ((3 : ℝ) ^ m • y) * ((gradMatrix (ivscale_viscosity M.gamma m ν).2 0 (Shell.dilate M.gamma m ω) y).transpose *
        gradMatrix (ivscale_viscosity M.gamma m ν).2 0 (Shell.dilate M.gamma m ω) y) a b) := by
  have hr : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hcube : cube (0 : Vec d) m = (3 : ℝ) ^ m • cube 0 0 := by simpa using zero_cube_dilation (d := d) 0 m
  have hJ := ivmex_gradMatrix_dilate M hγ hω m ν
  ext a b
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Vec d)))
    (fun x ↦ f x * ((gradMatrix ν.2 m ω x).transpose * gradMatrix ν.2 m ω x) a b) (cube (0 : Vec d) 0) hr
  rw [Module.finrank_fin_fun, ← hcube, smul_eq_mul] at h1
  have h2 : ∫ y in cube (0 : Vec d) 0, f ((3 : ℝ) ^ m • y) * ((gradMatrix ν.2 m ω ((3 : ℝ) ^ m • y)).transpose *
      gradMatrix ν.2 m ω ((3 : ℝ) ^ m • y)) a b = ∫ y in cube (0 : Vec d) 0, f ((3 : ℝ) ^ m • y) *
      ((gradMatrix (ivscale_viscosity M.gamma m ν).2 0 (Shell.dilate M.gamma m ω) y).transpose *
        gradMatrix (ivscale_viscosity M.gamma m ν).2 0 (Shell.dilate M.gamma m ω) y) a b :=
    integral_congr_ae (hJ.mono fun y hy ↦ by simp only [hy])
  rw [← h2, h1, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]

omit [NeZero d] in
/-- Pushforward by a dilation and scaling. -/
theorem ivmex_integral_dilate (μ : VectorMeasure (Vec d) (Mat d)) {r : ℝ} (hr : 0 < r) (c : ℝ) (f : Vec d → ℝ) :
    ∫ᵛ x, f x ∂•(c • μ.map (fun x : Vec d ↦ r • x)) = c • ∫ᵛ y, f (r • y) ∂•μ :=
  (VectorMeasure.integral_smul_vectorMeasure (μ := μ.map (fun x : Vec d ↦ r • x)) f c).trans
    (congrArg (c • ·) ((Homeomorph.smulOfNeZero (α := Vec d) r hr.ne').measurableEmbedding.integral_map_vectorMeasure))

/-- **Scaling of the energy measure in `m`.** -/
theorem ivmex_scale {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    (hγ : 0 < γ) {μ₀ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (h₀ : IsEnergyMeasure M 0 μ₀)
    (m : ℤ) : IsEnergyMeasure M m (fun ω ↦ (3 : ℝ) ^ ((d : ℤ) * m) •
      (μ₀ (Shell.dilate γ m ω)).map (fun x : Vec d ↦ (3 : ℝ) ^ m • x)) := by
  obtain ⟨hMg, -, -⟩ := id hM
  subst hMg
  have hP := ivbridge_shellLaw M hM hc
  obtain ⟨hregm, hreg1, -⟩ := ivbridge_regEvent_properties M hM hc
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hregm).2 hreg1
  have hr : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  set r := (3 : ℝ) ^ m with hrdef
  have hφ : MeasurableEmbedding (fun x : Vec d ↦ r • x) :=
    (Homeomorph.smulOfNeZero (α := Vec d) r hr.ne').measurableEmbedding
  have hcube : cube (0 : Vec d) m = r • cube 0 0 := by simpa using zero_cube_dilation (d := d) 0 m
  have hclos : (fun x : Vec d ↦ r • x) ⁻¹' closure (cube 0 m) = closure (cube 0 0) := by
    rw [hcube, closure_smul₀' hr.ne', Set.preimage_smul₀ hr.ne', inv_smul_smul₀ hr.ne']
  have hc' : (3 : ℝ) ^ ((d : ℤ) * m) = r ^ d := by rw [mul_comm, zpow_mul, zpow_natCast]
  have hratio : ∀ ν : {v : ℝ // 0 < v}, ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m =
      (ivscale_viscosity M.gamma m ν).1 / sigmaBar { M with nu := (ivscale_viscosity M.gamma m ν).1, nu_pos := (ivscale_viscosity M.gamma m ν).2 } 0 :=
    fun ν ↦ by simpa only [zero_add] using ivscale_molecularRatio M hM hc 0 m ν
  unfold IsEnergyMeasure at h₀ ⊢
  obtain ⟨h01, h02, h03⟩ := h₀
  refine ⟨fun ω E hE ↦ ?_, fun E hE ↦ ?_, fun f hf p hp ↦ ?_⟩
  · show (3 : ℝ) ^ ((d : ℤ) * m) • ((μ₀ (Shell.dilate M.gamma m ω)).map (fun x : Vec d ↦ r • x)) E =
      (3 : ℝ) ^ ((d : ℤ) * m) • ((μ₀ (Shell.dilate M.gamma m ω)).map (fun x : Vec d ↦ r • x))
        (E ∩ closure (cube 0 m))
    rw [VectorMeasure.map_apply _ hφ.measurable hE,
      VectorMeasure.map_apply _ hφ.measurable (hE.inter isClosed_closure.measurableSet), preimage_inter, hclos,
      h01 _ _ (hφ.measurable hE)]
  · have hm : Measurable fun ω ↦ μ₀ (Shell.dilate M.gamma m ω) ((fun x : Vec d ↦ r • x) ⁻¹' E) :=
      (h02 _ (hφ.measurable hE)).comp (Shell.measurable_dilate M.gamma m)
    have e : (fun ω ↦ ((3 : ℝ) ^ ((d : ℤ) * m) • (μ₀ (Shell.dilate M.gamma m ω)).map (fun x : Vec d ↦ r • x)) E) =
        fun ω ↦ (3 : ℝ) ^ ((d : ℤ) * m) • μ₀ (Shell.dilate M.gamma m ω) ((fun x : Vec d ↦ r • x) ⁻¹' E) :=
      funext fun ω ↦ by rw [← VectorMeasure.map_apply _ hφ.measurable hE]; rfl
    show Measurable fun ω ↦ ((3 : ℝ) ^ ((d : ℤ) * m) • (μ₀ (Shell.dilate M.gamma m ω)).map (fun x : Vec d ↦ r • x)) E
    rw [e]
    exact hm.const_smul ((3 : ℝ) ^ ((d : ℤ) * m))
  · have hg : ContinuousOn (fun y ↦ f (r • y)) (closure (cube 0 0)) :=
      hf.comp (continuous_const_smul r).continuousOn fun y hy ↦ by rw [← hclos] at hy; exact hy
    have hlim := (h03 _ hg p hp).comp (ivlim_tendsto_viscosity M.gamma m)
    have hK : ENNReal.ofReal ((r ^ d) ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
    have := ENNReal.Tendsto.const_mul hlim (Or.inr hK)
    rw [mul_zero] at this
    refine this.congr fun ν ↦ ?_
    simp only [Function.comp_apply]
    rw [← lintegral_const_mul' _ _ hK]
    conv_lhs => rw [← (Shell.measurePreserving_dilate hP m).lintegral_comp_emb
      (ivcells_measurableEmbedding_dilate M.gamma m)]
    refine lintegral_congr_ae ?_
    filter_upwards [hreg] with ω hω
    have hmat := ivmex_scale_entries M hγ hω m ν f
    have hint : ∫ᵛ x, f x ∂•((3 : ℝ) ^ ((d : ℤ) * m) • (μ₀ (Shell.dilate M.gamma m ω)).map (fun x : Vec d ↦ r • x)) =
        r ^ d • ∫ᵛ y, f (r • y) ∂•μ₀ (Shell.dilate M.gamma m ω) := by
      rw [hc']; exact ivmex_integral_dilate _ hr _ _
    rw [hint, hmat, hratio ν, smul_comm, ← smul_sub, AnomalousScaling.Block.blk_matrixOperatorNorm_smul, abs_of_pos (pow_pos hr d),
      Real.mul_rpow (pow_pos hr d).le (matrixOperatorNorm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (pow_pos hr d).le _)]

end IntermittentField
