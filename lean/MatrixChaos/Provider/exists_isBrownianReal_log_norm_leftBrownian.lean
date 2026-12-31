module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorA
public import MatrixChaos.Frozen.Defs.tensorB
public import Mathlib.Probability.BrownianMotion.Basic

import MatrixChaos.Frozen.hasLaw_log_norm_leftBrownian
import MatrixChaos.Lengths.LogBM.Restart
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Proof of `MatrixChaos.exists_isBrownianReal_log_norm_leftBrownian`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

omit [IsProbabilityMeasure P] in
private theorem exists_coordinate_brownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    exact Nat.zero_ne_one this
  let v := isoTensor d σS2 σΩ2 i j i j
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hv : 0 < v := by
    dsimp only [v]
    simp only [isoTensor, ite_eq_right hij, ite_eq_right hij.symm, ite_true, mul_one, mul_zero, add_zero, sub_zero]
    have hs : 0 ≤ lambdaS d σS2 := by unfold lambdaS; positivity
    have hw : 0 ≤ lambdaOmega d σΩ2 := by unfold lambdaOmega; positivity
    rcases hS.eq_or_lt with h | h
    · have h' : 0 < σΩ2 := hΩ.lt_of_ne (fun h₀ => hne (Prod.ext h.symm h₀.symm))
      have hposTensor : 0 < lambdaOmega d σΩ2 := by unfold lambdaOmega; positivity
      exact div_pos (add_pos_of_nonneg_of_pos hs hposTensor) (by norm_num)
    · have hposTensor : 0 < lambdaS d σS2 := by unfold lambdaS; positivity
      exact div_pos (add_pos_of_pos_of_nonneg hposTensor hw) (by norm_num)
  let L : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i)
  let X (t : ℝ≥0) (ω : Ω) := G t ω i j
  let B (t : ℝ≥0) (ω : Ω) := X t ω / Real.sqrt v
  have hX (t : ℝ≥0) : HasLaw (X t) (gaussianReal 0 (Real.toNNReal ((t : ℝ) * v))) P := by
    have hG' : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
    have hgauss : HasGaussianLaw (X t) P :=
      (hG'.hasGaussianLaw_eval t).map_of_measurable L L.continuous.measurable
    have hm : ∫ ω, X t ω ∂P = 0 := (hG.cov t).1 i j |>.2
    have hv' : Var[X t; P] = (t : ℝ) * v := by
      rw [variance_eq_integral hgauss.aemeasurable, hm]
      simpa only [sub_zero, pow_two, X, v, covTensor] using
        congrFun (congrFun (congrFun (congrFun (hG.cov t).2 i) j) i) j
    exact ⟨hgauss.aemeasurable, by rw [hgauss.map_eq_gaussianReal, hm, hv']⟩
  have hB (t : ℝ≥0) : HasLaw (B t) (gaussianReal 0 t) P := by
    have h := gaussianReal_div_const (hX t) (Real.sqrt v)
    have hvar : Real.toNNReal ((t : ℝ) * v) /
        NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) = t := by
      apply NNReal.eq
      change (Real.toNNReal ((t : ℝ) * v) : ℝ) / Real.sqrt v ^ 2 = t
      rw [Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg hv.le), Real.sq_sqrt hv.le,
        mul_div_cancel_right₀ _ hv.ne']
    rwa [zero_div, hvar] at h
  have hind : HasIndepIncrements X P :=
    hG.indepIncrements.map' (f := L) L.continuous.measurable
  have hindB : HasIndepIncrements B P := by
    simpa only [B, div_eq_mul_inv, mul_comm, smul_eq_mul] using hind.smul (Real.sqrt v)⁻¹
  refine ⟨B, hindB.isPreBrownianReal_of_hasLaw hB, ae_of_all _ fun ω => ?_⟩
  exact (L.continuous.comp (hG.continuous ω)).div_const _

private theorem ae_log_length_eq_drift (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (hscale : β * Real.sqrt (tensorB d σS2) = 0) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Real.log (euclidNorm (Y t ω *ᵥ e)) =
      β ^ 2 * tensorA d σS2 σΩ2 * t := by
  let a := β ^ 2 * tensorA d σS2 σΩ2
  have hb : 0 ≤ tensorB d σS2 := by unfold tensorB; positivity
  have hv : β ^ 2 * tensorB d σS2 = 0 := by
    rw [← Real.sq_sqrt hb, ← mul_pow, hscale, zero_pow (by decide : 2 ≠ 0)]
  have heq (t : ℝ≥0) : ∀ᵐ ω ∂P, Real.log (euclidNorm (Y t ω *ᵥ e)) = a * t := by
    have h := (hasLaw_log_norm_leftBrownian hd hS hΩ hne hG β he t).1
    rw [hv, zero_mul, Real.toNNReal_zero, gaussianReal_zero_var] at h
    filter_upwards [h.ae_eq_of_dirac, hY.2.2 t] with ω hl hy
    simpa only [hy] using hl
  let r : ℚ → ℝ≥0 := fun q => (q : ℝ).toNNReal
  have hr : DenseRange r :=
    (show Function.Surjective Real.toNNReal from fun t => ⟨t, Real.toNNReal_coe⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => heq (r q)),
    logBM_ae_length_pos hd hS hΩ hne hG he hY] with ω hω hpos
  have hcont : Continuous fun t => euclidNorm (Y t ω *ᵥ e) := by
    unfold euclidNorm mulVec dotProduct
    have := hY.2.1 ω
    fun_prop
  exact fun t => hr.induction_on t (isClosed_eq (hcont.log fun s => (hpos s).ne')
    (continuous_const.mul NNReal.continuous_coe)) hω

/-- Proposition 2.6(i), `01-statements.tex:111` (pathwise). -/
theorem exists_isBrownianReal_log_norm_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.log (euclidNorm (Y t ω *ᵥ e)) =
        β ^ 2 * tensorA d σS2 σΩ2 * t + β * Real.sqrt (tensorB d σS2) * B t ω :=
  by
  let c := β * Real.sqrt (tensorB d σS2)
  by_cases hc : c = 0
  · obtain ⟨B, hB⟩ := exists_coordinate_brownian hd hS hΩ hne hG
    refine ⟨B, hB, (ae_log_length_eq_drift hd hS hΩ hne hG β hc he hY).mono ?_⟩
    intro ω hω t
    change _ = _ + c * B t ω
    rw [hc, zero_mul, add_zero, hω t]
  · let B (t : ℝ≥0) (ω : Ω) := (Real.log (euclidNorm (Y t ω *ᵥ e)) -
      β ^ 2 * tensorA d σS2 σΩ2 * t) / c
    refine ⟨B, logBM_isBrownianReal hd hS hΩ hne hG hc he hY, ae_of_all _ fun ω t => ?_⟩
    change _ = _ + c * B t ω
    simp only [B, mul_div_cancel₀ _ hc, add_sub_cancel]

end MatrixChaos.Provider
