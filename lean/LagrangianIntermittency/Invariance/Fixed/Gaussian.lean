module

public import IntermittentField.Exponents.Dimension.Kernel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import SpontaneousStochasticity.Brown.Path
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # The Gaussian side of Proposition `p.clt`

`sections/10-clt.tex:92-100`: test functions which are `1`-Lipschitz for the Euclidean norm,
`𝔼|Z| ≤ √d`, the comparison of `𝔼 ψ(aZ)` for two values of `a`, and the law of `a (X̄_t - x)` for
the Brownian motion `X̄` with generator `σΔ` started at `x`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  SpontaneousStochasticity.Brown
open scoped NNReal

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- A function which is `1`-Lipschitz for the Euclidean norm is Lipschitz for the product norm. -/
theorem llclt2_lipschitz {ψ : Vec d → ℝ}
    (hψ : ∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) :
    LipschitzWith (Real.sqrt d).toNNReal ψ := by
  refine LipschitzWith.of_dist_le_mul fun v v' ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (hψ v v').trans (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _)

/-- `𝔼|Z| ≤ √d` for a standard Gaussian vector `Z` in `ℝ^d`. -/
theorem llclt2_integral_vecNorm_le [NeZero d] :
    Integrable (fun z : Vec d ↦ Book.Ch02.vecNorm z) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ∧
      ∫ z : Vec d, Book.Ch02.vecNorm z ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
        Real.sqrt d := by
  set γ : Measure (Vec d) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 with hγ
  have hsq (z : Vec d) : Book.Ch02.vecNorm z ^ 2 = ∑ i, z i ^ 2 := by
    rw [Book.Ch02.vecNorm, EuclideanSpace.real_norm_sq_eq]
  have hmp (i : Fin d) : MeasurePreserving (Function.eval i) γ (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have hi (i : Fin d) : Integrable (fun z : Vec d ↦ z i ^ 2) γ :=
    (hmp i).integrable_comp_of_integrable h2
  have hone : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [← variance_of_integral_eq_zero (X := fun x : ℝ ↦ x) aemeasurable_id'
      (by rw [integral_id_gaussianReal]), variance_fun_id_gaussianReal, NNReal.coe_one]
  have hval (i : Fin d) : ∫ z : Vec d, z i ^ 2 ∂γ = 1 :=
    (integral_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i)
      (f := fun x : ℝ ↦ x ^ 2) h2.aestronglyMeasurable).trans hone
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hle (z : Vec d) : Book.Ch02.vecNorm z ≤ (∑ i, z i ^ 2 + d) / (2 * Real.sqrt d) := by
    rw [le_div_iff₀ (by positivity), ← hsq]
    nlinarith [sq_nonneg (Book.Ch02.vecNorm z - Real.sqrt d), Real.sq_sqrt hd0.le]
  have hsum : Integrable (fun z : Vec d ↦ ∑ i, z i ^ 2) γ := integrable_finsetSum _ fun i _ ↦ hi i
  have hup : Integrable (fun z : Vec d ↦ (∑ i, z i ^ 2 + d) / (2 * Real.sqrt d)) γ :=
    (hsum.add (integrable_const _)).div_const _
  have hm : AEStronglyMeasurable (fun z : Vec d ↦ Book.Ch02.vecNorm z) γ :=
    (show Continuous (fun z : Vec d ↦ Book.Ch02.vecNorm z) from
      (PiLp.continuous_toLp 2 _).norm).aestronglyMeasurable
  have hint : Integrable (fun z : Vec d ↦ Book.Ch02.vecNorm z) γ :=
    hup.mono' hm (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ Book.Ch02.vecNorm z from norm_nonneg _)]
      exact hle z)
  refine ⟨hint, (integral_mono hint hup hle).trans_eq ?_⟩
  rw [integral_div, integral_add hsum (integrable_const _), integral_finsetSum _ fun i _ ↦ hi i]
  simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul]
  rw [div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt hd0.le]

/-- `|𝔼 ψ(aZ) − 𝔼 ψ(bZ)| ≤ |a − b| √d` for `ψ : ℝ^d → [−1,1]` which is `1`-Lipschitz. -/
theorem llclt2_abs_gaussian_sub_le [NeZero d] {ψ : Vec d → ℝ} (hψ1 : ∀ v, |ψ v| ≤ 1)
    (hψ : ∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) (a b : ℝ) :
    |∫ z, ψ (a • z) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) -
      ∫ z, ψ (b • z) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤ |a - b| * Real.sqrt d := by
  set γ : Measure (Vec d) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hint (c : ℝ) : Integrable (fun z : Vec d ↦ ψ (c • z)) γ :=
    Integrable.of_bound ((llclt2_lipschitz hψ).continuous.comp
      (continuous_const_smul c)).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ hψ1 _)
  obtain ⟨hv, hval⟩ := llclt2_integral_vecNorm_le (d := d)
  rw [← integral_sub (hint a) (hint b), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hv.const_mul |a - b|) (ae_of_all _ fun z ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs, ← AnomalousScaling.TwoLevel.chain_vecNorm_smul, sub_smul]
    exact hψ _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hval (abs_nonneg _)

/-- The law of `a (X̄_t − x)`, `X̄` the Brownian motion with generator `σΔ` from `x`, is that of
`a √(2σt) Z`. -/
theorem llclt2_integral_brownian {ψ : Vec d → ℝ} (hψ : Continuous ψ) (sigma : Set.Ioi (0 : ℝ))
    (x : Vec d) (t : ℝ≥0) (a : ℝ) :
    ∫ w, ψ (a • (w t - x)) ∂(brownianPathLaw sigma x).toMeasure =
      ∫ z, ψ ((a * Real.sqrt (2 * sigma.1 * t)) • z)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set v : ℝ≥0 := brownianVarianceRate sigma * t with hv
  set c : ℝ := Real.sqrt (2 * sigma.1 * t) with hc
  have hcv : c ^ 2 = (v : ℝ) := by
    rw [hc, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two sigma.2.le) t.coe_nonneg), hv]
    rfl
  set T : Vec d → Vec d := fun z i ↦ x i + c * z i
  have hTm : Measurable T := Measurable.of_eval fun i ↦ by fun_prop
  have hlaw : (brownianPathLaw sigma x).toMeasure.map (fun w ↦ w t) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map T := by
    have h1 (i : Fin d) : (gaussianReal 0 1).map (fun y ↦ x i + c * y) = gaussianReal (x i) v := by
      have h : (gaussianReal 0 1).map (fun y ↦ x i + c * y) =
          ((gaussianReal 0 1).map (c * ·)).map (x i + ·) :=
        (Measure.map_map (by fun_prop) (by fun_prop)).symm
      rw [h, gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
      exact congrArg _ (NNReal.eq hcv)
    have hfin (i : Fin d) : IsProbabilityMeasure ((gaussianReal 0 1).map fun y ↦ x i + c * y) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
      (f := fun i y ↦ x i + c * y) fun i ↦ by fun_prop
    simp only [h1] at hpi
    rw [brownianPathLaw_map_eval_pi]
    exact hpi.symm
  have hg : Continuous fun y : Vec d ↦ ψ (a • (y - x)) := by fun_prop
  rw [← integral_map (φ := fun w : ContinuousPath (Vec d) ↦ w t)
    (ContinuousMap.measurable_eval t).aemeasurable hg.aestronglyMeasurable, hlaw,
    integral_map hTm.aemeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z ↦ congrArg ψ (funext fun i ↦ ?_))
  simp only [T, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end LagrangianIntermittency.Invariance
