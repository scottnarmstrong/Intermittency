module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Coordinate coefficients of spatial derivatives

Expand the multilinear derivative in the orthonormal coordinate basis. The
absolute values of its coefficients sum to an upper bound on the operator norm.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace MatrixChaos.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d n : ℕ}

private noncomputable def coordinateMonomial (a : Fin n → Fin d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun j => PiLp.proj 2 (fun _ : Fin d => ℝ) (a j))

private theorem coordinateExpansion
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℝ) :
    L = ∑ a : Fin n → Fin d,
      L (fun j => EuclideanSpace.single (a j) 1) • coordinateMonomial a := by
  classical
  ext v
  have he (j : Fin n) : v j = ∑ i : Fin d, v j i • EuclideanSpace.single i 1 :=
    by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr (v j)]
      simp only [EuclideanSpace.basisFun_apply,
        OrthonormalBasis.coe_toBasis]
      rfl
  conv_lhs =>
    change L.toMultilinearMap v
    rw [show v = fun j => ∑ i : Fin d, v j i • EuclideanSpace.single i 1 from funext he]
  change L.toMultilinearMap (fun j => ∑ i : Fin d, v j i • EuclideanSpace.single i 1) = _
  rw [MultilinearMap.map_sum]
  simp only [sum_apply, coordinateMonomial, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, PiLp.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
    rfl

/-- The norm of a spatial multilinear form is bounded by the sum of its coordinate values. -/
theorem norm_spatialMultilinear_le_sum
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℝ) :
    ‖L‖ ≤ ∑ a : Fin n → Fin d, |L (fun j => EuclideanSpace.single (a j) 1)| := by
  have hnorm (a : Fin n → Fin d) : ‖coordinateMonomial a‖ ≤ 1 := by
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
    simp only [coordinateMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, PiLp.proj_apply, one_mul, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => PiLp.norm_apply_le (v j) (a j)
  calc
    ‖L‖ ≤ ∑ a : Fin n → Fin d, ‖L (fun j => EuclideanSpace.single (a j) 1) • coordinateMonomial a‖ := by
      conv_lhs => rw [coordinateExpansion L]
      exact norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hnorm a)

/-- Restricting the last derivative slot to a fixed direction reduces the order by one. -/
theorem iteratedFDeriv_spatial_succ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d)) (v : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ (n + 1) f x v =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (v (Fin.last n))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  exact (iteratedFDeriv_clm_apply_const_apply (hf.fderiv_right (m := ∞) (by simp))
    (by simp : (n : ℕ∞ω) ≤ ∞)).symm

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_spatial_partial {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ w x, DifferentiableAt ℝ (f w) x)
    (v : EuclideanSpace ℝ (Fin d)) : Measurable (Function.uncurry fun w x => fderiv ℝ (f w) x v) := by
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
    (f := fun h (p : Ω × Space d) => h⁻¹ * (f p.1 (p.2 + h • v) - f p.1 p.2)) ?_ ?_
  · intro h
    exact measurable_const.mul ((hm.comp (show Measurable
      (fun p : Ω × Space d => (p.1, p.2 + h • v)) by fun_prop)).sub hm)
  · apply tendsto_pi_nhds.2
    intro p
    have hline : HasDerivAt (fun r : ℝ => p.2 + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add p.2)
    have hp : HasFDerivAt (f p.1) (fderiv ℝ (f p.1) p.2) (p.2 + (0 : ℝ) • v) := by
      simpa using (hf p.1 p.2).hasFDerivAt
    have hh := hp.comp_hasDerivAt 0 hline
    have hder : HasDerivAt (fun r : ℝ => f p.1 (p.2 + r • v))
        (fderiv ℝ (f p.1) p.2 v) 0 := by
      exact hh
    simpa only [Function.uncurry, zero_add, zero_smul, add_zero, smul_eq_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp hder

private theorem measurable_spatial_derivative_eval {f : Ω → Space d → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ w, ContDiff ℝ ∞ (f w)) (x : Space d)
    (v : Fin n → Space d) : Measurable fun w => iteratedFDeriv ℝ n (f w) x v := by
  induction n generalizing f with
  | zero => simpa only [iteratedFDeriv_zero_apply] using (show Measurable (fun w => f w x) from hm.comp
      (measurable_id.prodMk (measurable_const (a := x))))
  | succ n ih =>
    have he (w : Ω) := iteratedFDeriv_spatial_succ (hf w) x v
    simp_rw [he]
    exact ih
      (measurable_spatial_partial hm (fun w => (hf w).differentiable (by simp)) _)
      (fun w => (((hf w).contDiff_fderiv_apply (m := ∞) (by simp)).comp
        (contDiff_id.prodMk contDiff_const))) (Fin.init v)

/-- Smooth jointly measurable spatial fields have measurable derivative norms. -/
theorem measurable_norm_iteratedFDeriv_spatial {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ w, ContDiff ℝ ∞ (f w))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun w => ‖iteratedFDeriv ℝ n (f w) x‖ := by
  let G (c : (Fin n → Fin d) → ℝ) := ∑ a, c a • coordinateMonomial a
  have hG : Continuous G :=
    continuous_finsetSum _ fun a _ => (continuous_apply a).smul continuous_const
  have he (w : Ω) : iteratedFDeriv ℝ n (f w) x =
      G (fun a => iteratedFDeriv ℝ n (f w) x (fun j => EuclideanSpace.single (a j) 1)) :=
    coordinateExpansion _
  have hmG := hG.norm.measurable.comp
    (Measurable.of_eval fun a : Fin n → Fin d => measurable_spatial_derivative_eval hm hf x
      (fun j => EuclideanSpace.single (a j) 1))
  have heq : (fun w => ‖iteratedFDeriv ℝ n (f w) x‖) =
      (fun c => ‖G c‖) ∘ (fun w a => iteratedFDeriv ℝ n (f w) x (fun j => EuclideanSpace.single (a j) 1)) :=
    funext fun w => congrArg norm (he w)
  rw [heq]
  exact hmG

end MatrixChaos.Smooth
