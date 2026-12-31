module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Convergence in law of finite centred Gaussian samples -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace MatrixChaos.Gaussian

variable {I Ω Ω' : Type*} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem charFun_eq_of_centred {X : Ω → EuclideanSpace ℝ I}
    (hX : HasGaussianLaw X P) (hmean : ∀ i, ∫ ω, X ω i ∂P = 0) (t : EuclideanSpace ℝ I) :
    charFun (P.map X) t =
      Complex.exp (-((∑ i, ∑ j, t j * (t i * (∫ ω, X ω i * X ω j ∂P)) : ℝ) : ℂ) / 2) := by
  have coord (i : I) : MemLp (fun ω => X ω i) 2 P :=
    (hX.map_fun (EuclideanSpace.proj i)).memLp_two
  have hμ : ∫ ω, ∑ i, t i * X ω i ∂P = 0 := by
    rw [integral_finsetSum _ (fun i _ => (coord i).integrable (by norm_num) |>.const_mul _)]
    simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  have hcov (i j : I) : cov[fun ω => X ω i, fun ω => X ω j; P] =
      ∫ ω, X ω i * X ω j ∂P := by
    rw [covariance_eq_sub (coord i) (coord j)]
    change _ - (∫ ω, X ω i ∂P) * (∫ ω, X ω j ∂P) = _
    simp only [hmean, zero_mul, sub_zero, Pi.mul_apply]
  have hm : Measurable (fun x : EuclideanSpace ℝ I => ∑ j, t j * x j) := by fun_prop
  rw [hX.charFun_map_eq t]
  simp only [PiLp.inner_apply, Real.inner_apply, hμ, Complex.ofReal_zero, zero_mul, zero_sub]
  have hvar : AEMeasurable (fun ω => ∑ i, t i * X ω i) P :=
    hm.comp_aemeasurable hX.aemeasurable
  rw [← covariance_self hvar,
    covariance_fun_sum_fun_sum (fun i => (coord i).const_mul _) (fun i => (coord i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hcov, neg_div]

/-- Entrywise convergence of the covariance matrices implies weak convergence of the
centred Gaussian laws, including singular covariance matrices. -/
theorem tendstoInDistribution_of_cov {X : ℕ → Ω → EuclideanSpace ℝ I} {Y : Ω' → EuclideanSpace ℝ I}
    (hX : ∀ n, HasGaussianLaw (X n) P) (hY : HasGaussianLaw Y Q)
    (hXm : ∀ n i, ∫ ω, X n ω i ∂P = 0) (hYm : ∀ i, ∫ ω, Y ω i ∂Q = 0)
    (hc : ∀ i j, Tendsto (fun n => ∫ ω, X n ω i * X n ω j ∂P) atTop
      (𝓝 (∫ ω, Y ω i * Y ω j ∂Q))) :
    TendstoInDistribution X atTop Y (fun _ => P) Q := by
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hX n).aemeasurable)
    hY.aemeasurable fun t => ?_
  simp_rw [fun n => charFun_eq_of_centred (hX n) (hXm n) t, charFun_eq_of_centred hY hYm t]
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => ((hc i j).const_mul (t i)).const_mul (t j)
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).neg).div_const 2)

end MatrixChaos.Gaussian
