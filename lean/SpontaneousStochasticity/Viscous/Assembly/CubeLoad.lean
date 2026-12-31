module

public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder

/-! # Multiplication by a bounded cube datum on scalar (L^2) -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MeasureTheory
open scoped BoundedContinuousFunction ENNReal

noncomputable section

variable {d : ℕ}

private def cubeDatumLInfty (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    Lp ℝ ∞ (volumeMeasureOn (openCube z r)) :=
  (memLp_top_of_bound (measurable_extendCubeDatum z r f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_extendCubeDatum_le_norm z r f x)).toLp _

private theorem cubeDatumLInfty_ae (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    cubeDatumLInfty z r f =ᵐ[volumeMeasureOn (openCube z r)]
      extendCubeDatum (openCube z r) f :=
  MemLp.coeFn_toLp _

/-- Bounded multiplication in the load class, using the zero extension of the multiplier. -/
def viscousCubeLoadMul (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (volumeMeasureOn (openCube z r)) ∞ 2 2
    (cubeDatumLInfty z r f)

theorem viscousCubeLoadMul_ae (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ)
    (F : ScalarL2 (openCube z r)) :
    viscousCubeLoadMul z r f F =ᵐ[volumeMeasureOn (openCube z r)]
      fun x => extendCubeDatum (openCube z r) f x * F x := by
  unfold viscousCubeLoadMul
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder
    (r := 2) (cubeDatumLInfty z r f) F, cubeDatumLInfty_ae z r f] with x hx hf
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hf] using hx

end

end SpontaneousStochasticity.Viscous
