module

public import SpontaneousStochasticity.Gauss.ViscousResolvent
public import SpontaneousStochasticity.Brown.BrownianClock
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise powers of the normalized killed resolvents (Lemma 13.1(b))

Adapted from an earlier version of the SpontaneousStochasticity library (the lemmas
`gaussian_cubeLoad_lpNorm_le`, `gaussian_pointwise_abs_sub_le` and `gaussian_killed_powers_at_point`). The
continuous resolvents `A` (Gaussian viscous) and `B` (Brownian) of bounded continuous data on `openCube z r`
are intertwined by `brownianCubeLoad` with the `L²` operators `λR_λ`, `λR̄_λ`; an `L^∞` bound on the `L²`
powers is therefore a pointwise bound on the continuous powers.
-/

public section

open SpontaneousStochasticity
open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set ZeroTraceSobolev Viscous Brown Gauss
open scoped BoundedContinuousFunction ENNReal NNReal

namespace LagrangianIntermittency.Invariance.Resolvent

variable {d : ℕ}

/-- The class of a bounded continuous datum has `L^∞` norm at most its sup norm. -/
theorem llres_cubeLoad_lpNorm_le (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    lpNorm ⇑(brownianCubeLoad z r f) ∞ (volume.restrict (openCube z r)) ≤ ‖f‖ := by
  rw [← toReal_eLpNorm]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg f)
  have hBound : ∀ᵐ y ∂volume.restrict (openCube z r), ‖brownianCubeLoad z r f y‖ ≤ ‖f‖ := by
    filter_upwards [(brownianCubeData_memLp_two z r f).coeFn_toLp] with y hy
    rw [Real.norm_eq_abs]
    exact hy.symm ▸ abs_extendCubeDatum_le_norm z r f y
  simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using
    eLpNorm_le_of_ae_bound (p := ∞) (brownianCubeLoad_memLp_top z r f).aestronglyMeasurable hBound

/-- An almost-everywhere bound on the classes of two continuous data is a pointwise bound. -/
theorem llres_pointwise_abs_sub_le (z : Vec d) (r : ℝ) (f g : openCube z r →ᵇ ℝ) {a : ℝ}
    (h : ∀ᵐ y ∂volume.restrict (openCube z r),
      |brownianCubeLoad z r f y - brownianCubeLoad z r g y| ≤ a)
    (x : openCube z r) : |f x - g x| ≤ a := by
  let Q := openCube z r
  let v (y : Vec d) := |extendCubeDatum Q f y - extendCubeDatum Q g y|
  have hv : ContinuousOn v Q :=
    ((brownianCubeData_continuousOn z r f).sub (brownianCubeData_continuousOn z r g)).abs
  have heq : v =ᵐ[volume.restrict Q] fun y => min (v y) a := by
    filter_upwards [h, (brownianCubeData_memLp_two z r f).coeFn_toLp,
      (brownianCubeData_memLp_two z r g).coeFn_toLp] with y hy hf hg
    have hvle : v y ≤ a := by
      dsimp only [v]
      rw [← hf, ← hg]
      exact hy
    exact (min_eq_left hvle).symm
  have hpt := Measure.eqOn_open_of_ae_eq heq (killed_openCube_domain z r).isOpen hv
    (hv.inf continuousOn_const) x.2
  have hle : v x.1 ≤ a := hpt.trans_le (min_le_right _ _)
  simpa only [v, domainExtension_of_mem x.2] using hle

variable [NeZero d]

/-- **Powers of the continuous resolvents, pointwise.** If the `L²` one-factor operators `λR_λ`, `λR̄_λ`
differ by at most `δ` in `L^∞ → L^∞`, the `k`th powers of the continuous resolvents differ by at most
`k δ ‖f‖` at every point of the cube. -/
theorem llres_powers_le (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
    (nu sigma : Set.Ioi (0 : ℝ)) (z : Vec d) {r : ℝ} (hr : 0 < r) (rate : Set.Ioi (0 : ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hAB : ∀ f : ScalarL2 (openCube z r), MemLp f ∞ (volume.restrict (openCube z r)) →
      lpNorm ⇑((rate.1 • brownianViscousResolvent hg j z r nu rate.property.le) f -
          (rate.1 • (toL2.comp (brownianDirichlet z r sigma rate.property.le))) f) ∞
        (volume.restrict (openCube z r)) ≤ δ * lpNorm f ∞ (volume.restrict (openCube z r)))
    (k : ℕ) (f : openCube z r →ᵇ ℝ) (x : openCube z r) :
    |(gaussianViscousCubeDiscountedResolvent hd hg j nu z hr rate)^[k] f x -
        (brownianCubeDiscountedResolvent hd z hr sigma rate)^[k] f x| ≤ k * δ * ‖f‖ := by
  set LA := rate.1 • brownianViscousResolvent hg j z r nu rate.property.le
  set LB := rate.1 • (toL2.comp (brownianDirichlet z r sigma rate.property.le))
  set A := gaussianViscousCubeDiscountedResolvent hd hg j nu z hr rate
  set B := brownianCubeDiscountedResolvent hd z hr sigma rate
  have hA : Function.Semiconj (brownianCubeLoad z r) A LA :=
    gaussian_viscousCubeLoad_discountedResolvent hd hg j nu z hr rate
  have hB : Function.Semiconj (brownianCubeLoad z r) B LB :=
    brownianCubeLoad_discountedResolvent hd z hr sigma rate
  have hA' : brownianCubeLoad z r (A^[k] f) = (LA ^ k) (brownianCubeLoad z r f) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hA.iterate_right k f
  have hB' : brownianCubeLoad z r (B^[k] f) = (LB ^ k) (brownianCubeLoad z r f) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hB.iterate_right k f
  have hpow := brownian_contracting_powers LA LB hδ
    (brownianViscousResolvent_discounted_contract hg j z r nu rate.property)
    (brownianDirichlet_discounted_contract z r sigma rate.property) hAB
    (brownianCubeLoad z r f) (brownianCubeLoad_memLp_top z r f) k
  have hnn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
  refine llres_pointwise_abs_sub_le z r _ _ ?_ x
  have hI := brownian_memLp_sub (brownianCubeLoad z r (A^[k] f)) (brownianCubeLoad z r (B^[k] f))
    (brownianCubeLoad_memLp_top z r _) (brownianCubeLoad_memLp_top z r _)
  have he := Lp.coeFn_sub (brownianCubeLoad z r (A^[k] f)) (brownianCubeLoad z r (B^[k] f))
  filter_upwards [he, ae_le_lpNorm_exponent_top hI] with y hy hy'
  rw [Real.norm_eq_abs, hy, Pi.sub_apply] at hy'
  refine hy'.trans ?_
  rw [hA', hB']
  exact hpow.trans (mul_le_mul_of_nonneg_left (llres_cubeLoad_lpNorm_le z r f) hnn)

end LagrangianIntermittency.Invariance.Resolvent
