module

public import SpontaneousStochasticity.Flux.Pairing
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Limit of the tested pairing

The flux moment converges while the centered potential tends to zero in
the conjugate Lebesgue space.
-/

public section

namespace SpontaneousStochasticity.Flux

open Filter Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

private theorem exists_flux_cutoffGradient_bound {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)) ≤ C := by
  let L : (Vec d →L[ℝ] ℝ) → HilbertVec d :=
    fun A => HilbertVec.ofVec (fun i => A (basisVec i))
  have hL : Continuous L := by
    exact (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
      (continuous_pi fun i => (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).continuous)
  have hL0 : L 0 = 0 := by
    change HilbertVec.ofVec (0 : Vec d) = 0
    exact map_zero (HilbertVec.continuousLinearEquivVec d).symm
  let D : Vec d → HilbertVec d := L ∘ fderiv ℝ χ
  have hDf : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hDc : Continuous D := hL.comp hDf
  have hDs : HasCompactSupport D := (hc.fderiv ℝ).comp_left hL0
  obtain ⟨C, hC⟩ := hDs.exists_bound_of_continuous hDc
  have hC₀ := (norm_nonneg (D 0)).trans (hC 0)
  refine ⟨C, hC₀, fun x => ?_⟩
  rw [euclideanNorm_eq_norm_ofVec]
  exact hC x

private theorem tendsto_flux_potential_moment {p : ℝ} (hp : 0 < p)
    (u : ℝ → H1Function Q₀)
    (hu : ∀ R, MemLp (u R).toFun (ENNReal.ofReal p) (volumeMeasureOn Q₀))
    (hzero : Tendsto (fun R => eLpNorm (u R).toFun (ENNReal.ofReal p) (volumeMeasureOn Q₀))
      atTop (nhds 0)) :
    Tendsto (fun R => (∫ x in Q₀, |u R x| ^ p) ^ (1 / p)) atTop (nhds 0) := by
  have hpot := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hzero
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have huEq (R : ℝ) :
      (eLpNorm (u R).toFun (ENNReal.ofReal p) (volumeMeasureOn Q₀)).toReal =
        (∫ x in Q₀, |u R x| ^ p) ^ (1 / p) := by
    rw [(hu R).eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity)]
    simp only [one_div, Real.norm_eq_abs]
  simpa only [Function.comp_def, huEq, ENNReal.toReal_zero] using hpot

/-- The Hölder estimate and strong vanishing of the potential imply the
tested flux-gradient limit on a realization. -/
theorem tendsto_flux_pairing_of_centeredLp [IsFiniteMeasure (volumeMeasureOn Q₀)]
    {q p : ℝ} (hqp : q.HolderConjugate p) (hq : q < 2)
    {F : ℝ → Vec d → Vec d} (u : ℝ → H1Function Q₀)
    (hF : ∀ R > 0, MemVectorL2 Q₀ (F R))
    (hdiv : ∀ R > 0, IsSolenoidalOn Q₀ (F R))
    {m : ℝ} (hm : Tendsto (fun R => ∫ x in Q₀, euclideanNorm (F R x) ^ q)
      atTop (nhds m))
    (hu : ∀ R, MemLp (u R).toFun (ENNReal.ofReal p) (volumeMeasureOn Q₀))
    (hzero : Tendsto (fun R => eLpNorm (u R).toFun (ENNReal.ofReal p) (volumeMeasureOn Q₀))
      atTop (nhds 0))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ Q₀) :
    Tendsto (fun R => ∫ x in Q₀, χ x * vecDot (F R x) ((u R).grad x)) atTop (nhds 0) := by
  obtain ⟨C, hC₀, hχD⟩ := exists_flux_cutoffGradient_bound hχ hc
  have hpot' := tendsto_flux_potential_moment hqp.symm.pos u hu hzero
  have hbound := ((hm.rpow_const (p := 1 / q) (Or.inr (one_div_nonneg.mpr hqp.nonneg))).mul hpot').const_mul C
  rw [mul_zero, mul_zero] at hbound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hFq : MemLp (fun x => euclideanNorm (F R x)) (ENNReal.ofReal q) (volumeMeasureOn Q₀) := by
    simp_rw [euclideanNorm_eq_norm_ofVec]
    exact (memHilbertVectorL2_hilbertifyVecField (hF R hR)).norm.mono_exponent (by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hq.le)
  rw [Real.norm_eq_abs, flux_integral_gradient_eq_neg (hF R hR) (hdiv R hR) (u R) hχ hc hsub, abs_neg]
  exact abs_flux_cutoff_pairing_le hqp hC₀ hχ hχD (hF R hR) hFq (hu R)

end SpontaneousStochasticity.Flux
