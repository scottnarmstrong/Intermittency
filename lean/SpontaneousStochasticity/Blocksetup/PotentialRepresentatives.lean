module

public import SpontaneousStochasticity.Classical.CampanatoAverages
public import SpontaneousStochasticity.Pairing.Basic
import Homogenization.Sobolev.Foundations.H1Graph.Graph
import Homogenization.Ambient.Euclidean
import Algsuperdiff.Section4.Support.NormalizedL2

/-! # Continuous representatives and oscillation of Sobolev potentials -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Filter
open scoped ENNReal Topology

/-- Finite Hölder seminorm with a positive exponent gives continuity on
the observation set. -/
theorem blocksetup_continuousOn_of_holder {d : ℕ} {V : Set (Vec d)} {f : Vec d → ℝ}
    {α : ℝ} (hα : 0 < α) (hf : Pairing.pairingHolderSeminormOn V α f < ∞) :
    ContinuousOn f V := by
  let S := Pairing.pairingHolderSeminormOn V α f
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun y : Vec d => euclideanDist y x) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact ((HilbertVec.ofVecL d).continuous.sub continuous_const).norm
  have hz : Tendsto (fun y : Vec d => S.toReal * euclideanDist y x ^ α) (𝓝[V] x) (𝓝 0) := by
    have H := ((continuous_const (y := S.toReal)).mul ((Real.continuous_rpow_const hα.le).comp hc)).continuousWithinAt
      (s := V) (x := x)
    change Tendsto (fun y : Vec d => S.toReal * euclideanDist y x ^ α) _
      (𝓝 (S.toReal * euclideanDist x x ^ α)) at H
    simpa [Real.zero_rpow hα.ne'] using H
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with y hy
  by_cases he : y = x
  · subst y
    simp [Real.zero_rpow hα.ne']
  have hb : ENNReal.ofReal (‖f y - f x‖ / euclideanDist y x ^ α) ≤ S := by
    exact le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le x
      (le_iSup_of_le hx (le_iSup_of_le he le_rfl))))
  have hpos : 0 < euclideanDist y x ^ α := Real.rpow_pos_of_pos
    ((euclideanDist_nonneg _ _).lt_of_ne (Ne.symm (mt euclideanDist_eq_zero_iff.mp he))) _
  have hb' := ENNReal.toReal_mono hf.ne hb
  rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hpos.le)] at hb'
  exact (div_le_iff₀ hpos).mp hb'

/-- Replace the values on the inner set by a continuous representative,
retaining the weak gradient and the scalar L² class on the parent. -/
theorem exists_blocksetup_representative {d : ℕ} {U V : Set (Vec d)}
    (hV : MeasurableSet V) (u : H1Function U) (v : Vec d → ℝ)
    (hv : v =ᵐ[volume.restrict V] u.toFun) :
    ∃ w : H1Function U, w.grad = u.grad ∧ w.toScalarL2 = u.toScalarL2 ∧
      w.toFun =ᵐ[volume.restrict U] u.toFun ∧ Set.EqOn w.toFun v V := by
  classical
  let f := V.piecewise v u.toFun
  have hfu : f =ᵐ[volume.restrict U] u.toFun := by
    have h := (ae_restrict_iff' hV).mp hv
    filter_upwards [ae_mono (Measure.restrict_le_self (s := U)) h] with x hx
    by_cases hmem : x ∈ V
    · exact (Set.piecewise_eq_of_mem V v u.toFun hmem).trans (hx hmem)
    · exact Set.piecewise_eq_of_notMem V v u.toFun hmem
  have hweak : HasWeakGradientOn U f u.grad := by
    intro i φ hφ hc hs
    calc
      _ = ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) :=
        integral_congr_ae (hfu.mono fun x hx => congrArg (· * (fderiv ℝ φ x) (basisVec i)) hx)
      _ = _ := u.hasWeakGradient i φ hφ hc hs
  let w : H1Function U := ⟨f, u.grad, (memLp_congr_ae hfu).mpr u.memL2, u.gradMemL2, hweak⟩
  refine ⟨w, rfl, Lp.ext (w.coeFn_toScalarL2.trans (hfu.trans u.coeFn_toScalarL2.symm)), hfu, ?_⟩
  exact fun _ hx => Set.piecewise_eq_of_mem V v u.toFun hx

/-- The normalized oscillation depends continuously on the scalar L² class. -/
theorem blocksetup_oscillation_eq_norm {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (w : H1Function U) :
    Classical.normalizedCubeOscillation U w.toFun =
      Real.sqrt (volume U).toReal⁻¹ * ‖subAverageValueCLM w.toScalarL2‖ := by
  let u := w.subAverage
  have hval (x : Vec d) : u.toFun x = w.toFun x - volumeAverage U w.toFun := by
    change w.toFun x + (-volumeAverage U w.toFun) = _
    rw [sub_eq_add_neg]
  have hJ := u.memL2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hJ
  have he : ‖u.toScalarL2‖ = Real.sqrt (∫ x in U, (u.toFun x) ^ 2) := by
    change ‖u.memL2.toLp u.toFun‖ = _
    rw [Lp.norm_toLp, hJ, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg (fun _ => by positivity)) _), ← one_div, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← w.toScalarL2_subAverage_eq_subAverageValueCLM, he,
    Classical.normalizedCubeOscillation, normalizedL2On, volumeAverage, Real.sqrt_mul (by positivity)]
  simp only [hval]

end SpontaneousStochasticity.Blocksetup
