module

public import MatrixChaos.Energy.Rank.Algebra
public import MatrixChaos.Common.Radon.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Common.Radon.Representation
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix

/-! Transfer of principal areas through the vague energy restart identity. -/

public section

open MeasureTheory Matrix
open scoped ENNReal CompactlySupported

namespace MatrixChaos.Energy

variable {d : ℕ}


private theorem restart_trace_bound {D : (Matrix (Fin d) (Fin d) ℝ)} (hD : D.PosSemidef) (ht : D.trace = 1) (H : (Matrix (Fin d) (Fin d) ℝ)) :
    (Hᵀ * D * H).trace ≤ ∑ i, ∑ j, ∑ k, |H k i| * |H j i| := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc
    H k i * D k j * H j i ≤ |H k i * D k j * H j i| := le_abs_self _
    _ = |H k i| * |D k j| * |H j i| := by rw [abs_mul, abs_mul]
    _ ≤ _ := by
      have h := posSemidef_abs_apply_le_trace hD k j
      rw [ht] at h
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (abs_nonneg (H j i))

/-- The area density of a restarted measure is bounded by the coordinate area of the
stretching matrix, integrated against the untransformed trace. -/
theorem lintegral_principalArea_le_of_restart {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {D D' A : (EuclideanSpace ℝ (Fin d)) → (Matrix (Fin d) (Fin d) ℝ)}
    (hμ : IsSymPosRadon μ D) (hν : IsSymPosRadon ν D') (hA : Continuous A)
    (a : (EuclideanSpace ℝ (Fin d)) ≃ₜ (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (f : C_c((EuclideanSpace ℝ (Fin d)), ℝ)), matrixIntegral μ (fun x => f x • D x) =
      c • matrixIntegral ν (fun y => f (a y) • ((A y)ᵀ * D' y * A y)))
    (e : Fin 2 → Fin d) {f : (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x * principalArea e (D x)) ∂μ) ≤
      ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (f (a y) * wedgeNorm (fun i => (A y).col (e i))) ∂ν := by
  let B (y : (EuclideanSpace ℝ (Fin d))) := c • ((A y)ᵀ * D' y * A y)
  let t (y : (EuclideanSpace ℝ (Fin d))) := (B y).trace
  have hB (y : (EuclideanSpace ℝ (Fin d))) : (B y).PosSemidef := by
    simpa only [B, conjTranspose_eq_transpose_of_trivial] using
      ((hν.posSemidef y).conjTranspose_mul_mul_same (A y)).smul hc
  have ht (y : (EuclideanSpace ℝ (Fin d))) : 0 ≤ t y := (hB y).trace_nonneg
  have hBm : Measurable B := by
    have hm (i j : Fin d) : Measurable fun y => B y i j := by
      simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      exact (Finset.measurable_sum _ fun k _ =>
        (Finset.measurable_sum _ fun l _ =>
          (hA.matrix_elem l i).measurable.mul (hν.measurable_apply l k)).mul
          (hA.matrix_elem k j).measurable).const_mul c
    exact Measurable.of_eval fun i => Measurable.of_eval (hm i)
  have htm : Measurable t := Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hBm)
  let ν' := ν.withDensity (fun y => ENNReal.ofReal (t y))
  let μ' := ν'.map a
  let G (y : (EuclideanSpace ℝ (Fin d))) := if t y = 0 then D (a y) else (t y)⁻¹ • B y
  let D'' (x : (EuclideanSpace ℝ (Fin d))) := G (a.symm x)
  have hnorm (y : (EuclideanSpace ℝ (Fin d))) : t y • G y = B y := by
    by_cases hz : t y = 0
    · have hzero := (hB y).trace_eq_zero_iff.mp hz
      simp only [G, hz, ite_true, zero_smul, hzero]
    · simp only [G, hz, ite_false, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hGm : Measurable G := by
    refine Measurable.ite (htm (measurableSet_singleton 0)) (hμ.measurable.comp a.continuous.measurable) ?_
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      htm.inv.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hBm))
  have : IsLocallyFiniteMeasure ν := hν.locallyFinite
  have : IsLocallyFiniteMeasure ν' := by
    let g (y : (EuclideanSpace ℝ (Fin d))) := c * ∑ i, ∑ j, ∑ k, |A y k i| * |A y j i|
    have hg : Continuous g := continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (hA.matrix_elem k i).abs.mul (hA.matrix_elem j i).abs)
    have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := ν) hg
    apply Measure.isLocallyFiniteMeasure_of_le (μ := ν.withDensity fun y => ENNReal.ofReal (g y))
    exact withDensity_mono (.of_forall fun y => ENNReal.ofReal_le_ofReal
      (by simpa only [t, B, trace_smul, smul_eq_mul] using
        mul_le_mul_of_nonneg_left (restart_trace_bound (hν.posSemidef y) (hν.trace_eq_one y) (A y)) hc))
  have : IsLocallyFiniteMeasure μ' := by
    constructor
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    rw [Measure.map_apply a.continuous.measurable Metric.isClosed_closedBall.measurableSet]
    have hK : IsCompact (a ⁻¹' Metric.closedBall x 1) := by
      rw [← a.image_symm]
      exact (isCompact_closedBall _ _).image a.symm.continuous
    exact hK.measure_lt_top
  have hμ' : IsSymPosRadon μ' D'' := by
    refine ⟨inferInstance, hGm.comp a.symm.continuous.measurable, ?_, ?_⟩
    · intro x
      by_cases hz : t (a.symm x) = 0
      · simpa only [D'', G, hz, ite_true] using hμ.posSemidef (a (a.symm x))
      · simpa only [D'', G, hz, ite_false] using
          (hB (a.symm x)).smul (inv_nonneg.mpr (ht _))
    · intro x
      by_cases hz : t (a.symm x) = 0
      · simpa only [D'', G, hz, ite_true] using hμ.trace_eq_one (a (a.symm x))
      · simp only [D'', G, hz, ite_false, trace_smul, smul_eq_mul, show
          (B (a.symm x)).trace = t (a.symm x) from rfl, inv_mul_cancel₀ hz]
  have heq : μ = μ' ∧ D =ᵐ[μ] D'' := by
    refine isSymPosRadon_unique hμ hμ' fun f => ?_
    rw [h f]
    ext i j
    change c * (∫ y, f (a y) * ((A y)ᵀ * D' y * A y) i j ∂ν) =
      ∫ x, f x * D'' x i j ∂μ'
    change _ = ∫ x, f x * D'' x i j ∂(Measure.map a.toMeasurableEquiv ν')
    rw [← integral_const_mul, integral_map_equiv,
      integral_withDensity_eq_integral_toReal_smul htm.ennreal_ofReal (.of_forall fun _ =>
        ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change c * (f (a y) * ((A y)ᵀ * D' y * A y) i j) =
      (ENNReal.ofReal (t y)).toReal • (f (a y) * D'' (a y) i j)
    rw [ENNReal.toReal_ofReal (ht _)]
    simp only [D'', a.symm_apply_apply, smul_eq_mul]
    have hh := congrFun (congrFun (hnorm y) i) j
    change t y * G y i j = c * ((A y)ᵀ * D' y * A y) i j at hh
    calc
      _ = f (a y) * (c * ((A y)ᵀ * D' y * A y) i j) := by ring
      _ = _ := by rw [← hh]; ring
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x * principalArea e (D'' x)) ∂μ' := by
      rw [← heq.1]
      exact lintegral_congr_ae (heq.2.mono fun x hx => congrArg (fun M => ENNReal.ofReal (f x * principalArea e M)) hx)
    _ = ∫⁻ y, ENNReal.ofReal (t y * (f (a y) * principalArea e (G y))) ∂ν := by
      change (∫⁻ x, ENNReal.ofReal (f x * principalArea e (D'' x)) ∂(Measure.map
        a.toMeasurableEquiv ν')) = _
      rw [lintegral_map_equiv _ a.toMeasurableEquiv,
        lintegral_withDensity_eq_lintegral_mul _ htm.ennreal_ofReal]
      · apply lintegral_congr
        intro y
        rw [ENNReal.ofReal_mul (ht y)]
        change ENNReal.ofReal (t y) * ENNReal.ofReal (f (a y) * principalArea e (D'' (a y))) =
          ENNReal.ofReal (t y) * ENNReal.ofReal (f (a y) * principalArea e (G y))
        simp only [D'', a.symm_apply_apply]
      · exact (((hf.comp a.continuous.measurable).mul
          ((continuous_principalArea e).measurable.comp
            (hGm.comp (a.symm.continuous.measurable.comp a.continuous.measurable))))).ennreal_ofReal
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro y
      dsimp only
      rw [mul_left_comm, ← principalArea_smul e (ht y), hnorm]
      change ENNReal.ofReal (f (a y) * principalArea e (c • ((A y)ᵀ * D' y * A y))) ≤ _
      rw [principalArea_smul e hc, ← ENNReal.ofReal_mul hc, mul_left_comm c]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (hf₀ (a y))
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [hν.trace_eq_one y, one_mul] using principalArea_conj_le e (A y) (hν.posSemidef y)

end MatrixChaos.Energy
