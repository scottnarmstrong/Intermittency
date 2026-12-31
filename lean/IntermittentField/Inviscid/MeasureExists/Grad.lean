module

public import IntermittentField.Inviscid.Scaling.Cells
public import IntermittentField.Inviscid.Bridge.Cutoff
public import IntermittentField.Frozen.Defs.gradMatrix
import IntermittentField.Inviscid.Scaling.Average

/-!
# The gradient matrix under dilation (Theorem 3.1(d), scaling in `m`)

`ivmex_gradMatrix_dilate`: on the regularity event, `J^{(0,ν')}(T_m ω)(y) = J^{(m,ν)}(ω)(3^m y)` for a.e.
`y ∈ D`, `ν' = 3^{-γm} ν`. It is the density version of `ivscale_cubeMatrix`: both sides are
integrable (the gradients are in `L²` of a bounded cube) and have the same integral over every measurable
`Q ⊆ D`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Fresh Filter Topology Set
open DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The entries of `J_m` are integrable on `□_m`. -/
theorem ivmex_integrable_gradMatrix {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) (i k : Fin d) :
    Integrable (fun y ↦ gradMatrix hν m ω y i k) (volume.restrict (cube (0 : Vec d) m)) := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
  have h := ((memLp_const (Pi.single k 1 : Vec d)).add (Lp.memLp
    (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (solutionZeroTrace (cube 0 m)
      (cube_isDomain 0 m) (coeffField ν m ω)
      (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) (Pi.single k 1) 0))))).integrable
    one_le_two
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).integrable_comp h

omit [NeZero d] in
/-- Integrability transfers along the dilation `y ↦ r y`. -/
theorem ivmex_integrable_dilate {r : ℝ} (hr : 0 < r) {U : Set (Vec d)} (hU : MeasurableSet U)
    {g : Vec d → ℝ} (hg : Integrable g (volume.restrict (r • U))) :
    Integrable (fun y ↦ g (r • y)) (volume.restrict U) := by
  have hg' : Integrable ((r • U).indicator g) := (integrable_indicator_iff (hU.const_smul₀ r)).2 hg
  have := hg'.comp_smul hr.ne'
  refine (integrable_indicator_iff hU).1 (this.congr (Eventually.of_forall fun x ↦ ?_))
  by_cases hx : x ∈ U
  · simp only [indicator, hx, ite_true, Set.smul_mem_smul_set hx]
  · simp only [indicator, hx, ite_false, (Set.smul_mem_smul_set_iff₀ hr.ne' U x).not.2 hx]

/-- **The gradient matrix under dilation**, a.e. on `D`. -/
theorem ivmex_gradMatrix_dilate (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) 0),
      gradMatrix (ivscale_viscosity M.gamma m ν).2 0 (Shell.dilate M.gamma m ω) y =
        gradMatrix ν.2 m ω ((3 : ℝ) ^ m • y) := by
  have hr : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hC : MeasurableSet (cube (0 : Vec d) 0) := (cube_isDomain 0 0).1.measurableSet
  have hCm : (3 : ℝ) ^ m • cube (0 : Vec d) 0 = cube 0 m := by
    simpa using (zero_cube_dilation (d := d) 0 m).symm
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 0).2.1.measure_lt_top.ne
  have hae : ∀ i k : Fin d, (fun y ↦ gradMatrix (ivscale_viscosity M.gamma m ν).2 0
      (Shell.dilate M.gamma m ω) y i k) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun y ↦ gradMatrix ν.2 m ω ((3 : ℝ) ^ m • y) i k := fun i k ↦ by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ ↦
      (ivmex_integrable_gradMatrix _ 0 _ i k).integrableOn) (fun s _ _ ↦
      (ivmex_integrable_dilate hr hC (by rw [hCm]; exact ivmex_integrable_gradMatrix ν.2 m ω i k)).integrableOn)
      fun s hs _ ↦ ?_
    have hQ : s ∩ cube (0 : Vec d) 0 ⊆ cube 0 0 := inter_subset_right
    have hcm := ivscale_cubeMatrix M hγ hω 0 m ν hQ
    rw [zero_add] at hcm
    have h1 := congrFun (congrFun hcm i) k
    simp only [cubeMatrix, AnomalousScaling.cubeAverage, volumeAverageVec, Matrix.of_apply] at h1
    rw [ivscale_volumeAverage hr] at h1
    unfold volumeAverage at h1
    rw [Measure.restrict_restrict hs]
    by_cases h0 : (volume (s ∩ cube (0 : Vec d) 0)).toReal = 0
    · have := (ENNReal.toReal_eq_zero_iff _).1 h0
      rcases this with h | h
      · rw [Measure.restrict_eq_zero.2 h, integral_zero_measure, integral_zero_measure]
      · exact absurd h (measure_mono (hQ.trans le_rfl) |>.trans_lt
          (cube_isDomain (d := d) 0 0).2.1.measure_lt_top).ne
    · exact (mul_right_inj' (inv_ne_zero h0)).1 h1.symm
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hae i)] with y hy
  ext i k
  exact hy i k

end IntermittentField
