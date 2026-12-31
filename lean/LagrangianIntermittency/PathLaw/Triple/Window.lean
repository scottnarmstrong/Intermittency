module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import AnomalousScaling.Prelim.CountGeo.Paths
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.Laws.Joint.Window
import LagrangianIntermittency.Paths.Measurable.Path
import SpontaneousStochasticity.Brown.Clock
import SpontaneousStochasticity.Tight.DiscountedExit

/-!
# The windows of the stopped and of the unstopped path (§14, 11:61)

"On `{T(U) > t₀τ_n}` the path `X̃` is `(3^{−n}(X_{sτ_n} − X_0))_{s ≤ t₀}`": measurability of the two
windows, the comparison of their expectations for a quenched law with a small exit probability, and
the geometry of the cell `Q` containing `X_0`.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- `t ↦ t ∧ T(U)` is continuous. -/
theorem llpath1_continuous_stoppedTime (U : Set (Vec d)) (w : ContinuousPath (Vec d)) :
    Continuous fun t : ℝ≥0 ↦ stoppedTime U t w := by
  refine ENNReal.continuousOn_toNNReal.comp_continuous
    (ENNReal.continuous_coe.min continuous_const) fun t ↦ ?_
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)

/-- A time before the exit time is not changed by stopping. -/
theorem llpath1_stoppedTime_of_lt {U : Set (Vec d)} {t : ℝ≥0} {w : ContinuousPath (Vec d)}
    (h : (t : ℝ≥0∞) < ContinuousPath.exitTime U w) : stoppedTime U t w = t := by
  unfold stoppedTime
  rw [min_eq_left h.le, ENNReal.toNNReal_coe]

/-- The window of the stopped and rescaled path `s ↦ c (X_{sτ∧T(U)} − X_0)` is a measurable
function of the path. -/
theorem llpath1_measurable_stoppedWindow {U : Set (Vec d)} (hU : IsOpen U) (t₀ τ c : ℝ) :
    Measurable fun w : ContinuousPath (Vec d) ↦
      windowOf 0 t₀ τ fun t ↦ c • (w (stoppedTime U t w) - w 0) := by
  refine Laws.lljoint_measurable_windowOf (fun t ↦ ?_) fun w ↦ ?_
  · exact ((Paths.measurable_eval_stoppedTime hU t).sub
      (ContinuousMap.measurable_eval 0)).const_smul c
  · exact (((map_continuous w).comp ((llpath1_continuous_stoppedTime U w).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)))).sub
      continuous_const).const_smul c

/-- The window of the unstopped path `s ↦ c (X_{sτ} − x)` is a measurable function of the path. -/
theorem llpath1_measurable_window (t₀ τ c : ℝ) (x : Vec d) :
    Measurable fun w : ContinuousPath (Vec d) ↦ windowOf 0 t₀ τ fun t ↦ c • (w t - x) := by
  refine Laws.lljoint_measurable_windowOf (fun t ↦ ?_) fun w ↦ ?_
  · exact ((ContinuousMap.measurable_eval t).sub_const x).const_smul c
  · exact (((map_continuous w).comp (continuous_real_toNNReal.comp
      (continuous_subtype_val.mul continuous_const))).sub continuous_const).const_smul c

/-- Windows of processes which agree on the window are equal. -/
theorem llpath1_windowOf_congr {E : Type*} [TopologicalSpace E] [Zero E] {a b τ : ℝ}
    {f g : ℝ≥0 → E} (h : ∀ s : Set.Icc a b, f ((s : ℝ) * τ).toNNReal = g ((s : ℝ) * τ).toNNReal) :
    windowOf a b τ f = windowOf a b τ g := by
  have h' : (fun s : Set.Icc a b ↦ f ((s : ℝ) * τ).toNNReal) =
      fun s : Set.Icc a b ↦ g ((s : ℝ) * τ).toNNReal := funext h
  by_cases hf : Continuous fun s : Set.Icc a b ↦ f ((s : ℝ) * τ).toNNReal
  · refine ContinuousMap.ext fun s ↦ ?_
    rw [windowOf_apply hf, windowOf_apply (h' ▸ hf), h s]
  · unfold windowOf
    rw [dite_eq_right hf, dite_eq_right (h' ▸ hf)]

/-- Under a law started at `x` which leaves `U ⊆ V` before time `2 t₀ τ` with probability at most
`e`, the window of the path stopped at `T(V)` and the window of the unstopped path have the same
expectations of tests up to `2e`. -/
theorem llpath1_abs_integral_window_sub_le {L : Measure (ContinuousPath (Vec d))}
    [IsProbabilityMeasure L] {x : Vec d} (hx : ∀ᵐ w ∂L, w 0 = x) {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) {t₀ τ c e : ℝ} (hτ : 0 ≤ τ) (ht₀ : 0 ≤ t₀)
    (he : 0 ≤ e)
    (hexit : L {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal (2 * t₀ * τ)} ≤ ENNReal.ofReal e)
    {ψ : C(Set.Icc (0 : ℝ) t₀, Vec d) → ℝ} (hψ : Measurable ψ) (hψ1 : ∀ φ, |ψ φ| ≤ 1) :
    |∫ w, ψ (windowOf 0 t₀ τ fun t ↦ c • (w (stoppedTime V t w) - w 0)) ∂L -
        ∫ w, ψ (windowOf 0 t₀ τ fun t ↦ c • (w t - x)) ∂L| ≤ 2 * e := by
  set E : Set (ContinuousPath (Vec d)) :=
    {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal (t₀ * τ)} with hE
  have hEm : MeasurableSet E :=
    measurableSet_le (ContinuousPath.measurable_exitTime U hU) measurable_const
  have hLE : L.real E ≤ e := by
    refine ENNReal.toReal_le_of_le_ofReal he (le_trans (measure_mono fun w hw ↦ ?_) hexit)
    refine le_trans hw (ENNReal.ofReal_le_ofReal ?_)
    have := mul_nonneg ht₀ hτ
    linarith
  have hint : ∀ f : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d), Measurable f →
      Integrable (fun w ↦ ψ (f w)) L := fun f hf ↦
    Integrable.of_bound (hψ.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ hψ1 _)
  have h1 := hint _ (llpath1_measurable_stoppedWindow hV t₀ τ c)
  have h2 := hint _ (llpath1_measurable_window t₀ τ c x)
  rw [← integral_sub h1 h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := E.indicator fun _ ↦ (2 : ℝ))
    ((integrable_const _).indicator hEm) ?_).trans ?_
  · filter_upwards [hx] with w hw
    by_cases hwE : w ∈ E
    · rw [Set.indicator_of_mem hwE]
      exact (norm_sub_le _ _).trans ((add_le_add (hψ1 _) (hψ1 _)).trans_eq (by norm_num))
    · rw [Set.indicator_of_notMem hwE]
      have heq : (windowOf 0 t₀ τ fun t ↦ c • (w (stoppedTime V t w) - w 0)) =
          windowOf 0 t₀ τ fun t ↦ c • (w t - x) := by
        refine llpath1_windowOf_congr fun s ↦ ?_
        have hlt : ((((s : ℝ) * τ).toNNReal : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U w :=
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right s.2.2 hτ)).trans_lt
            (not_le.1 hwE)
        rw [llpath1_stoppedTime_of_lt
          (hlt.trans_le (ContinuousPath.exitTime_mono hUV w)), hw]
      rw [heq, sub_self, norm_zero]
  · rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hLE zero_le_two

/-- The point `x` is within `3^n/2` of the centre of its cell. -/
theorem llpath1_norm_sub_cell_le (n : ℤ) (x : Vec d) :
    ‖x - latticePt n (cellOf n x)‖ ≤ (3 : ℝ) ^ n / 2 := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have he : (x - latticePt n (cellOf n x) : Vec d) i =
      3 ^ n * (x i / 3 ^ n - round (x i / 3 ^ n)) := by
    change x i - 3 ^ n * (round (x i / 3 ^ n) : ℝ) = _
    rw [mul_sub, mul_div_cancel₀ _ h3.ne']
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos h3]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) h3.le).trans_eq (by ring)

/-- The point `x` is in every concentric enlargement `y_Q + □_l`, `l > n`, of its cell `Q`. -/
theorem llpath1_mem_cube_cell {n l : ℤ} (hl : n < l) (x : Vec d) :
    x ∈ cube (latticePt n (cellOf n x)) l := by
  rw [mem_cube_iff_norm_sub_lt]
  exact (llpath1_norm_sub_cell_le n x).trans_lt (div_lt_div_of_pos_right
    (zpow_lt_zpow_right₀ (by norm_num) hl) two_pos)

end LagrangianIntermittency.PathLaw
