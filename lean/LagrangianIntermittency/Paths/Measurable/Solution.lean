module

public import LagrangianIntermittency.Frozen.continuousSolution_eq
public import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Paths.Measurable.Lin
import IntermittentField.Inviscid.Bridge.Measurability
import SpontaneousStochasticity.Reversal.PairingSupport

/-!
# Joint measurability of the continuous representative (*Lagrangian intermittency*, Lemma 7.3, 07:71–73)

`(ω, ξ, x) ↦ u_m[ξ](x)` is Borel. For fixed `x` it is the limit of the averages over
`B_{1/(n+1)}(x) ∩ □_m` of the zero-trace correction (measurable in `(ω, ξ)` by
`ivbridge_measurable_solution`) plus `ℓ_ξ(x)`; for fixed `(ω, ξ)` it is continuous in `x`
(Carathéodory).
-/

public section

open MeasureTheory Metric Filter Topology Homogenization DivergenceFormProcess.Form AnomalousScaling
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 IntermittentField SpontaneousStochasticity
open scoped ENNReal

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- The zero-trace correction `u_m[e_i] − ℓ_{e_i}` of the sample `ω`. -/
@[expose] noncomputable def zeroTraceCoord [NeZero d] (M : ABKModel d) (m : ℤ) (i : Fin d)
    (ω : ℤ → ShellField d) : ZeroTraceSobolev (cube (0 : Vec d) m) :=
  solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0

/-- `ω ↦ u_m[e_i] − ℓ_{e_i} ∈ H¹₀(□_m)` is strongly measurable. -/
theorem stronglyMeasurable_zeroTraceCoord [NeZero d] (M : ABKModel d) (m : ℤ) (i : Fin d) :
    StronglyMeasurable (zeroTraceCoord M m i) := by
  have h := (ivbridge_measurable_solution (d := d) m (Pi.single i 1)).comp_measurable
    (g := fun ω : ℤ → ShellField d ↦ ((⟨M.nu, M.nu_pos⟩ : {v : ℝ // 0 < v}), ω))
    (measurable_const.prodMk measurable_id)
  exact h

/-- `continuousSolution` is the continuous representative. -/
theorem isContinuousRep_continuousSolution [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    IsContinuousRep (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ
      (continuousSolution M m ξ ω) := by
  obtain ⟨u, hu, -⟩ := existsUnique_isContinuousRep_cube M m 0 m ξ ω
  rwa [continuousSolution_eq M hu]

/-- The cell `B_{1/(n+1)}(x) ∩ □_m`. -/
private def ballCell (m : ℤ) (x : Vec d) (n : ℕ) : Set (Vec d) :=
  closedBall x (1 / ((n : ℝ) + 1)) ∩ cube 0 m

private theorem measurableSet_ballCell (m : ℤ) (x : Vec d) (n : ℕ) :
    MeasurableSet (ballCell m x n) :=
  isClosed_closedBall.measurableSet.inter (cube_isDomain (0 : Vec d) m).1.measurableSet

/-- The average over `ballCell m x n` of the zero-trace correction of slope `ξ`, written through
the coordinate corrections. -/
private noncomputable def cellAverage [NeZero d] (M : ABKModel d) (m : ℤ) (x : Vec d) (n : ℕ)
    (p : (ℤ → ShellField d) × Vec d) : ℝ :=
  haveI : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  (volume (ballCell m x n)).toReal⁻¹ * ∑ i, p.2 i *
    scalarL2SetIntegralCLM (U := cube 0 m) (ballCell m x n) (measurableSet_ballCell m x n)
      (ZeroTraceSobolev.toL2 (zeroTraceCoord M m i p.1))

private theorem measurable_cellAverage [NeZero d] (M : ABKModel d) (m : ℤ) (x : Vec d) (n : ℕ) :
    Measurable (cellAverage M m x n) := by
  have : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  refine ((measurable_pi_apply i).comp measurable_snd).mul ?_
  exact ((scalarL2SetIntegralCLM (U := cube 0 m) (ballCell m x n)
    (measurableSet_ballCell m x n)).continuous.comp
    ZeroTraceSobolev.toL2.continuous).comp_stronglyMeasurable
    ((stronglyMeasurable_zeroTraceCoord M m i).comp_measurable measurable_fst) |>.measurable

/-- Averages of a continuous function over shrinking cells of positive measure converge to its
value at the center. -/
private theorem tendsto_cellAverage {f : Vec d → ℝ} (hf : Continuous f) {x : Vec d}
    {S : ℕ → Set (Vec d)}
    (hsub : ∀ n, S n ⊆ closedBall x (1 / ((n : ℝ) + 1)))
    (hpos : ∀ n, 0 < volume (S n)) :
    Tendsto (fun n ↦ (volume (S n)).toReal⁻¹ * ∫ y in S n, f y) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := x)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hfin : volume (S n) < ∞ :=
    (measure_mono (hsub n)).trans_lt measure_closedBall_lt_top
  have hpos' : 0 < (volume (S n)).toReal := ENNReal.toReal_pos (hpos n).ne' hfin.ne
  have hr : 1 / ((n : ℝ) + 1) < δ := by
    refine lt_of_le_of_lt ?_ hN
    gcongr
  have hint : IntegrableOn f (S n) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x _)).mono_set (hsub n)
  have : IsFiniteMeasure (volume.restrict (S n)) := ⟨by simpa using hfin⟩
  have key : (volume (S n)).toReal⁻¹ * (∫ y in S n, f y) - f x =
      (volume (S n)).toReal⁻¹ * ∫ y in S n, (f y - f x) := by
    rw [integral_sub hint (integrable_const _), setIntegral_const, smul_eq_mul]
    simp only [Measure.real, mul_sub]
    field_simp
  rw [Real.dist_eq, key, abs_mul, abs_of_pos (inv_pos.2 hpos')]
  have hb : ‖∫ y in S n, (f y - f x)‖ ≤ ε / 2 * (volume (S n)).toReal := by
    refine norm_setIntegral_le_of_norm_le_const (C := ε / 2) hfin ?_
    intro y hy
    have h1 : dist y x < δ := lt_of_le_of_lt (mem_closedBall.1 (hsub n hy)) hr
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hfδ h1).le
  calc (volume (S n)).toReal⁻¹ * |∫ y in S n, (f y - f x)|
      ≤ (volume (S n)).toReal⁻¹ * (ε / 2 * (volume (S n)).toReal) := by
        gcongr
        exact hb
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The coordinate form of the cell average is the cell average of `u_m[ξ] − ℓ_ξ`. -/
private theorem cellAverage_eq [NeZero d] (M : ABKModel d) (m : ℤ) (x : Vec d) (n : ℕ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    cellAverage M m x n (ω, ξ) = (volume (ballCell m x n)).toReal⁻¹ *
      ∫ y in ballCell m x n, (continuousSolution M m ξ ω y - vecDot ξ y) := by
  have : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  have hsub : ballCell m x n ⊆ cube 0 m := Set.inter_subset_right
  have hlin := congrArg (fun z ↦ scalarL2SetIntegralCLM (U := cube 0 m) (ballCell m x n)
      (measurableSet_ballCell m x n) (ZeroTraceSobolev.toL2 z))
    (solutionZeroTrace_eq_sum (cube_isDomain (0 : Vec d) m)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ)
  simp only [map_sum, map_smul, smul_eq_mul] at hlin
  unfold cellAverage
  congr 1
  refine Eq.trans hlin.symm ?_
  rw [scalarL2SetIntegralCLM_apply]
  obtain ⟨-, -, hae⟩ := isContinuousRep_continuousSolution M m ξ ω
  rw [Measure.restrict_restrict (measurableSet_ballCell m x n), Set.inter_eq_left.2 hsub]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with y hy
  rw [hy]
  simp [TwoLevel.solutionFun]

/-- At a point of `□̄_m` the cell averages converge to `u_m[ξ](x) − ℓ_ξ(x)`. -/
private theorem tendsto_cellAverage_continuousSolution [NeZero d] (M : ABKModel d) (m : ℤ)
    {x : Vec d} (hx : x ∈ closure (cube (0 : Vec d) m)) (ω : ℤ → ShellField d) (ξ : Vec d) :
    Tendsto (fun n ↦ cellAverage M m x n (ω, ξ)) atTop
      (𝓝 (continuousSolution M m ξ ω x - vecDot ξ x)) := by
  simp_rw [cellAverage_eq]
  have hc := (isContinuousRep_continuousSolution M m ξ ω).1
  refine tendsto_cellAverage (f := fun y ↦ continuousSolution M m ξ ω y - vecDot ξ y)
    (hc.sub (Reversal.reversal_continuous_vecDot.comp (continuous_const.prodMk continuous_id)))
    (fun n ↦ Set.inter_subset_left) fun n ↦ ?_
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 hx (1 / ((n : ℝ) + 1)) (by positivity)
  refine lt_of_lt_of_le ?_ (measure_mono (s := ball x (1 / ((n : ℝ) + 1)) ∩ cube 0 m) ?_)
  · refine (isOpen_ball.inter (cube_isDomain (0 : Vec d) m).1).measure_pos volume ⟨y, ?_, hy⟩
    simpa [dist_comm] using hyx
  · exact Set.inter_subset_inter_left _ ball_subset_closedBall

/-- For fixed `x`, `(ω, ξ) ↦ u_m[ξ](x)` is measurable. -/
private theorem measurable_continuousSolution_prod [NeZero d] (M : ABKModel d) (m : ℤ) (x : Vec d) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦ continuousSolution M m p.2 p.1 x := by
  by_cases hx : x ∈ closure (cube (0 : Vec d) m)
  · have hm : ∀ n, Measurable fun p : (ℤ → ShellField d) × Vec d ↦
        cellAverage M m x n p + vecDot p.2 x := fun n ↦
      (measurable_cellAverage M m x n).add
        ((Reversal.reversal_continuous_vecDot.comp
        (continuous_id.prodMk continuous_const)).measurable.comp measurable_snd)
    have hl : Tendsto (fun n (p : (ℤ → ShellField d) × Vec d) ↦
          cellAverage M m x n p + vecDot p.2 x)
        atTop (𝓝 fun p ↦ continuousSolution M m p.2 p.1 x) := by
      refine tendsto_pi_nhds.2 fun p ↦ ?_
      have := (tendsto_cellAverage_continuousSolution M m hx p.1 p.2).add_const (vecDot p.2 x)
      rwa [sub_add_cancel] at this
    exact measurable_of_tendsto_metrizable hm hl
  · have hx' : x ∉ cube (0 : Vec d) m := fun h ↦ hx (subset_closure h)
    have : (fun p : (ℤ → ShellField d) × Vec d ↦ continuousSolution M m p.2 p.1 x) =
        fun p ↦ vecDot p.2 x :=
      funext fun p ↦ (isContinuousRep_continuousSolution M m p.2 p.1).2.1 x hx'
    rw [this]
    exact (Reversal.reversal_continuous_vecDot.comp
      (continuous_id.prodMk continuous_const)).measurable.comp measurable_snd

/-- **Lemma 7.3, the continuous representative.** `(ω, ξ, x) ↦ u_m[ξ](x)` is Borel. -/
theorem measurable_continuousSolution [NeZero d] (M : ABKModel d) (m : ℤ) :
    Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦
      continuousSolution M m q.2.1 q.1 q.2.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : Vec d) (p : (ℤ → ShellField d) × Vec d) ↦ continuousSolution M m p.2 p.1 x)
    (fun p ↦ (isContinuousRep_continuousSolution M m p.2 p.1).1)
    (measurable_continuousSolution_prod M m)
  have h2 := h.comp ((measurable_snd.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h2

end LagrangianIntermittency.Paths
