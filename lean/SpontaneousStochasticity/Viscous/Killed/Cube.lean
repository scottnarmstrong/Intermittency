module

public import SpontaneousStochasticity.Viscous.Kernel.Barrier
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExcessiveCubeData
public import MarkovProcess.Killed.GluingLocal
import SpontaneousStochasticity.Viscous.Killed.Comparison
import SpontaneousStochasticity.Viscous.Kernel.Identification
import SpontaneousStochasticity.FractionalNecas.OpenCube
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Killed resolvents on centered cubes

The deterministic localized tail has a common vanishing bound on each fixed
exhaustion collar. The cube barrier supplies the continuous zero extension
of the positive-shift part solution.

Adapted from the Superdiffusion library:
`Algsuperdiff/StochasticProcess/Common/DivergenceForm/WholeSpace/CruxStreamCube.lean`,
`Algsuperdiff/StochasticProcess/Common/DivergenceForm/WholeSpace/CruxStreamPenalization.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open Algsuperdiff.Section5.Field DivergenceFormProcess.Decay DivergenceFormProcess.Form
  Filter Homogenization MarkovProcess MarkovProcess.Semigroup MarkovProcess.SubMarkovKernelSemigroup
  MeasureTheory Set Topology
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

omit [NeZero d] in
private theorem continuous_collar_euclideanNorm :
    Continuous (euclideanNorm (d := d)) := by
  change Continuous (fun x : Vec d => euclideanNorm x)
  simp_rw [euclideanNorm_eq_norm_ofVec]
  exact (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).norm

private theorem continuous_viscous_unit_tail (mu : PositiveShift) :
    Continuous (fun x => (viscousLocalizedSplit hgamma j nu hd).tail mu x 1) := by
  let L := viscousLocalizedSplit hgamma j nu hd
  let A := viscousAnalyticData hgamma j nu hd
  have ht : Continuous (fun x : Vec d => 1 + euclideanNorm x) :=
    continuous_const.add continuous_collar_euclideanNorm
  have htpos (x : Vec d) : 0 < 1 + euclideanNorm x :=
    add_pos_of_pos_of_nonneg one_pos (euclideanNorm_nonneg x)
  have hc : Continuous (fun x => L.clippedFreezingRadius x 1) := by
    simp only [L, WholeSpaceLocalizedSplitData.clippedFreezingRadius,
      viscousLocalizedSplit_freezingRadius]
    exact ((continuous_const.div ht fun x => (htpos x).ne').rpow_const
      (fun _ => Or.inr (div_nonneg (by norm_num) hgamma.1.le))).min continuous_const
  have hrough : Continuous (fun x => L.roughBound x 1) := by
    simp only [L, viscousLocalizedSplit_roughBound, streamLogWeight]
    have harg := ht.add (continuous_const (y := (1 : ℝ)))
    exact continuous_const.mul (continuous_const.add
      (harg.log fun x => (add_pos (htpos x) one_pos).ne'))
  have hsmooth : Continuous (fun x => L.smoothDivBound x 1) := by
    simpa only [L, viscousLocalizedSplit_roughBound, viscousLocalizedSplit_smoothDivBound]
      using hrough
  let Lambda := fun x => localizedAgmonUpper A.nu (mu : ℝ) (L.roughBound x 1)
    (L.smoothDivBound x 1)
  have hLambda : Continuous Lambda := by
    unfold Lambda localizedAgmonUpper
    fun_prop
  have hLambdaPos (x : Vec d) : 0 < Lambda x :=
    localizedAgmonUpper_pos A.hnu (L.roughBound_nonneg x 1 zero_le_one)
      (L.smoothDivBound_nonneg x 1 zero_le_one)
  let s := Real.sqrt (mu : ℝ) * 1
  let s₀ := fun x => Real.sqrt (mu : ℝ) * L.clippedFreezingRadius x 1
  have hs₀ : Continuous s₀ := continuous_const.mul hc
  have hs₀pos (x : Vec d) : 0 < s₀ x :=
    mul_pos (Real.sqrt_pos.2 mu.property) (L.clippedFreezingRadius_pos x one_pos)
  have hratio : Continuous (fun x => |s| / (2 * |s₀ x|)) :=
    continuous_const.div (continuous_const.mul hs₀.abs) fun x =>
      mul_ne_zero (by norm_num) (abs_ne_zero.mpr (hs₀pos x).ne')
  have hratioNe (x : Vec d) : |s| / (2 * |s₀ x|) ≠ 0 := by
    have hs : 0 < s := mul_pos (Real.sqrt_pos.2 mu.property) one_pos
    exact div_ne_zero (abs_ne_zero.mpr hs.ne')
      (mul_ne_zero (by norm_num) (abs_ne_zero.mpr (hs₀pos x).ne'))
  have hpow := hratio.rpow_const (p := (d : ℝ) / 2) fun x => Or.inl (hratioNe x)
  have hpow' := hratio.rpow_const (p := (d : ℝ) / 2 - 1) fun x => Or.inl (hratioNe x)
  change Continuous (fun x =>
    agmonTailFunctionFrozen d A.nu (Lambda x) A.nu L.holderExponent s (s₀ x))
  have hL2 : Continuous (fun x => agmonTailL2Coefficient d A.nu (Lambda x) / |s|) := by
    unfold agmonTailL2Coefficient
    exact continuous_const.mul hLambda |>.mul continuous_const |>.mul continuous_const
      |>.div_const _ |>.div_const _
  have hgrad : Continuous (fun x =>
      agmonTailGradientCoefficient d A.nu (Lambda x) L.holderExponent) := by
    unfold agmonTailGradientCoefficient
    exact continuous_const.mul hLambda |>.mul continuous_const |>.mul continuous_const
      |>.mul continuous_const |>.div_const _
  have hrate : Continuous (fun x => agmonTailRate d A.nu (Lambda x) L.holderExponent) := by
    unfold agmonTailRate
    refine (continuous_const.div (continuous_const.mul hLambda) fun x => ?_).mul_const _
    exact mul_ne_zero (by positivity) (hLambdaPos x).ne'
  have hforcing : Continuous (fun x =>
      4 * agmonTailForcingCoefficient d L.holderExponent * s₀ x ^ 2 / A.nu) :=
    (continuous_const.mul (hs₀.pow 2)).div_const _
  unfold agmonTailFunctionFrozen
  exact ((hL2.mul hpow).add (hgrad.mul hpow') |>.add hforcing).mul
    (Real.continuous_exp.comp (hrate.mul_const s).neg)

private theorem exists_viscous_unit_tail_bound (v : ℕ) (mu : PositiveShift) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
      (∀ n, 0 ≤ e n) ∧ ∀ (n : ℕ) y, y ∈ wholeSpaceCube d (v + 1) →
        (viscousLocalizedSplit hgamma j nu hd).tail
          ⟨(mu : ℝ) + n, add_pos_of_pos_of_nonneg mu.property (Nat.cast_nonneg n)⟩ y 1 ≤ e n := by
  have hcompact : IsCompact (closure (wholeSpaceCube d (v + 1))) :=
    (isOpenBoundedConvexDomain_wholeSpaceCube d (v + 1)).isBoundedDomain.isBounded.isCompact_closure
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
    continuous_collar_euclideanNorm.continuousOn
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (continuous_viscous_unit_tail hgamma j nu hd mu).continuousOn
  let K := 1 + max M 0
  have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  obtain ⟨b, hb, hmajor⟩ := exists_viscous_tail_majorant hgamma j nu hd mu.property hK
  let e : ℕ → ℝ := fun n =>
    if n = 0 then max C 0 else max (b (Real.sqrt ((mu : ℝ) + n))) 0
  have hmass : Tendsto (fun n : ℕ => (mu : ℝ) + n) atTop atTop := by
    simpa only [add_comm (mu : ℝ)] using
      (tendsto_atTop_add_const_right atTop (mu : ℝ) tendsto_natCast_atTop_atTop)
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((mu : ℝ) + n)) atTop atTop := by
    simpa only [← Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hmass
  have he : Tendsto e atTop (nhds 0) := by
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
    have h := (hb.comp hsqrt).max hzero
    rw [max_self] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [e, hn.ne', ite_false, Function.comp_apply]
  refine ⟨e, he, fun n => ?_, fun n y hy => ?_⟩
  · by_cases hn : n = 0 <;> simp only [e, hn, ite_true, ite_false] <;> exact le_max_right _ _
  · by_cases hn : n = 0
    · subst n
      simpa only [e, Nat.cast_zero, add_zero, ite_true] using
        (le_abs_self _).trans ((hC y (subset_closure hy)).trans (le_max_left C 0))
    · have hmu : (mu : ℝ) ≤ (mu : ℝ) + n :=
        le_add_of_nonneg_right (Nat.cast_nonneg n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hs : 1 ≤ Real.sqrt ((mu : ℝ) + n) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (hn1.trans (le_add_of_nonneg_left mu.property.le))
      have hyK : 1 + euclideanNorm y ≤ K * 1 := by
        rw [mul_one]
        exact add_le_add_right
          ((le_abs_self _).trans ((hM y (subset_closure hy)).trans (le_max_left M 0))) 1
      have ht := hmajor
        ⟨(mu : ℝ) + n, add_pos_of_pos_of_nonneg mu.property (Nat.cast_nonneg n)⟩ y
        one_pos hmu hyK (by simpa only [mul_one] using hs)
      simpa only [e, hn, ite_false, mul_one] using ht.trans (le_max_left _ 0)

/-- For each centered cube and positive shift, the killed resolvent of the
deterministic viscous kernel is the continuous zero extension of the shifted
Dirichlet solution evaluated at the starting point. -/
theorem viscous_killedResolvent_eq_partResolvent_openCube
    (hreg : (viscousC0BarrierData hgamma j nu hd).resolvent.OnePointRegular)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : PositiveShift)
    {f : Vec d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    {D : ℝ} (hfD : ∀ y, |f y| ≤ D) (hfQ : f =ᵐ[volume] (openCube z r).indicator f)
    {x : Vec d} (hx : x ∈ openCube z r) :
    let R := (viscousC0BarrierData hgamma j nu hd).resolvent
    let P := axisCubeBarrierData (viscousAnalyticData hgamma j nu hd)
      (fun i => z i - r / 2) hr lam hf hf0 hfD
      (by simpa only [← FractionalNecas.necas_cube_eq_axisCube z r] using hfQ)
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    IsConservative.killedResolvent R.onePointKernelSemigroup
      R.isConservative_onePointKernelSemigroup
      (((↑) : Vec d → OnePoint (Vec d)) '' openCube z r)
      (OnePoint.isOpen_image_coe.mpr (by
        rw [FractionalNecas.necas_cube_eq_axisCube]
        exact isOpen_axisCube _ _)) (lam : ℝ)
      (PositiveC0ContractiveResolvent.onePointLiveExtension
        (fun y => ENNReal.ofReal (f y))) (x : OnePoint (Vec d)) = ENNReal.ofReal (P.utilde x) := by
  let A := viscousAnalyticData hgamma j nu hd
  let P := axisCubeBarrierData A (fun i => z i - r / 2) hr lam hf hf0 hfD
      (by simpa only [← FractionalNecas.necas_cube_eq_axisCube z r] using hfQ)
  have hxP : x ∈ P.V := by
    simpa only [P, axisCubeBarrierData_V, ← FractionalNecas.necas_cube_eq_axisCube z r]
      using hx
  obtain ⟨hcons, hid⟩ := viscous_kernel_identification hgamma j nu hd
  have h := killedResolvent_eq_partResolvent_of_localized A (viscousLocalizedSplit hgamma j nu hd)
    (viscousC0BarrierData hgamma j nu hd) hreg hcons hid P
    (exists_viscous_unit_tail_bound hgamma j nu hd) hxP
  dsimp only
  simpa only [P, axisCubeBarrierData_V, axisCubeBarrierData_lam, axisCubeBarrierData_f,
    ← FractionalNecas.necas_cube_eq_axisCube z r] using h

end SpontaneousStochasticity.Viscous
