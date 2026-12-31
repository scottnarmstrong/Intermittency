module

public import LagrangianIntermittency.Decay.Semigroup.Average
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Weighted.Defs.Window
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.Paths.Measurable.Kernel
import LagrangianIntermittency.Peclet.Upper.Cover
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-!
# The average over a short time (Proposition 4.8, Step 2)

`sections/12-decay.tex:28-33`, `e.decay.average`. Let `U = □_k`, let `g(ω, ·)` be bounded by `2` and
constant on the cells of side `3^n` of `U`, and let `g_ρ = ∫ ρ(r) P_r g dr` with `ρ` a probability
density supported in `(0, τ_{n−2ℓ})`. A point `x` with `x + □_{n−ℓ}` inside a cell satisfies
`|g_ρ(x) − g(x)| ≤ 4 P^x[T(x + □_{n−ℓ}) ≤ τ_{n−2ℓ}]`, the exit estimate (Proposition 4.5(b)) bounds
this probability off the event `{Ξ > 9^ℓ / C_ex}`, and the other points have relative volume at most
`d 3^{−ℓ}`. Here `ℓ = L/2` for the even integer `L` of the paper.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ}

/-- The event that the path leaves `x + □_l` before time `t` is closed in `(x, path)`. -/
private theorem lldec1a_isClosed_exit (l : ℤ) (t : ℝ≥0) :
    IsClosed {p : Vec d × ContinuousPath (Vec d) |
      ContinuousPath.exitTime (cube p.1 l) p.2 ≤ (t : ℝ≥0∞)} := by
  have : CompactSpace (Set.Iic t) := isCompact_iff_compactSpace.1
    (by rw [← Set.Icc_bot]; exact isCompact_Icc)
  have e : {p : Vec d × ContinuousPath (Vec d) |
      ContinuousPath.exitTime (cube p.1 l) p.2 ≤ (t : ℝ≥0∞)} =
      Prod.snd '' {q : Set.Iic t × (Vec d × ContinuousPath (Vec d)) |
        (3 : ℝ) ^ l / 2 ≤ ‖q.2.2 q.1.1 - q.2.1‖} := by
    ext p
    have hopen : IsOpen (cube p.1 l) := by
      rw [IntermittentField.Dimension.cube_eq_ball]
      exact Metric.isOpen_ball
    rw [Set.mem_ofPred_eq, ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ hopen]
    simp only [ContinuousPath.hitsSetBy, Set.mem_ofPred_eq, Set.mem_compl_iff,
      mem_cube_iff_norm_sub_lt, not_lt, Set.mem_image, Prod.exists, exists_eq_right]
  rw [e]
  refine isClosedMap_snd_of_compactSpace _ (isClosed_le continuous_const ?_)
  exact ((ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))).sub
    (continuous_fst.comp continuous_snd)).norm

/-- The deterministic step: if `x + □_l` lies in a set `V ⊆ U` on which `g` is constant, then
`|g_ρ(x) − g(x)| ≤ 4 P^x[T(x + □_l) ≤ τ]` for a probability density `ρ` supported in `(0, τ)`. -/
private theorem lldec1a_avg_sub_le (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U V : Set (Vec d)} (hU : IsOpen U)
    (hVU : V ⊆ U) {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∫ s, ρ s = 1)
    {τ : ℝ} (hρτ : tsupport ρ ⊆ Set.Ioo 0 τ) {g : Vec d → ℝ} (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ 2) {x : Vec d} {l : ℤ} (hW : cube x l ⊆ V)
    (hconst : ∀ y ∈ V, g y = g x) :
    ‖lldec1a_avg hd hγ ν m ω U ρ g 0 x - g x‖ ≤
      4 * (cutoffDiffusion hd hγ ν m ω x).toMeasure.real
        {w | ContinuousPath.exitTime (cube x l) w ≤ (τ.toNNReal : ℝ≥0∞)} := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  set S := {w : ContinuousPath (Vec d) |
    ContinuousPath.exitTime (cube x l) w ≤ (τ.toNNReal : ℝ≥0∞)}
  have hS : MeasurableSet S :=
    ((lldec1a_isClosed_exit l τ.toNNReal).preimage
      (continuous_const.prodMk continuous_id : Continuous fun w ↦ (x, w))).measurableSet
  have hxW : x ∈ cube x l := by
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  have hstep : ∀ r ∈ Set.Ioo 0 τ, ‖killedIntegral hd hγ ν m ω U r.toNNReal g x - g x‖ ≤
      4 * μ.real S := by
    intro r hr
    have hi : Integrable (fun w : ContinuousPath (Vec d) ↦ {w : ContinuousPath (Vec d) |
        (r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
          (fun w ↦ g (w r.toNNReal)) w) μ :=
      Integrable.of_bound (llmarkov_measurable_killedObs hU _ hg).aestronglyMeasurable 2
        (ae_of_all _ fun w ↦ (norm_indicator_le_norm_self _ _).trans (hC _))
    have e : killedIntegral hd hγ ν m ω U r.toNNReal g x - g x =
        ∫ w, ({w : ContinuousPath (Vec d) |
          (r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
            (fun w ↦ g (w r.toNNReal)) w - g x) ∂μ := by
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
      rfl
    rw [e, mul_comm, ← smul_eq_mul, ← integral_indicator_const (4 : ℝ) hS]
    refine norm_integral_le_of_norm_le ((integrable_const _).indicator hS)
      (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      refine (norm_sub_le _ _).trans ?_
      have h1 := (norm_indicator_le_norm_self (s := {w : ContinuousPath (Vec d) |
        (r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}) (fun w ↦ g (w r.toNNReal)) w).trans
        (hC _)
      linarith [hC x]
    · have hlt : (r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (cube x l) w :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hr.2.le)) (not_le.1 hw)
      have hmem := hW (ContinuousPath.mem_of_lt_exitTime _ w _ hlt)
      have hltU : (r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w :=
        hlt.trans_le (ContinuousPath.exitTime_mono (hW.trans hVU) w)
      rw [Set.indicator_of_notMem hw, Set.indicator_of_mem
        (show w ∈ {w : ContinuousPath (Vec d) |
          (r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w} from hltU), hconst _ hmem,
        sub_self, norm_zero]
  have hsupp : ∀ s ∉ Set.Ioi (0 : ℝ), ρ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hρτ h).1
  have hmass : ∫ s in Set.Ioi (0 : ℝ), ρ s = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, hρ1]
  have hum : Measurable fun s : ℝ ↦ killedIntegral hd hγ ν m ω U s.toNNReal g x := by
    have h := lldec1a_measurable_killed hd hγ ν m ω hU hg
    generalize killedIntegral hd hγ ν m ω U = K at h ⊢
    have h2 : Measurable fun s : ℝ ↦ (s, x) := measurable_prodMk_right
    exact Measurable.comp h h2
  have hi : IntegrableOn (fun s ↦ ρ s * killedIntegral hd hγ ν m ω U s.toNNReal g x)
      (Set.Ioi 0) :=
    hρ.restrict.mul_bdd hum.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ llmarkov_killedIntegral_norm_le hd hγ ν m ω hC _ _)
  have h1 : ∫ s in Set.Ioi (0 : ℝ), ρ s * (killedIntegral hd hγ ν m ω U s.toNNReal g x - g x) =
      (∫ s in Set.Ioi (0 : ℝ), ρ s * killedIntegral hd hγ ν m ω U s.toNNReal g x) - g x := by
    simp only [mul_sub]
    rw [integral_sub hi (hρ.restrict.mul_const _), integral_mul_const, hmass, one_mul]
  have e : lldec1a_avg hd hγ ν m ω U ρ g 0 x - g x =
      ∫ s in Set.Ioi (0 : ℝ), ρ s * (killedIntegral hd hγ ν m ω U s.toNNReal g x - g x) := by
    rw [h1]
    simp only [lldec1a_avg, sub_zero]
  rw [e]
  refine (norm_integral_le_of_norm_le (g := fun s ↦ ρ s * (4 * μ.real S))
    (hρ.restrict.mul_const _) (ae_of_all _ fun s ↦ ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (hρ0 s)]
    by_cases hs : ρ s = 0
    · rw [hs, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hstep s (hρτ (subset_tsupport ρ hs))) (hρ0 s)
  · rw [integral_mul_const, hmass, one_mul]

/-- The points of `□_k` which are not well inside a cell of side `3^n`, at the margin `3^{n−ℓ}`,
have relative volume at most `d 3^{−ℓ}`. -/
private theorem lldec1a_boundary_volume {n k : ℤ} (hnk : n ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫⁻ x in cube (0 : Vec d) k, (⋃ y ∈ cellIndex d n k,
        Metric.ball (latticePt n y) (((3 : ℝ) ^ n - (3 : ℝ) ^ (n - ℓ)) / 2))ᶜ.indicator 1 x ≤
      ENNReal.ofReal (d * (3 : ℝ) ^ (-(ℓ : ℤ))) * volume (cube (0 : Vec d) k) := by
  have : Fintype (cellIndex d n k) := (AnomalousScaling.Weighted.finite_cellIndex_window hnk).fintype
  set q : ℝ := (3 : ℝ) ^ (-(ℓ : ℤ)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have hsmall : (3 : ℝ) ^ (n - ℓ) = (3 : ℝ) ^ n * q := by
    rw [hq, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← sub_eq_add_neg]
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hrad : 0 < ((3 : ℝ) ^ n - (3 : ℝ) ^ (n - ℓ)) / 2 := by
    rw [hsmall]
    nlinarith
  have hcell (y : Fin d → ℤ) :
      (0 : Vec d) + (3 : ℝ) ^ n • (fun i ↦ (y i : ℝ)) = latticePt n y := by
    rw [zero_add, latticePt]
  have hvol (c : Vec d) : volume (cube c n) = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) := by
    rw [IntermittentField.Dimension.cube_eq_ball, Real.volume_pi_ball _ (by positivity),
      Fintype.card_fin, mul_div_cancel₀ _ two_ne_zero]
  have hone (y : cellIndex d n k) :
      ∫⁻ x in cube ((0 : Vec d) + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n,
          (⋃ y ∈ cellIndex d n k,
            Metric.ball (latticePt n y) (((3 : ℝ) ^ n - (3 : ℝ) ^ (n - ℓ)) / 2))ᶜ.indicator 1 x ≤
        ENNReal.ofReal (d * q) * volume (cube ((0 : Vec d) + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n) := by
    rw [hcell]
    set B := Metric.ball (latticePt n y.1) (((3 : ℝ) ^ n - (3 : ℝ) ^ (n - ℓ)) / 2) with hB
    have hBsub : B ⊆ cube (latticePt n y.1) n := by
      rw [IntermittentField.Dimension.cube_eq_ball]
      exact Metric.ball_subset_ball (by
        have : (0 : ℝ) < (3 : ℝ) ^ (n - ℓ) := by positivity
        linarith)
    have hBvol : volume B = ENNReal.ofReal (((3 : ℝ) ^ n * (1 - q)) ^ d) := by
      rw [hB, Real.volume_pi_ball _ hrad, Fintype.card_fin, mul_div_cancel₀ _ two_ne_zero, hsmall,
        mul_one_sub]
    refine (lintegral_mono (g := Bᶜ.indicator 1) fun x ↦ ?_).trans ?_
    · refine Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.2 ?_)
        (fun _ ↦ zero_le) x
      exact Set.subset_biUnion_of_mem (u := fun y ↦ Metric.ball (latticePt n y)
        (((3 : ℝ) ^ n - (3 : ℝ) ^ (n - ℓ)) / 2)) y.2
    rw [lintegral_indicator_one (measurableSet_ball.compl), Measure.restrict_apply
      measurableSet_ball.compl, Set.inter_comm, ← Set.sdiff_eq,
      measure_sdiff hBsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, hvol, hBvol,
      ← ENNReal.ofReal_sub _ (by have := sub_pos.2 hq1; positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbern := one_add_mul_le_pow (a := -q) (by linarith) d
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hbern
    rw [mul_pow]
    nlinarith [pow_pos h3 d]
  rw [lipeu_lintegral_cube_eq_sum hnk, lipeu_volume_cube_eq hnk]
  refine (Finset.sum_le_sum fun y _ ↦ hone y).trans_eq ?_
  simp only [lipeu_volume_cube _ (0 : Vec d), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The probability of leaving `x + □_l` before time `t` is measurable in `(ω, x)`. -/
private theorem lldec1a_measurable_exitProb (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    (ν : {v : ℝ // 0 < v}) (m l : ℤ) (t : ℝ≥0) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      (cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure
        {w | ContinuousPath.exitTime (cube p.2 l) w ≤ (t : ℝ≥0∞)} := by
  have hS := (lldec1a_isClosed_exit (d := d) l t).measurableSet
  have h := Paths.measurable_lintegral_cutoffDiffusion M hM hc hd hγ ν m
    (f := fun p : (ℤ → ShellField d) × Vec d ↦ p) measurable_id
    (Φ := fun q ↦ {p : Vec d × ContinuousPath (Vec d) |
      ContinuousPath.exitTime (cube p.1 l) p.2 ≤ (t : ℝ≥0∞)}.indicator 1 (q.1.2, q.2))
    ((measurable_one.indicator hS).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have e (p : (ℤ → ShellField d) × Vec d) :
      ∫⁻ w, {q : Vec d × ContinuousPath (Vec d) |
          ContinuousPath.exitTime (cube q.1 l) q.2 ≤ (t : ℝ≥0∞)}.indicator 1 (p.2, w)
          ∂(cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure =
        (cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure
          {w | ContinuousPath.exitTime (cube p.2 l) w ≤ (t : ℝ≥0∞)} :=
    lintegral_indicator_one (hS.preimage (measurable_prodMk_left (x := p.2)))
  exact (congrArg Measurable (funext e)).mp h

/-- The pointwise bound `|g_ρ − g|² ≤ 16 P^x[T(x + □_{n−ℓ}) ≤ τ] + 16 1_{bad}` on `□_k`. -/
private theorem lldec1a_sq_avg_sub_le (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {n k : ℤ} (hnk : n ≤ k) (ℓ : ℕ)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∫ s, ρ s = 1)
    {τ : ℝ} (hρτ : tsupport ρ ⊆ Set.Ioo 0 τ) {g : Vec d → ℝ} (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ 2)
    (hconst : ∀ y ∈ cellIndex d n k, ∀ x ∈ cube (latticePt n y) n,
      ∀ x' ∈ cube (latticePt n y) n, g x = g x') (x : Vec d) :
    ENNReal.ofReal ((lldec1a_avg hd hγ ν m ω (cube 0 k) ρ g 0 x - g x) ^ 2) ≤
      16 * (cutoffDiffusion hd hγ ν m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube x (n - ℓ)) w ≤ (τ.toNNReal : ℝ≥0∞)} +
        16 * (⋃ y ∈ cellIndex d n k,
          Metric.ball (latticePt n y) (((3 : ℝ) ^ n - (3 : ℝ) ^ (n - ℓ)) / 2))ᶜ.indicator 1 x := by
  have hU : IsOpen (cube (0 : Vec d) k) := by
    rw [IntermittentField.Dimension.cube_eq_ball]
    exact Metric.isOpen_ball
  by_cases hx : x ∈ ⋃ y ∈ cellIndex d n k,
      Metric.ball (latticePt n y) (((3 : ℝ) ^ n - (3 : ℝ) ^ (n - ℓ)) / 2)
  · refine le_add_right ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
    rw [Metric.mem_ball] at hxy
    have hsmall : (0 : ℝ) < (3 : ℝ) ^ (n - ℓ) := by positivity
    have hxV : x ∈ cube (latticePt n y) n := by
      rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball]
      linarith
    have hW : cube x (n - ℓ) ⊆ cube (latticePt n y) n := by
      rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
      exact Metric.ball_subset_ball' (by linarith)
    have hVU : cube (latticePt n y) n ⊆ cube (0 : Vec d) k := by
      have h := (cube_cellPartition hnk (0 : Vec d)).2.1 y hy
      rwa [zero_add] at h
    have h := lldec1a_avg_sub_le hd hγ ν m ω hU hVU hρ hρ0 hρ1 hρτ hg hC hW
      fun y' hy' ↦ hconst y hy y' hy' x hxV
    have := (cutoffDiffusion hd hγ ν m ω x).2
    rw [← ofReal_measureReal, ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    set p := (cutoffDiffusion hd hγ ν m ω x).toMeasure.real
      {w | ContinuousPath.exitTime (cube x (n - ℓ)) w ≤ (τ.toNNReal : ℝ≥0∞)}
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hp1 : p ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs] at h
    rw [← sq_abs]
    nlinarith [abs_nonneg (lldec1a_avg hd hγ ν m ω (cube 0 k) ρ g 0 x - g x)]
  · refine le_add_left ?_
    rw [Set.indicator_of_mem (Set.mem_compl hx), Pi.one_apply, mul_one,
      ← ENNReal.ofReal_ofNat 16]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := lldec1a_norm_avg_le hd hγ ν m ω (U := cube 0 k) hρ hC 0 x
    have h2 : ∫ s, ‖ρ s‖ = 1 := by
      rw [← hρ1]
      exact integral_congr_ae (ae_of_all _ fun s ↦ Real.norm_of_nonneg (hρ0 s))
    rw [h2, mul_one] at h1
    have h3 := (norm_sub_le _ _).trans (add_le_add h1 (hC x))
    rw [Real.norm_eq_abs] at h3
    rw [← sq_abs]
    nlinarith [abs_nonneg (lldec1a_avg hd hγ ν m ω (cube 0 k) ρ g 0 x - g x)]

/-- The averaged exit probability, from the exit estimate (Proposition 4.5(a),(b)). -/
private theorem lldec1a_exitProb_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ Ccell cex : ℝ, 3 ≤ Ccell ∧ 0 < cex ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ Ce γ₁ : ℝ, 1 ≤ Ce ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m n : ℤ) (ℓ : ℕ), n - 2 * (ℓ : ℤ) + 2 ≤ m → Ccell ≤ (9 : ℝ) ^ ℓ →
    0 < diffusiveTime M (n - 2 * (ℓ : ℤ)) → ∀ x : Vec d,
      ∫⁻ ω, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube x (n - ℓ)) w ≤
            ((diffusiveTime M (n - 2 * (ℓ : ℤ))).toNNReal : ℝ≥0∞)} ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (-(cex * (9 : ℝ) ^ ℓ)) +
          2 * Real.exp (-(Ce * γ * |Real.log γ| ^ 6)⁻¹)) := by
  obtain ⟨Cex, cex, hCex, hcex, -, hexit⟩ := exit_estimate d hd
  refine ⟨3 * Cex, cex, by linarith, hcex, fun cstar hc ↦ ?_⟩
  obtain ⟨Ce, ε₀, γ₁, Creg, CA, hCe, -, -, hγ₁, hγ₁', h⟩ := hexit cstar hc
  refine ⟨Ce, γ₁, hCe, hγ₁, hγ₁', ?_⟩
  intro γ hγ hle M hM hR m n ℓ hnm hℓ hτ x
  obtain ⟨htail, hdet⟩ := h γ hγ hle M hM hR
  have h9 : (3 : ℝ) ^ (2 * (n - ℓ - (n - 2 * (ℓ : ℤ)))) = (9 : ℝ) ^ ℓ := by
    rw [show 2 * (n - ℓ - (n - 2 * (ℓ : ℤ))) = 2 * (ℓ : ℤ) by ring, zpow_mul, zpow_natCast]
    norm_num
  set s : ℝ := (9 : ℝ) ^ ℓ / Cex with hs
  have hCex0 : 0 < Cex := one_pos.trans_le hCex
  have hs3 : 3 ≤ s := (le_div_iff₀ hCex0).2 hℓ
  set T : Set (ℤ → ShellField d) := {ω | s < exitThreshold M Creg CA ε₀ (n - ℓ) x ω} with hTdef
  have hae : ∀ᵐ ω ∂M.P.toMeasure,
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube x (n - ℓ)) w ≤
            ((diffusiveTime M (n - 2 * (ℓ : ℤ))).toNNReal : ℝ≥0∞)} ≤
        ENNReal.ofReal (Real.exp (-(cex * (9 : ℝ) ^ ℓ))) + T.indicator 1 ω := by
    filter_upwards [hdet m (n - 2 * (ℓ : ℤ)) hnm (n - ℓ) (by omega) x] with ω hω
    by_cases hT : ω ∈ T
    · have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
      rw [Set.indicator_of_mem hT]
      exact le_add_left prob_le_one
    refine le_add_right ?_
    have hΞ : Cex * exitThreshold M Creg CA ε₀ (n - ℓ) x ω ≤ (9 : ℝ) ^ ℓ := by
      have h := mul_le_mul_of_nonneg_left (not_lt.1 hT : _ ≤ s) hCex0.le
      rwa [hs, mul_div_cancel₀ _ hCex0.ne'] at h
    have hxcl : x ∈ closure (cube x (n - ℓ - 1)) := by
      refine subset_closure ?_
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
      positivity
    have h := hω ω (Set.mem_insert _ _) (diffusiveTime M (n - 2 * (ℓ : ℤ))) hτ le_rfl (by
      rw [h9]
      exact mul_le_mul_of_nonneg_right hΞ hτ.le) x hxcl
    rw [h9, mul_div_assoc, div_self hτ.ne', mul_one] at h
    exact h
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine add_le_add le_rfl ((lintegral_indicator_one_le T).trans
    (((htail (n - ℓ) x).2.2.2.1 s hs3).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))))
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have hlog : 0 < |Real.log γ| :=
    abs_pos.2 (Real.log_neg hγ.1 (hγ.2.trans_lt (by norm_num))).ne
  have hCe0 : 0 < Ce := one_pos.trans_le hCe
  have hden : 0 < Ce * γ * |Real.log γ| ^ 6 := mul_pos (mul_pos hCe0 hγ.1) (pow_pos hlog 6)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (le_trans (by norm_num) hs3) hden.le

/-- Averaging a bound `F ≤ 16 E + 16 1_B` over a set of positive finite volume and over `μ`. -/
private theorem lldec1a_lintegral_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U B : Set (Vec d)} (hV0 : volume U ≠ 0) (hV1 : volume U ≠ ⊤)
    {F E : Ω → Vec d → ℝ≥0∞} (hE : Measurable fun p : Ω × Vec d ↦ E p.1 p.2) {e q : ℝ≥0∞}
    (hEe : ∀ x, ∫⁻ ω, E ω x ∂μ ≤ e) (hBq : ∫⁻ x in U, B.indicator 1 x ≤ q * volume U)
    (hB : MeasurableSet B) (hF : ∀ᵐ ω ∂μ, ∀ x, F ω x ≤ 16 * E ω x + 16 * B.indicator 1 x) :
    ∫⁻ ω, ((volume U)⁻¹ * ∫⁻ x in U, F ω x) ∂μ ≤ 16 * e + 16 * q := by
  have hEU : Measurable fun ω ↦ ∫⁻ x in U, E ω x := hE.lintegral_prod_right'
  have hswap : ∫⁻ ω, (∫⁻ x in U, E ω x) ∂μ ≤ e * volume U := by
    rw [lintegral_lintegral_swap (f := E) hE.aemeasurable]
    exact (lintegral_mono fun x ↦ hEe x).trans_eq (setLIntegral_const _ _)
  have h1 : ∀ᵐ ω ∂μ, (volume U)⁻¹ * ∫⁻ x in U, F ω x ≤
      (volume U)⁻¹ * (16 * (∫⁻ x in U, E ω x) + 16 * ∫⁻ x in U, B.indicator 1 x) := by
    filter_upwards [hF] with ω hω
    have hEω : Measurable (E ω) := hE.comp measurable_prodMk_left
    refine mul_le_mul_right ((lintegral_mono hω).trans_eq ?_) _
    rw [lintegral_add_left (show Measurable fun x ↦ 16 * E ω x from hEω.const_mul 16),
      lintegral_const_mul 16 hEω, lintegral_const_mul 16 (measurable_one.indicator hB)]
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul _ ((hEU.const_mul 16).add_const _),
    lintegral_add_right _ measurable_const, lintegral_const_mul 16 hEU, lintegral_const,
    measure_univ, mul_one]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right hswap 16)
    (mul_le_mul_right hBq 16)) _).trans_eq ?_
  rw [← mul_assoc 16 e, ← mul_assoc 16 q, ← add_mul, mul_comm _ (volume U), ← mul_assoc,
    ENNReal.inv_mul_cancel hV0 hV1, one_mul]

/-- **The average over a short time** (`e.decay.average`, 12:29-33). `Ccell` (`= 3 C_ex`) depends
only on `d`; `C` and `γ₁` on `d` and `c*`. For `U = □_k`, cells of side `3^n`, the cutoff `m` and
every `ℓ` with `9^ℓ ≥ Ccell`: for every probability density `ρ` supported in `(0, τ_{n−2ℓ})` and
every `g` with `|g| ≤ 2` which is constant on the cells of `U` for `ω ∈ Ω_♮`,
`𝔼[⨍_U |g_ρ − g|²] ≤ C 3^{−ℓ} + 32 exp(−(C γ |log γ|^6)^{−1})`. -/
theorem lldec1a_average (d : ℕ) (hd : 2 ≤ d) :
    ∃ Ccell : ℝ, 1 ≤ Ccell ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C γ₁ : ℝ, 1 ≤ C ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m n k : ℤ) (ℓ : ℕ), n ≤ k → n - 2 * (ℓ : ℤ) + 2 ≤ m → Ccell ≤ (9 : ℝ) ^ ℓ →
    ∀ ρ : ℝ → ℝ, (∀ s, 0 ≤ ρ s) → ∫ s, ρ s = 1 →
      tsupport ρ ⊆ Set.Ioo 0 (diffusiveTime M (n - 2 * (ℓ : ℤ))) →
    ∀ g : (ℤ → ShellField d) → Vec d → ℝ, (∀ ω, Measurable (g ω)) → (∀ ω x, ‖g ω x‖ ≤ 2) →
      (∀ ω ∈ OmegaReg d γ, ∀ y ∈ cellIndex d n k, ∀ x ∈ cube (latticePt n y) n,
        ∀ x' ∈ cube (latticePt n y) n, g ω x = g ω x') →
      ∫⁻ ω, ((volume (cube (0 : Vec d) k))⁻¹ * ∫⁻ x in cube (0 : Vec d) k,
          ENNReal.ofReal ((lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 k) ρ (g ω) 0 x -
            g ω x) ^ 2)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-(ℓ : ℤ)) +
          32 * Real.exp (-(C * γ * |Real.log γ| ^ 6)⁻¹)) := by
  obtain ⟨Ccell, cex, hCcell, hcex, hexit⟩ := lldec1a_exitProb_le d hd
  refine ⟨Ccell, le_trans (by norm_num) hCcell, fun cstar hc ↦ ?_⟩
  obtain ⟨Ce, γ₁, hCe, hγ₁, hγ₁', h⟩ := hexit cstar hc
  refine ⟨max (16 / cex + 16 * d) Ce, γ₁, hCe.trans (le_max_right _ _), hγ₁, hγ₁', ?_⟩
  intro γ hγ hle M hM hR m n k ℓ hnk hnm hℓ ρ hρ0 hρ1 hρτ g hg hg2 hconst
  have hℓ1 : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · rw [h0, pow_zero] at hℓ
      linarith
    · exact h0
  have hρi : Integrable ρ := by
    by_contra hn
    rw [integral_undef hn] at hρ1
    exact zero_ne_one hρ1
  have hτ : 0 < diffusiveTime M (n - 2 * (ℓ : ℤ)) := by
    obtain ⟨s, hs⟩ : ∃ s, ρ s ≠ 0 := by
      by_contra hn
      push Not at hn
      simp [hn] at hρ1
    have h := hρτ (subset_tsupport ρ hs)
    exact h.1.trans h.2
  set a : ℝ := Real.exp (-(cex * (9 : ℝ) ^ ℓ)) with ha
  set C : ℝ := max (16 / cex + 16 * d) Ce with hCdef
  set b : ℝ := Real.exp (-(C * γ * |Real.log γ| ^ 6)⁻¹) with hb
  have hU : IsOpen (cube (0 : Vec d) k) := by
    rw [IntermittentField.Dimension.cube_eq_ball]
    exact Metric.isOpen_ball
  have hV0 : volume (cube (0 : Vec d) k) ≠ 0 := by
    rw [IntermittentField.Dimension.cube_eq_ball]
    exact (Metric.measure_ball_pos volume _ (by positivity)).ne'
  have hV1 : volume (cube (0 : Vec d) k) ≠ ⊤ := by
    rw [IntermittentField.Dimension.cube_eq_ball]
    exact measure_ball_lt_top.ne
  have hE := lldec1a_measurable_exitProb hd hγ M hM hc.1 ⟨M.nu, M.nu_pos⟩ m (n - ℓ)
    (diffusiveTime M (n - 2 * (ℓ : ℤ))).toNNReal
  -- the expectation of the exit probability, with the final constant
  have hEx (x : Vec d) : ∫⁻ ω, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        {w | ContinuousPath.exitTime (cube x (n - ℓ)) w ≤
          ((diffusiveTime M (n - 2 * (ℓ : ℤ))).toNNReal : ℝ≥0∞)} ∂M.P.toMeasure ≤
      ENNReal.ofReal (a + 2 * b) := by
    refine (h γ hγ hle M hM hR m n ℓ hnm hℓ hτ x).trans
      (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)))
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hlog : 0 < |Real.log γ| :=
      abs_pos.2 (Real.log_neg hγ.1 (hγ.2.trans_lt (by norm_num))).ne
    have hCe0 : 0 < Ce := one_pos.trans_le hCe
    exact inv_anti₀ (mul_pos (mul_pos hCe0 hγ.1) (pow_pos hlog 6))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.1.le)
        (pow_nonneg (abs_nonneg _) 6))
  have hΩ : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    have h := IntermittentField.ivbridge_regEvent_properties M hM hc.1
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  have hmain := lldec1a_lintegral_mean_le (μ := M.P.toMeasure) hV0 hV1
    (F := fun ω x ↦ ENNReal.ofReal ((lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 k) ρ
      (g ω) 0 x - g ω x) ^ 2)) hE hEx
    (lldec1a_boundary_volume (d := d) hnk hℓ1)
    ((isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet.compl)
    (hΩ.mono fun ω hω x ↦ lldec1a_sq_avg_sub_le hd hγ ⟨M.nu, M.nu_pos⟩ m ω hnk ℓ hρi hρ0 hρ1
      hρτ (hg ω) (hg2 ω) (hconst ω hω) x)
  refine hmain.trans ?_
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
  have hale : a ≤ (3 : ℝ) ^ (-(ℓ : ℤ)) / cex := by
    have hpos : 0 < cex * (9 : ℝ) ^ ℓ := by positivity
    have h1 : a ≤ (cex * (9 : ℝ) ^ ℓ)⁻¹ := by
      rw [ha, Real.exp_neg]
      exact inv_anti₀ hpos ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    refine h1.trans ?_
    rw [mul_inv, div_eq_inv_mul, zpow_neg, zpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ))
      (inv_nonneg.2 hcex.le)
  have hC1 : (16 / cex + 16 * d) * (3 : ℝ) ^ (-(ℓ : ℤ)) ≤ C * (3 : ℝ) ^ (-(ℓ : ℤ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) h3.le
  have e : (16 / cex + 16 * d) * (3 : ℝ) ^ (-(ℓ : ℤ)) =
      16 * ((3 : ℝ) ^ (-(ℓ : ℤ)) / cex) + 16 * (d * (3 : ℝ) ^ (-(ℓ : ℤ))) := by ring
  linarith

end LagrangianIntermittency.Decay
