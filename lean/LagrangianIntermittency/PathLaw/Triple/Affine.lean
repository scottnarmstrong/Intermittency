module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Laws.Joint.Law
public import SpontaneousStochasticity.Brown.Path
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Genealogy.Descent.Point
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Frozen.affine_approximation_cell
import LagrangianIntermittency.PathLaw.Triple.Exit
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.Similarity.Share.Cells
import SpontaneousStochasticity.Brown.Clock
import SpontaneousStochasticity.Tight.DiscountedExit

/-!
# The first affine limit (Theorem 3.18, Step 2, 11:67)

On `{T(V_Q) > t₀τ_n}`, where `V_Q = y_Q + □_{n+K}`, the increment differs from its affine
approximation `𝔹_Qξ · X̃` by at most the remainder of Proposition 4.7; the complementary event
has small probability (`llpath1_tendsto_exit`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix.Norms.Elementwise

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- The event `{T(V_Q) ≤ c}` is measurable. -/
private theorem llpath1_measurableSet_exit_cell (n l : ℤ) (c : ℝ≥0∞) :
    MeasurableSet {w : ContinuousPath (Vec d) |
      ContinuousPath.exitTime (cube (latticePt n (cellOf n (w 0))) l) w ≤ c} := by
  have h : {w : ContinuousPath (Vec d) |
      ContinuousPath.exitTime (cube (latticePt n (cellOf n (w 0))) l) w ≤ c} =
      ⋃ y : Fin d → ℤ, {w | cellOf n (w 0) = y} ∩
        {w | ContinuousPath.exitTime (cube (latticePt n y) l) w ≤ c} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
  rw [h]
  refine MeasurableSet.iUnion fun y ↦ MeasurableSet.inter ?_ ?_
  · exact ((gndesc_measurable_cellOf n).comp (ContinuousMap.measurable_eval 0))
      (measurableSet_singleton y)
  · exact measurableSet_le (ContinuousPath.measurable_exitTime _
      (cube_isDomain (latticePt n y) l).1) measurable_const

open scoped Classical in
/-- If, off the event `{T(V_Q) ≤ t₀τ_n}`, the nonnegative functional `F_N` is bounded by a function
`X_N` of the shells and of the cell whose cell averages have expectations tending to zero, then
`F_N → 0` in probability. -/
private theorem llpath1_tendsto_of_cell_bound (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar) {m n k : ℕ → ℤ} {t₀ : ℝ}
    (hnm : ∀ᶠ N in atTop, n N ≤ m N - 2)
    (hexit : Tendsto (fun N ↦ lagExpect (M N) hd (hγ N) (m N) fun _ w ↦
      if ContinuousPath.exitTime (cube (latticePt (n N) (cellOf (n N) (w 0))) (n N + k N)) w ≤
        ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N)) then 1 else 0) atTop (𝓝 0))
    (F : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) {bd : ℕ → ℝ≥0∞}
    (hbd : Tendsto bd atTop (𝓝 0))
    (hF : ∀ᶠ N in atTop, ∃ X : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ,
      (∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (X y) (M N).P.toMeasure) ∧
      (∀ y ω, 0 ≤ X y ω) ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ X y ω)
        ∂(M N).P.toMeasure ≤ bd N ∧
      ∀ ω (w : ContinuousPath (Vec d)), cellOf (n N) (w 0) ∈ cellIndex d (n N) (m N - 2) →
        ¬ ContinuousPath.exitTime (cube (latticePt (n N) (cellOf (n N) (w 0))) (n N + k N)) w ≤
          ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N)) →
        F N ω w ≤ ENNReal.ofReal (X (cellOf (n N) (w 0)) ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ lagExpect (M N) hd (hγ N) (m N) fun ω w ↦
      if ENNReal.ofReal ε < F N ω w then 1 else 0) atTop (𝓝 0) := by
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hsum := hexit.add (ENNReal.Tendsto.div_const hbd (Or.inr hε'))
  rw [ENNReal.zero_div, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hF, hnm] with N hN hNnm
  obtain ⟨X, hXm, hX0, hbound, hpt⟩ := hN
  set μ := Laws.lljoint_law (M N) hd (hγ N) (m N) with hμ
  set G1 : ContinuousPath (Vec d) → ℝ≥0∞ := fun w ↦
    if ContinuousPath.exitTime (cube (latticePt (n N) (cellOf (n N) (w 0))) (n N + k N)) w ≤
      ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N)) then 1 else 0 with hG1
  have hG1m : Measurable G1 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact llpath1_measurableSet_exit_cell (n N) (n N + k N) _
  set Z : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (X (cellOf (n N) (p.2 0)) p.1) with hZ
  have hZm : AEMeasurable Z μ :=
    (llpath1_aemeasurable_cells (M N) (hM N) hcstar.1 hd (hγ N) hNnm hXm).ennreal_ofReal
  have hZint : ∫⁻ p, Z p ∂μ ≤ bd N :=
    (llpath1_lintegral_cells (M N) (hM N) hcstar.1 hd (hγ N) hNnm hXm hX0).trans_le hbound
  set G2 : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞ := fun p ↦
    (Set.Ici (ENNReal.ofReal ε)).indicator 1 (Z p) with hG2
  have hG2m : AEMeasurable G2 μ :=
    (measurable_one.indicator measurableSet_Ici).comp_aemeasurable hZm
  have hG2int : ∫⁻ p, G2 p ∂μ ≤ bd N / ENNReal.ofReal ε := by
    have h1 : ∫⁻ p, G2 p ∂μ ≤ μ {p | ENNReal.ofReal ε ≤ Z p} :=
      lintegral_indicator_one_le {p | ENNReal.ofReal ε ≤ Z p}
    exact (h1.trans (meas_ge_le_lintegral_div hZm hε' ENNReal.ofReal_ne_top)).trans
      (ENNReal.div_le_div_right hZint _)
  have hsumm : AEMeasurable (fun p ↦ G1 p.2 + G2 p) μ :=
    (hG1m.comp measurable_snd).aemeasurable.add hG2m
  refine le_trans (Laws.lljoint_lagExpect_le_of_ae (M N) (hM N) hcstar.1 hd (hγ N) (m N)
    (H := fun ω w ↦ G1 w + G2 (ω, w))
    ((llpath1_ae_start_mem (M N) (hM N) hcstar.1 hd (hγ N) (m N)).mono fun p hp ↦ ?_)) ?_
  · split_ifs with hbig
    swap
    · exact zero_le
    by_cases hex : ContinuousPath.exitTime
        (cube (latticePt (n N) (cellOf (n N) (p.2 0))) (n N + k N)) p.2 ≤
        ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N))
    · refine le_add_right (le_of_eq ?_)
      rw [hG1]
      dsimp only
      rw [ite_eq_left hex]
    refine le_add_left ?_
    have hmem : Z (p.1, p.2) ∈ Set.Ici (ENNReal.ofReal ε) :=
      (hbig.trans_le (hpt p.1 p.2 (gndesc_cellOf_mem hNnm hp) hex)).le
    change 1 ≤ (Set.Ici (ENNReal.ofReal ε)).indicator 1 (Z (p.1, p.2))
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
  · rw [llpath1_lagExpect_eq (M N) (hM N) hcstar.1 hd (hγ N) (m N)
      (G := fun ω w ↦ G1 w + G2 (ω, w)) hsumm,
      lintegral_add_left (f := fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ G1 p.2)
        (hG1m.comp measurable_snd)]
    refine add_le_add (le_of_eq ?_) hG2int
    exact (Laws.lljoint_lagExpect_eq (M N) (hM N) hcstar.1 hd (hγ N) (m N)
      (G := fun _ w ↦ G1 w) (hG1m.comp measurable_snd)).symm

/-- Off the exit event, the path stays in `V` up to the time `t₀τ`, so that the difference of the
increment and of the affine function with the gradient `Aξ` is bounded by their oscillation on
`V`. -/
private theorem llpath1_iSup_le {u : Vec d → ℝ} (a : Vec d) {w : ContinuousPath (Vec d)}
    {U V : Set (Vec d)} (hVU : V ⊆ U) {t₀ τ c : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c)
    (hex : ¬ ContinuousPath.exitTime V w ≤ ENNReal.ofReal (t₀ * τ)) (hw0 : w 0 ∈ V) {S : ℝ≥0∞}
    (hS : ∀ x ∈ V, ∀ x' ∈ V, ENNReal.ofReal |u x - u x' - vecDot a (x - x')| ≤ S) (hSt : S ≠ ⊤) :
    (⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
        |c * pathIncrement U u (s * τ).toNNReal w -
          vecDot a (c • (w (stoppedTime U (s * τ).toNNReal w) - w 0))|) ≤
      ENNReal.ofReal (c * S.toReal) := by
  refine iSup₂_le fun s hs ↦ ?_
  set t := (s * τ).toNNReal with ht
  have htV : (t : ℝ≥0∞) < ContinuousPath.exitTime V w :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs.2 hτ.le)).trans_lt (not_le.1 hex)
  have htU : (t : ℝ≥0∞) < ContinuousPath.exitTime U w :=
    htV.trans_le (ContinuousPath.exitTime_mono hVU w)
  have hwt : w t ∈ V := ContinuousPath.mem_of_lt_exitTime V w t htV
  have hdot : ∀ v : Vec d, vecDot a (c • v) = c * vecDot a v := fun v ↦ by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [pathIncrement, llpath1_stoppedTime_of_lt htU, hdot, ← mul_sub, abs_mul,
    abs_of_nonneg hc, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hSt]
  exact mul_le_mul_right (hS _ hwt _ hw0) _

open scoped Classical in
/-- **The first limit of `e.L.affine`** (`01-statements.tex:376–378`), the third conjunct of
`tendsto_law_path`: `sup_{s ≤ t₀} |𝖬̃_s − 𝔹_Qξ · X̃_s| → 0` in probability. -/
theorem llpath1_tendsto_affine (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let Q : ℕ → ContinuousPath (Vec d) → Set (Vec d) := fun N w ↦
      cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
    let B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      cubeMatrix (M N).nu_pos (m N) 0 (Q N w) ω
    ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
        if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
            |(3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (s * τ N).toNNReal w -
              vecDot (matVecMul (B N ω w) ξ) ((3 : ℝ) ^ (-n N) •
                (w (stoppedTime (U N) (s * τ N).toNNReal w) - w 0))|
        then 1 else 0) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  intro E τ U u Q B ε hε
  obtain ⟨γ₃, C, hγ₃, H⟩ := affine_approximation_cell d hd cstar hcstar 1 le_rfl
  set k : ℕ → ℤ := fun N ↦ min ⌊|Real.logb 3 (γ N)| / (16 * (d + 1))⌋
    (⌊((m N - n N : ℤ) : ℝ) / 4⌋ - 4) with hkd
  have hγw : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall fun N ↦ (hγ N).1⟩
  have hlog : Tendsto (fun N ↦ |Real.logb 3 (γ N)|) atTop atTop := by
    have h := tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hγw)
    refine (h.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 3))).congr fun N ↦ ?_
    rw [Real.logb, abs_div, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
    rfl
  have hk : Tendsto k atTop atTop := by
    have h1 : Tendsto (fun N ↦ ⌊|Real.logb 3 (γ N)| / (16 * (d + 1))⌋) atTop atTop :=
      tendsto_floor_atTop.comp (hlog.atTop_div_const (by positivity))
    have h2 : Tendsto (fun N ↦ ⌊((m N - n N : ℤ) : ℝ) / 4⌋ - 4) atTop atTop := by
      have h := tendsto_floor_atTop.comp
        ((tendsto_intCast_atTop_atTop.comp hmn).atTop_div_const (by norm_num : (0 : ℝ) < 4))
      exact tendsto_atTop_add_const_right _ (-4) h
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [h1.eventually_ge_atTop b, h2.eventually_ge_atTop b] with N a b'
    exact le_min a b'
  have hkm : ∀ᶠ N in atTop, n N + k N ≤ m N - 2 := by
    refine (hmn.eventually_ge_atTop 0).mono fun N hN ↦ ?_
    have h1 : k N ≤ ⌊((m N - n N : ℤ) : ℝ) / 4⌋ - 4 := min_le_right _ _
    have h2 : ⌊((m N - n N : ℤ) : ℝ) / 4⌋ ≤ m N - n N := by
      refine Int.floor_le_iff.2 ?_
      have : (0 : ℝ) ≤ ((m N - n N : ℤ) : ℝ) := by exact_mod_cast hN
      linarith
    omega
  set bd : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal
    (C (lam + 1) * (γ N ^ (1 / (4 * ((d : ℝ) + 1))) + (3 : ℝ) ^ (-k N))) with hbdd
  have hbd0 : Tendsto bd atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ γ N ^ (1 / (4 * ((d : ℝ) + 1)))) atTop (𝓝 0) := by
      have h := hγ0.rpow_const (p := 1 / (4 * ((d : ℝ) + 1))) (Or.inr (by positivity))
      rwa [Real.zero_rpow (by positivity)] at h
    have h2 : Tendsto (fun N ↦ (3 : ℝ) ^ (-k N)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_intCast_atTop_atTop (R := ℝ)).comp hk))
      refine h.congr fun N ↦ ?_
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← Int.cast_neg,
        Real.rpow_intCast]
    have h := ENNReal.tendsto_ofReal ((h1.add h2).const_mul (C (lam + 1)))
    rwa [add_zero, mul_zero, ENNReal.ofReal_zero] at h
  refine llpath1_tendsto_of_cell_bound hd hcstar hγ hM (k := k) (t₀ := t₀)
    ((hmn.eventually_ge_atTop 2).mono fun N hN ↦ by omega)
    (llpath1_tendsto_exit hd hcstar hγ hγ0 hM hRot hmn ht₀ hk hkm) _ hbd0 ?_ hε
  filter_upwards [hγw.eventually (Ioc_mem_nhdsGT (hγ₃ R)), hkm, hk.eventually_ge_atTop 1,
    hmn.eventually_ge_atTop 32,
    hlim.eventually_le_const (lt_add_one lam)] with N hNγ hNkm hNk hNmn hNh
  have hHN := H R (lam + 1) (γ N) (hγ N).1 hNγ.2 (M N) (hM N) (hRot N) ξ hξ (n N) (m N)
    (by omega) (hϱ N) hNh
  set S : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
    ⨆ x ∈ cube (latticePt (n N) y) (n N + k N), ⨆ x' ∈ cube (latticePt (n N) y) (n N + k N),
      ENNReal.ofReal |u N ω x - u N ω x' - vecDot (matVecMul
        (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) ξ) (x - x')| with hS
  set X : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦ (3 : ℝ) ^ (-n N) * (S y ω).toReal
    with hX
  obtain ⟨hSfin, hXm, hbound⟩ : (∀ y ∈ cellIndex d (n N) (m N - 2), ∀ ω, S y ω < ⊤) ∧
      (∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (X y) (M N).P.toMeasure) ∧
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ X y ω ^ (1 : ℝ))
          ∂(M N).P.toMeasure) ^ (1 / (1 : ℝ)) ≤ bd N := hHN
  simp only [Real.rpow_one, div_one, ENNReal.rpow_one] at hbound
  have h3 : (0 : ℝ) ≤ 3 ^ (-n N) := (zpow_pos (by norm_num) _).le
  refine ⟨X, hXm, fun y ω ↦ mul_nonneg h3 ENNReal.toReal_nonneg, hbound, fun ω w hz hex ↦ ?_⟩
  refine llpath1_iSup_le (u := u N ω) _
    (liosc_cube_subset hNkm hz) (div_pos (zpow_pos (by norm_num) _)
      (Share.sigmaBar_pos _ _)) h3 hex (llpath1_mem_cube_cell (by omega) (w 0))
    (fun x hx x' hx' ↦ ?_) (hSfin _ hz ω).ne
  exact le_trans (le_iSup₂ (f := fun x' _ ↦ ENNReal.ofReal
      |u N ω x - u N ω x' - vecDot (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)) ω) ξ) (x - x')|) x' hx')
    (le_iSup₂ (f := fun x _ ↦ ⨆ x' ∈ cube (latticePt (n N) (cellOf (n N) (w 0))) (n N + k N),
      ENNReal.ofReal |u N ω x - u N ω x' - vecDot (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)) ω) ξ) (x - x')|) x hx)

end LagrangianIntermittency.PathLaw
