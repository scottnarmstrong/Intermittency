module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.Topology.MetricSpace.HolderNorm
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Ext.Increments.Measurable
import IntermittentField.Frozen.isInviscidLimit_unique
import IntermittentField.Inviscid.Cell.Div
import IntermittentField.Inviscid.Limit.Holder
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Inviscid.PreB.Holder
import LagrangianIntermittency.Peclet.Holder.Tail
import ScalarMultifractal.Growth.Holder.Seminorm
import SpontaneousStochasticity.CutoffRegularity.DepthProperties

/-!
# Moments of the half-Hölder seminorm of the inviscid solution

Lemma 6.4(d): for every order `P1` there are a threshold for `γ` and a constant that bounds
`𝔼 [u_ξ]_{C^{0,1/2}(D)}^{P1}` for all laws and all unit slopes. At positive viscosity the seminorm
is at most `C 3^{X'/4}`, with `X'` the separation depth at exponent one half (*The intermittent
field*, Lemma 10.1(ii)), and the exponential tail of `X'` has a rate of order `1/γ`. The bound
passes to zero viscosity by the uniform convergence, lower semicontinuity of the seminorm and
Fatou's lemma.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal NNReal

namespace ScalarMultifractal.Growth.Holder

variable {d : ℕ}

/-- Half-Hölder bounds at positive viscosity with moments of any prescribed order: the threshold for
`γ` depends on the order `q`, and the moment bound is uniform in the law and the viscosity. -/
private theorem exists_viscous_halfHolder_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar) (q : ℝ) (hq : 0 ≤ q) :
    ∃ γ0 B : ℝ, 0 < γ0 ∧ 0 < B ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ ν : {v : ℝ // 0 < v},
        ∃ K : (ℤ → ShellField d) → ℝ, Measurable K ∧ (∀ ω, 0 ≤ K ω) ∧
          ∫⁻ ω, ENNReal.ofReal (K ω) ^ q ∂M.P.toMeasure ≤ ENNReal.ofReal B ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ∃ v : Vec d → ℝ,
            ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
            v =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ivlim_sol 0 ξ ω ν ∧
            ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
              |v x - v y| ≤ K ω * Book.Ch02.vecNorm ξ * euclideanDist x y ^ (1 / 2 : ℝ) := by
  obtain ⟨floor, CH, kFloor, hfl, hCH, hk, hhol⟩ := ivpre_holder d hd cstar hc
  obtain ⟨C1, hC1, hH⟩ := hhol floor le_rfl kFloor le_rfl
  obtain ⟨C2, hC2, hT⟩ := literalCutoffDepth_properties d cstar hc kFloor hk floor hfl
  let C := max C1 C2
  have hC : 0 < C := zero_lt_one.trans_le (hC1.trans (le_max_left _ _))
  obtain ⟨γ1, hγ1, -, hH⟩ := hH C (le_max_left _ _)
  obtain ⟨γ2, hγ2, -, hcap, hT⟩ := hT C (le_max_right _ _)
  let a := q * Real.log 3 / 4
  have ha : 0 ≤ a := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity
  let γ3 := (8 * C * (a + 1))⁻¹
  refine ⟨min γ1 (min γ2 γ3), CH ^ q * ((1 + C) * Real.exp (a * ((⌈C⌉₊ + 1 : ℕ) : ℝ))),
    lt_min hγ1 (lt_min hγ2 (by positivity)), by positivity, fun γ hγ hle M hM ν ↦ ?_⟩
  have hle1 : γ ≤ γ1 := hle.trans (min_le_left _ _)
  have hle2 : γ ≤ γ2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : γ ≤ γ3 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhalf : (1 / 2 : ℝ) ≤ 1 - C * Real.sqrt γ := by
    have := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle2) hC.le).trans hcap
    linarith only [this]
  have hP := ivbridge_shellLaw M hM hc
  let X := literalCutoffDepth hP ν floor (1 / 2) kFloor 0 0
  have haγ : a ≤ (8 * C * γ)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hle3 (by positivity : 0 ≤ 8 * C * (a + 1))
    rw [mul_inv_cancel₀ (by positivity)] at h
    rw [← one_div, le_div_iff₀ (by positivity)]
    have h' : 0 ≤ 8 * C * γ := by positivity
    linarith only [h, h']
  obtain ⟨-, -, hXm, -, htail⟩ := hT hP hle2 ν (1 / 2) (by norm_num) hhalf 0 0
  have hmom := LagrangianIntermittency.liholder_expMoment_of_tail M.P.toMeasure hXm
    (hC1.trans (le_max_left _ _)) hγ htail ha haγ
  refine ⟨fun ω ↦ CH * (3 : ℝ) ^ ((X ω : ℝ) / 4), ?_, fun ω ↦ by positivity, ?_, ?_⟩
  · exact (measurable_const.pow (((measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ))).comp
      hXm).div_const _)).const_mul _
  · have he (ω : ℤ → ShellField d) : ENNReal.ofReal (CH * (3 : ℝ) ^ ((X ω : ℝ) / 4)) ^ q =
        ENNReal.ofReal (CH ^ q) * ENNReal.ofReal (Real.exp (a * X ω)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, Real.mul_rpow hCH.le (by positivity),
        ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      congr 3
      simp only [a]
      ring
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hmom _
  · filter_upwards [hH γ hγ hle1 M hM ν (1 / 2) (by norm_num) hhalf] with ω hω ξ
    obtain ⟨v, hvc, hva, -, hv⟩ := hω ξ
    refine ⟨v, hvc, hva, fun x hx y hy ↦ (hv x hx y hy).trans_eq ?_⟩
    rw [show (1 - (1 / 2 : ℝ)) * (X ω : ℝ) / 2 = (X ω : ℝ) / 4 by ring]

/-- A two-point half-Hölder bound on the closed unit cube bounds the half-Hölder seminorm on the open
cube with its Euclidean metric. -/
private theorem eHolderNorm_half_le {u : Vec d → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |u x - u y| ≤ K * euclideanDist x y ^ (1 / 2 : ℝ)) :
    eHolderNorm (1 / 2 : ℝ≥0) (fun x : {x : EuclideanSpace ℝ (Fin d) | WithLp.ofLp x ∈ cube 0 0} ↦
      u (WithLp.ofLp x.1)) ≤ ENNReal.ofReal K := by
  refine HolderWith.eHolderNorm_le (C := K.toNNReal) fun x y ↦ ?_
  have hxy := h _ (subset_closure x.2) _ (subset_closure y.2)
  have hd : euclideanDist (WithLp.ofLp x.1) (WithLp.ofLp y.1) = dist x y := by
    rw [ivcell_euclideanDist_eq, Subtype.dist_eq, dist_eq_norm]
    rfl
  rw [hd] at hxy
  rw [edist_dist, edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hxy).trans_eq ?_
  rw [ENNReal.ofReal_mul hK]
  simp [ENNReal.ofReal]

/-- Lemma 6.4(d): for `γ` below a threshold that depends on the order `P1`, the half-Hölder seminorm
of the inviscid solution on the open unit cube is a.e. measurable and has a moment of order `P1`
bounded uniformly in `γ`, the law and the unit slope. -/
theorem exists_lintegral_eHolderNorm_half_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    (P1 : ℝ) (hP1 : 0 < P1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let V : Set (EuclideanSpace ℝ (Fin d)) := {x | WithLp.ofLp x ∈ cube 0 0}
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          let hold : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
            eHolderNorm (1 / 2 : ℝ≥0) (fun x : V ↦ inviscidSolution 0 ξ ω (WithLp.ofLp x.1)) ^ P1
          AEMeasurable hold M.P.toMeasure ∧ ∫⁻ ω, hold ω ∂M.P.toMeasure ≤ ENNReal.ofReal C := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, B, h1, hB, H1⟩ := exists_viscous_halfHolder_moment d hd cstar hc P1 hP1.le
  obtain ⟨γ2, h2, H2⟩ := ivlim_ae_inviscidSolution d hd cstar hc
  refine ⟨min γ1 γ2, B, lt_min h1 h2, hB, fun γ hγ hle ↦ ?_⟩
  intro V M hM hrot ξ hξ hold
  obtain ⟨_, -, H2⟩ := H2 γ hγ (hle.trans (min_le_right _ _))
  obtain ⟨hlim, hlin⟩ := H2 M hM hrot
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU, hUeq, -⟩ := inc_exists_measurable_solution (m := 0)
      (hlim.mono fun ω h e ↦ ⟨_, (h 0 e).1, fun v hv ↦ isInviscidLimit_unique hv (h 0 e).1⟩)
      (hlin.mono fun ω h ↦ h 0)
    have : Nonempty V := ⟨⟨0, mem_cube_iff_norm_sub_lt.2 (by simp)⟩⟩
    refine (aemeasurable_eHolderNorm (1 / 2 : ℝ≥0) (fun ω ↦ ?_) fun x ↦ ?_).pow_const P1
    · exact (continuous_inviscidSolution 0 ξ ω).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    · refine ⟨fun ω ↦ U ω ξ (WithLp.ofLp x.1),
        hU.comp (g := fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2)
          (f := fun ω ↦ (ω, ξ, WithLp.ofLp x.1)) (measurable_id.prodMk measurable_const), ?_⟩
      filter_upwards [hUeq] with ω hω
      rw [hω]
  · choose K hKm hK0 hKB hKH using fun ν ↦ H1 γ hγ (hle.trans (min_le_left _ _)) M hM ν
    let ν : ℕ → {v : ℝ // 0 < v} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
    have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
      tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ (ν n).2⟩)
    have hle' : ∀ᵐ ω ∂M.P.toMeasure,
        hold ω ≤ liminf (fun n ↦ ENNReal.ofReal (K (ν n) ω) ^ P1) atTop := by
      filter_upwards [hlim, ae_all_iff.2 fun n ↦ hKH (ν n)] with ω hω hn
      choose v hvc hva hv using fun n ↦ hn n ξ
      simp only [hξ, mul_one] at hv
      refine le_of_forall_gt_imp_ge_of_dense fun l hl ↦ ?_
      rcases eq_or_ne l ⊤ with rfl | hltop
      · exact le_top
      have hltop' : l ^ P1⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hP1.le) hltop
      have hfr : ∃ᶠ n in atTop, K (ν n) ω ≤ (l ^ P1⁻¹).toReal :=
        (frequently_lt_of_liminf_lt (by isBoundedDefault) hl).mono fun n h ↦
          (ENNReal.ofReal_le_iff_le_toReal hltop').1 ((ENNReal.le_rpow_inv_iff hP1).2 h.le)
      have h := eHolderNorm_half_le ENNReal.toReal_nonneg
        (ivlim_holder_of_frequently (hω 0 ξ).1 hν hvc hva hfr hv)
      rw [ENNReal.ofReal_toReal hltop'] at h
      exact (ENNReal.le_rpow_inv_iff hP1).1 h
    calc ∫⁻ ω, hold ω ∂M.P.toMeasure
        ≤ ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (K (ν n) ω) ^ P1) atTop ∂M.P.toMeasure :=
          lintegral_mono_ae hle'
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (K (ν n) ω) ^ P1 ∂M.P.toMeasure) atTop :=
          lintegral_liminf_le fun n ↦ (hKm (ν n)).ennreal_ofReal.pow_const _
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hKB (ν n))

end ScalarMultifractal.Growth.Holder
