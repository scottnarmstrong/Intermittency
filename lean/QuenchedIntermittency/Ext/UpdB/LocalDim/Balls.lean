module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Shared.WindowCoord
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Second.Pass2.Integrate
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Zero.Dissipation.Variation
import Mathlib.Analysis.SpecificLimits.Basic
import QuenchedIntermittency.Ext.UpdB.LocalDim.Cells

/-! # The mass of a ball and the oscillation on nearby balls (Theorem 3.17, Step 2)

(e.l.ball1), (e.l.ball2), `sections/11-large.tex:45-53`: a ball of radius `r` with `3^{-j} ≤ r < 3^{1-j}`
meets at most `9^d` closed cells of depth `j`, each with its enlargement inside the ball of radius `6r`, and
lies in the enlargement of any closed cell containing its centre.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The slope energy measure is the energy in the direction of the slope. -/
theorem qidim_slopeEnergyMeasure_apply {μω : VectorMeasure (Vec d) (Mat d)}
    (hpsd : ∀ E, MeasurableSet E → (μω E).PosSemidef) (ξ : Vec d) {E : Set (Vec d)}
    (hE : MeasurableSet E) :
    slopeEnergyMeasure ξ μω E = ENNReal.ofReal (vecDot ξ (matVecMul (μω E) ξ)) :=
  zdiss_totalVariation_apply μω ξ hpsd hE

/-- Almost surely the energy measure has positive semidefinite values, and no slope energy measure
charges the boundary of a triadic cell of the unit cube. -/
theorem qidim_energyMeasure_regular (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, (∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
        ∀ (ξ : Vec d) (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 0 →
          slopeEnergyMeasure ξ (μ ω) (frontier (cube (latticePt n y) n)) = 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, γ₀, -, hγ₀, H⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  obtain ⟨hpsd, hfr, -⟩ := H γ hγ hle M hM hrot μ hμ
  have hnull : ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (y : Fin d → ℤ),
      cube (latticePt n y) n ⊆ cube 0 0 → μ ω (frontier (cube (latticePt n y) n)) = 0 := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun y ↦ ?_
    by_cases h : cube (latticePt n y) n ⊆ cube 0 0
    · have := (hfr (latticePt n y) ((3 : ℝ) ^ n / 2) (by positivity)
        (by rw [← Dimension.cube_eq_ball]; exact h.trans subset_closure)).2
      filter_upwards [this] with ω hω _
      rwa [Dimension.cube_eq_ball]
    · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  filter_upwards [hpsd, hnull] with ω h₁ h₂
  refine ⟨h₁, fun ξ n y hy ↦ ?_⟩
  rw [qidim_slopeEnergyMeasure_apply h₁ ξ isClosed_frontier.measurableSet, h₂ n y hy]
  simp [vecDot, matVecMul]

/-- The first ball inequality from a mass bound on cells, for an arbitrary measure (`11-large.tex:45-48`). -/
private theorem qidim_ball_mass_le {m : Measure (Vec d)} {u : Vec d → ℝ} (hu : Continuous u)
    {K r : ℝ} (hK : 0 ≤ K) {x : Vec d} {j : ℕ} (hr : (3 : ℝ) ^ (-(j : ℤ)) ≤ r)
    (hr' : r < 3 * (3 : ℝ) ^ (-(j : ℤ))) (hB : Metric.ball x (6 * r) ⊆ cube 0 0)
    (hnull : ∀ y : Fin d → ℤ, cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ⊆ cube 0 0 →
      m (frontier (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) = 0)
    (hcell : ∀ y ∈ cellIndex d (-(j : ℤ)) 0,
      cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)) ⊆ cube 0 0 →
      m (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ))) ≤ ENNReal.ofReal (K *
        normalizedL2On (cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ))) (fun z ↦ u z -
          volumeAverage (cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ))) u) ^ 2)) :
    m (Metric.ball x r) ≤ ENNReal.ofReal (36 ^ d * K *
      normalizedL2On (Metric.ball x (6 * r))
        (fun z ↦ u z - volumeAverage (Metric.ball x (6 * r)) u) ^ 2) := by
  classical
  set δ : ℝ := (3 : ℝ) ^ (-(j : ℤ)) with hδdef
  have hδ : 0 < δ := by positivity
  have hr0 : 0 < r := hδ.trans_le hr
  have h9 : (3 : ℝ) ^ (2 - (j : ℤ)) = 9 * δ := by
    rw [hδdef, sub_eq_add_neg, zpow_add₀ (by norm_num)]
    norm_num
  let Q (y : Fin d → ℤ) := cube (latticePt (-(j : ℤ)) y) (-(j : ℤ))
  let U (y : Fin d → ℤ) := cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ))
  let O := normalizedL2On (Metric.ball x (6 * r))
    (fun z ↦ u z - volumeAverage (Metric.ball x (6 * r)) u)
  have hQ (y : Fin d → ℤ) : Q y = Metric.ball (latticePt (-(j : ℤ)) y) (δ / 2) :=
    Dimension.cube_eq_ball _ _
  have hU (y : Fin d → ℤ) : U y = Metric.ball (latticePt (-(j : ℤ)) y) (9 * δ / 2) := by
    rw [← h9]
    exact Dimension.cube_eq_ball _ _
  let S : Finset (Fin d → ℤ) := (Fintype.piFinset fun a ↦
    Finset.Icc (⌊x a / δ⌋ - 4) (⌊x a / δ⌋ + 4)).filter
      fun y ↦ dist (latticePt (-(j : ℤ)) y) x < r + δ / 2
  have hcard : (S.card : ℝ) ≤ 9 ^ d := by
    have h : S.card ≤ 9 ^ d := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset, Finset.prod_congr rfl fun a _ ↦ show
        (Finset.Icc (⌊x a / δ⌋ - 4) (⌊x a / δ⌋ + 4)).card = 9 by rw [Int.card_Icc]; omega]
      simp
    exact_mod_cast h
  have hmem {y : Fin d → ℤ} (hy : dist (latticePt (-(j : ℤ)) y) x < r + δ / 2) :
      y ∈ S := by
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a ↦ ?_, hy⟩
    have ha := (dist_le_pi_dist (latticePt (-(j : ℤ)) y) x a).trans_lt hy
    have e : latticePt (-(j : ℤ)) y a = δ * y a := rfl
    rw [Real.dist_eq, e, abs_lt] at ha
    have h₁ : (y a : ℝ) < x a / δ + 4 := by
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ]
      nlinarith only [ha.2, hr', hδ]
    have h₂ : x a / δ < y a + 4 := by
      rw [div_lt_iff₀ hδ]
      nlinarith only [ha.1, hr', hδ]
    have h₃ := Int.floor_le (x a / δ)
    have h₄ := Int.lt_floor_add_one (x a / δ)
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : ((⌊x a / δ⌋ : ℤ) : ℝ) < ((y a + 4 : ℤ) : ℝ) := by push_cast; linarith only [h₂, h₃]
      have := Int.cast_lt.1 this
      omega
    · have : (y a : ℝ) < ((⌊x a / δ⌋ + 1 + 4 : ℤ) : ℝ) := by push_cast; linarith only [h₁, h₄]
      have := Int.cast_lt.1 this
      omega
  have hcov : Metric.ball x r ⊆ ⋃ y ∈ S, closure (Q y) := by
    intro z hz
    obtain ⟨y, hy⟩ := quenched_round z (-(j : ℤ))
    rw [← dist_eq_norm] at hy
    refine Set.mem_iUnion₂.2 ⟨y, hmem ?_, ?_⟩
    · have := dist_triangle_left (latticePt (-(j : ℤ)) y) x z
      have := Metric.mem_ball.1 hz
      linarith
    · rw [show closure (Q y) = _ from Dimension.closure_cube_eq _ _]
      exact hy
  have hUB {y : Fin d → ℤ} (hy : y ∈ S) : U y ⊆ Metric.ball x (6 * r) := by
    rw [hU]
    exact Metric.ball_subset_ball' (by linarith [(Finset.mem_filter.1 hy).2])
  have hbound {y : Fin d → ℤ} (hy : y ∈ S) :
      m (closure (Q y)) ≤ ENNReal.ofReal (4 ^ d * K * O ^ 2) := by
    have hUD : U y ⊆ cube 0 0 := (hUB hy).trans hB
    have hQU : Q y ⊆ U y := by
      rw [hQ, hU]
      exact Metric.ball_subset_ball (by linarith only [hδ])
    have hy0 : y ∈ cellIndex d (-(j : ℤ)) 0 := by
      refine ivcells_mem_cellIndex.2 (hUD ?_)
      rw [hU]
      exact Metric.mem_ball_self (by positivity)
    rw [measure_closure_of_null_frontier (hnull y (hQU.trans hUD))]
    refine (hcell y hy0 hUD).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmono := qidim_ball_oscillation_mono hu (x := x) (r := 6 * r)
      (y := latticePt (-(j : ℤ)) y) (s := 9 * δ / 2) (by positivity) (by positivity)
      (by rw [← hU]; exact hUB hy)
    rw [← hU] at hmono
    calc K * _ ≤ K * ((6 * r / (9 * δ / 2)) ^ d * O ^ 2) := mul_le_mul_of_nonneg_left hmono hK
      _ ≤ K * (4 ^ d * O ^ 2) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          linarith only [hr']
      _ = _ := by ring
  calc m (Metric.ball x r) ≤ ∑ y ∈ S, m (closure (Q y)) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ S.card • ENNReal.ofReal (4 ^ d * K * O ^ 2) := Finset.sum_le_card_nsmul _ _ _ fun _ ↦ hbound
    _ = ENNReal.ofReal (S.card * (4 ^ d * K * O ^ 2)) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (9 ^ d * (4 ^ d * K * O ^ 2)) := by gcongr
    _ = _ := by
        congr 1
        rw [show (36 : ℝ) = 9 * 4 by norm_num, mul_pow]
        ring

/-- A ball lies in the enlargement of a cell near its centre, which lies in the ball of five times
the radius (`11-large.tex:49-53`). -/
private theorem qidim_exists_window {r : ℝ} (x : Vec d) {j : ℕ} (hr : (3 : ℝ) ^ (-(j : ℤ)) ≤ r)
    (hr' : r < 3 * (3 : ℝ) ^ (-(j : ℤ))) :
    ∃ y : Fin d → ℤ, Metric.ball x r ⊆ cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)) ∧
      cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)) ⊆ Metric.ball x (5 * r) := by
  have hδ : (0 : ℝ) < 3 ^ (-(j : ℤ)) := by positivity
  have h9 : (3 : ℝ) ^ (2 - (j : ℤ)) = 9 * 3 ^ (-(j : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
    norm_num
  obtain ⟨y, hy⟩ := quenched_round x (-(j : ℤ))
  rw [← dist_eq_norm] at hy
  refine ⟨y, ?_, ?_⟩ <;> rw [Dimension.cube_eq_ball, h9] <;> refine Metric.ball_subset_ball' ?_
  · linarith only [hy, hr', hδ]
  · rw [dist_comm]
    linarith only [hy, hr]

/-- The depth `j = ⌈log₃(1/r)⌉` of a small radius: `3^{-j} ≤ r < 3^{1-j}`. -/
private theorem qidim_radius_depth : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    0 < r ∧ ((⌈Real.logb 3 r⁻¹⌉₊ : ℕ) : ℤ) = ⌈Real.logb 3 r⁻¹⌉ ∧
      (3 : ℝ) ^ (-((⌈Real.logb 3 r⁻¹⌉₊ : ℕ) : ℤ)) ≤ r ∧
      r < 3 * (3 : ℝ) ^ (-((⌈Real.logb 3 r⁻¹⌉₊ : ℕ) : ℤ)) := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hinv : 0 < r⁻¹ := inv_pos.2 hr.1
  have hlog : 0 ≤ Real.logb 3 r⁻¹ :=
    Real.logb_nonneg (by norm_num) ((one_le_inv₀ hr.1).2 hr.2.le)
  set J := ⌈Real.logb 3 r⁻¹⌉₊ with hJ
  have h₁ : r⁻¹ ≤ (3 : ℝ) ^ J := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hinv).1 (Nat.le_ceil _)
  have h₂ : (3 : ℝ) ^ J < 3 * r⁻¹ := by
    have h := Nat.ceil_lt_add_one hlog
    rw [← hJ, ← sub_lt_iff_lt_add, Real.lt_logb_iff_rpow_lt (by norm_num) hinv,
      Real.rpow_sub_one (by norm_num), Real.rpow_natCast, div_lt_iff₀ (by norm_num)] at h
    linarith only [h]
  have h₃ : (0 : ℝ) < 3 ^ J := by positivity
  refine ⟨hr.1, Int.natCast_ceil_eq_ceil hlog, ?_, ?_⟩ <;> rw [zpow_neg, zpow_natCast]
  · exact (inv_le_comm₀ hr.1 h₃).1 h₁
  · rw [← div_eq_mul_inv, lt_div_iff₀ h₃]
    calc r * 3 ^ J < r * (3 * r⁻¹) := mul_lt_mul_of_pos_left h₂ hr.1
      _ = 3 := by rw [mul_left_comm, mul_inv_cancel₀ hr.1.ne', mul_one]

/-- Step 2 of the proof of Theorem 3.17 (e.l.ball1, e.l.ball2, `11-large.tex:45–53`). With
`O_ξ(x,r) = ‖u_ξ − (u_ξ)_{B(x,r)}‖_{L̲²(B(x,r))}` and `j = ⌈log₃(1/r)⌉` (so `3^{−j} ≤ r < 3^{1−j}`): almost
surely, for every unit `ξ` and `x ∈ D`, for all small `r > 0`: `B(x,6r) ⊆ D`, `u_ξ` is square integrable on
`B(x,r)` and `B(x,6r)` (the domain of the two oscillations), `μ_ξ(B(x,r)) ≤ C(j+3)^{24} r^{d+γ−2} O_ξ(x,6r)²`
and `O_ξ(x,r)² ≤ C(j+3)^{12} r^{2−d−γ} μ_ξ(B(x,5r))`. -/
theorem energyMeasure_ball_oscillation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB C : ℝ, 0 < γB ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ x ∈ cube (0 : Vec d) 0,
        let O : ℝ → ℝ := fun r ↦ normalizedL2On (Metric.ball x r) fun z ↦
          inviscidSolution 0 ξ ω z - volumeAverage (Metric.ball x r) (inviscidSolution 0 ξ ω)
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          let j : ℤ := ⌈Real.logb 3 r⁻¹⌉
          Metric.ball x (6 * r) ⊆ cube (0 : Vec d) 0 ∧
          (∀ a ∈ ({1, 6} : Set ℝ), MemLp (inviscidSolution 0 ξ ω) 2
            (volume.restrict (Metric.ball x (a * r)))) ∧
          vecDot ξ (matVecMul (μ ω (Metric.ball x r)) ξ) ≤
            C * ((j : ℝ) + 3) ^ 24 * r ^ ((d : ℝ) + γ - 2) * O (6 * r) ^ 2 ∧
          O r ^ 2 ≤ C * ((j : ℝ) + 3) ^ 12 * r ^ (2 - (d : ℝ) - γ) *
            vecDot ξ (matVecMul (μ ω (Metric.ball x (5 * r))) ξ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, C, hγ₁, hC, H₁⟩ := energyMeasure_cell_oscillation d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := qidim_energyMeasure_regular d hd cstar hcstar
  refine ⟨min 1 (min γ₁ γ₂), 36 ^ d * C, lt_min one_pos (lt_min hγ₁ hγ₂), by positivity,
    fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  filter_upwards [H₁ γ hγ hle.2.1 M hM hrot μ hμ, H₂ γ hγ hle.2.2 M hM hrot μ hμ]
    with ω h₁ ⟨hpsd, hnull⟩ ξ hξ x hx O
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu := continuous_inviscidSolution 0 ξ ω
  set α : ℝ := (d : ℝ) + γ - 2 with hα
  have hα0 : 0 ≤ α := by linarith only [hα, hd2, hγ]
  have hdeep : Tendsto (fun r : ℝ ↦ ⌈Real.logb 3 r⁻¹⌉₊) (𝓝[>] 0) atTop :=
    tendsto_nat_ceil_atTop.comp ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_inv_nhdsGT_zero)
  have hD : ∀ᶠ r in 𝓝[>] (0 : ℝ), Metric.ball x (6 * r) ⊆ cube 0 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (cube_isDomain (0 : Vec d) 0).1 x hx
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 6 by positivity)] with r hr
    exact (Metric.ball_subset_ball (by linarith only [hr.2])).trans hball
  filter_upwards [qidim_radius_depth, hdeep.eventually h₁, hD]
    with r ⟨hr, hj, hlo, hhi⟩ hcell hB j
  set J := ⌈Real.logb 3 r⁻¹⌉₊
  have hjJ : (j : ℝ) = J := by exact_mod_cast hj.symm
  rw [hjJ]
  have hm (E : Set (Vec d)) (hE : MeasurableSet E) := qidim_slopeEnergyMeasure_apply hpsd ξ hE
  have hquad (E : Set (Vec d)) (hE : MeasurableSet E) := extwo_quad_nonneg (hpsd E hE) ξ
  have hpow : (3 : ℝ) ^ (α * J) = ((3 : ℝ) ^ (-(J : ℤ))) ^ (-α) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    ring_nf
  have hpow' : (3 : ℝ) ^ (-α * J) = ((3 : ℝ) ^ (-(J : ℤ))) ^ α := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    ring_nf
  refine ⟨hB, fun a _ ↦ exosc_memLp_of_continuous measurableSet_ball Metric.isBounded_ball hu,
    ?_, ?_⟩
  · have h := qidim_ball_mass_le (m := slopeEnergyMeasure ξ (μ ω)) hu
      (K := C * ((J : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-α * J)) (by positivity) hlo hhi hB
      (fun y hy ↦ hnull ξ _ y hy) (fun y hy hU ↦ by
        rw [hm _ (measurableSet_cube _ _)]
        exact ENNReal.ofReal_le_ofReal (hcell ξ hξ y hy hU).2.1)
    rw [hm _ measurableSet_ball, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    refine h.trans ?_
    rw [hpow', ← mul_assoc, ← mul_assoc]
    gcongr
  · obtain ⟨y, hin, hout⟩ := qidim_exists_window x hlo hhi
    have hUD : cube (latticePt (-(J : ℤ)) y) (2 - (J : ℤ)) ⊆ cube 0 0 :=
      hout.trans ((Metric.ball_subset_ball (by linarith only [hr])).trans hB)
    have hδ : (0 : ℝ) < 3 ^ (-(J : ℤ)) := by positivity
    have h9 : (3 : ℝ) ^ (2 - (J : ℤ)) = 9 * 3 ^ (-(J : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
      norm_num
    have hball := Dimension.cube_eq_ball (latticePt (-(J : ℤ)) y) (2 - (J : ℤ))
    have hy : y ∈ cellIndex d (-(J : ℤ)) 0 := by
      refine ivcells_mem_cellIndex.2 (hUD ?_)
      rw [hball]
      exact Metric.mem_ball_self (by positivity)
    have hosc := (hcell ξ hξ y hy hUD).2.2
    have hmono := qidim_ball_oscillation_mono hu (hs := hr) (by positivity) (hball ▸ hin)
    rw [← hball] at hmono
    have hmass : vecDot ξ (matVecMul (μ ω (cube (latticePt (-(J : ℤ)) y) (2 - (J : ℤ)))) ξ) ≤
        vecDot ξ (matVecMul (μ ω (Metric.ball x (5 * r))) ξ) := by
      have h := measure_mono (μ := slopeEnergyMeasure ξ (μ ω)) hout
      rwa [hm _ (measurableSet_cube _ _), hm _ measurableSet_ball,
        ENNReal.ofReal_le_ofReal_iff (hquad _ measurableSet_ball)] at h
    have hmass0 := hquad _ (measurableSet_ball (x := x) (ε := 5 * r))
    have hmassU := hquad _ (measurableSet_cube (latticePt (-(J : ℤ)) y) (2 - (J : ℤ)))
    have hscale : (3 : ℝ) ^ (α * J) ≤ 3 ^ d * r ^ (2 - (d : ℝ) - γ) := by
      calc (3 : ℝ) ^ (α * J) = ((3 : ℝ) ^ (-(J : ℤ))) ^ (-α) := hpow
        _ ≤ (r / 3) ^ (-α) := Real.rpow_le_rpow_of_nonpos (by positivity)
            (by linarith only [hhi]) (neg_nonpos.2 hα0)
        _ = 3 ^ α * r ^ (2 - (d : ℝ) - γ) := by
            rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
              div_inv_eq_mul, mul_comm, show -α = 2 - (d : ℝ) - γ by rw [hα]; ring]
        _ ≤ _ := by
            rw [← Real.rpow_natCast 3 d]
            gcongr
            · norm_num
            · linarith only [hα, hle.1]
    calc O r ^ 2 ≤ _ := hmono
      _ ≤ 5 ^ d * (C * ((J : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (α * J) *
          vecDot ξ (matVecMul (μ ω (cube (latticePt (-(J : ℤ)) y) (2 - (J : ℤ)))) ξ)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ d) hosc (sq_nonneg _)
            (by positivity)
          rw [div_le_iff₀ hr, h9]
          linarith only [hlo, hr]
      _ ≤ 5 ^ d * (C * ((J : ℝ) + 3) ^ 12 * (3 ^ d * r ^ (2 - (d : ℝ) - γ)) *
          vecDot ξ (matVecMul (μ ω (Metric.ball x (5 * r))) ξ)) := by gcongr
      _ = 15 ^ d * (C * ((J : ℝ) + 3) ^ 12 * r ^ (2 - (d : ℝ) - γ) *
          vecDot ξ (matVecMul (μ ω (Metric.ball x (5 * r))) ξ)) := by
          rw [show (15 : ℝ) = 5 * 3 by norm_num, mul_pow]
          ring
      _ ≤ 36 ^ d * (C * ((J : ℝ) + 3) ^ 12 * r ^ (2 - (d : ℝ) - γ) *
          vecDot ξ (matVecMul (μ ω (Metric.ball x (5 * r))) ξ)) := by
          gcongr
          norm_num
      _ = _ := by ring

end

end QuenchedIntermittency
