module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Flat.Every.Oscillation
public import QuenchedIntermittency.Flat.Every.Tail
import IntermittentField.Signed.NinthId.Sel
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Limit.Conv
import AnomalousScaling.Model.Core.Facts

/-! # Corollary 3.8(c), second limit (`07-flat.tex:112`)

If almost surely `u⁰_0[ξ]` is not constant on the ball `B ⊆ A_*` for every unit `ξ`, then
`ℙ[inf_ξ ‖u⁰_0[ξ] - (u⁰_0[ξ])_B‖_{L̲²(B)} < ε] → 0`.  The event is not known to be measurable; the
proof bounds it by the measurable events defined with the positive-viscosity solutions `u^{1/(k+1)}`
(`qievery_tendsto_measure_inf_lt`), whose oscillations are measurable in `ω` and converge to that of
`u⁰_0[ξ]` where `u⁰_0` is the inviscid limit, linear in `ξ` (`cnid_selection`). -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form

namespace QuenchedIntermittency.Flat

/-- The unit sphere of `Vec d` is compact. -/
theorem qievery_isCompact_sphere {d : ℕ} : IsCompact {ξ : Vec d | Book.Ch02.vecNorm ξ = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq ?_ continuous_const) ?_
  · unfold Book.Ch02.vecNorm
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset fun ξ hξ ↦ ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_vecNorm ξ).trans hξ.le

/-- **Corollary 3.8(c), second limit** (`07:112`): see the module docstring. -/
theorem qievery_tendsto_prob_oscillation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        ¬ ∃ a : ℝ, ∀ x ∈ Metric.ball c r, inviscidSolution 0 ξ ω x = a) →
      Tendsto (fun ε : ℝ ↦ M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}) (𝓝[>] 0) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsel⟩ := cnid_selection d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot c r hr hB hnc ↦ ?_⟩
  set U : Set (Vec d) := Metric.ball c r with hU
  have hm : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  have hpos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c hr).ne' hb.measure_lt_top.ne
  have hsub : U ⊆ cube 0 0 := hB.trans (by simpa using cube_sub_two_subset (0 : Vec d) 0)
  let ν : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)⟩)
  let uν : ℕ → Vec d → (ℤ → ShellField d) → Vec d → ℝ := fun k ξ ω ↦
    TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField (ν k).1 0 ω)
      (coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1) ξ 0
  have hfin : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have hmemν : ∀ (v : {v : ℝ // 0 < v}) (ξ : Vec d) (ω : ℤ → ShellField d),
      MemLp (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField v.1 0 ω)
        (coeffField_isUniformlyElliptic v.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) 2
        (volume.restrict U) := fun v ξ ω ↦ by
    have hℓ : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
    exact (exosc_memLp_of_continuous hm hb hℓ).add
      ((Lp.memLp (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0)
        (coeffField v.1 0 ω)
        (coeffField_isUniformlyElliptic v.2 0 ω (cube_isDomain 0 0).2.1) ξ 0))).mono_measure
        (Measure.restrict_mono_set _ hsub))
  have hae := (hsel γ hγ hle M hM hrot).and hnc
  refine qievery_tendsto_measure_inf_lt (P := M.P.toMeasure) (S := {ξ : Vec d | Book.Ch02.vecNorm ξ = 1})
    qievery_isCompact_sphere
    (G := {ω | ((∀ ξ, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω)) ∧ ∀ ξ : Vec d,
        inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω) ∧
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ¬ ∃ a : ℝ, ∀ x ∈ Metric.ball c r,
          inviscidSolution 0 ξ ω x = a})
    (ae_iff.1 hae)
    (q := fun ω ξ ↦ Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2))
    (qk := fun k ω ξ ↦ cubeOscillation U 0 (uν k ξ ω)) ?_ ?_ ?_ ?_
  · intro k ξ
    exact exosc_measurable_oscillation hm hb hpos hsub ξ 0 (ν k)
  · rintro ω ⟨⟨hIL, -⟩, -⟩ ξ
    simp only [← hU, qievery_sqrt_average_eq]
    exact (exosc_tendsto_oscillation hm hpos hfin hsub 0 (F := comap Subtype.val (𝓝[>] 0))
      (f := fun v : {v : ℝ // 0 < v} ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
        (coeffField v.1 0 ω) (coeffField_isUniformlyElliptic v.2 0 ω (cube_isDomain 0 0).2.1) ξ 0)
      (fun v ↦ hmemν v ξ ω) (exosc_memLp_of_continuous hm hb (hIL ξ).1)
      (hIL ξ).2.2).comp hν
  · rintro ω ⟨⟨hIL, hlin⟩, -⟩
    have : (fun ξ : Vec d ↦ Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2)) =
        fun ξ ↦ cubeOscillation U 0 (fun x ↦ ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω x) := by
      funext ξ
      rw [← hU, qievery_sqrt_average_eq, hlin ξ]
      congr 1
      funext x
      simp [Finset.sum_apply]
    rw [this]
    exact qievery_continuous_oscillation_sum hm hb hpos fun k ↦ (hIL _).1
  · rintro ω ⟨⟨hIL, -⟩, hne⟩ ξ hξ
    by_contra h0
    have h1 : cubeOscillation U 0 (inviscidSolution 0 ξ ω) = 0 := by
      rw [← qievery_sqrt_average_eq]
      exact le_antisymm (not_lt.1 h0) (Real.sqrt_nonneg _)
    exact hne ξ hξ (qievery_const_of_cubeOscillation_eq_zero Metric.isOpen_ball hb hpos
      (hIL ξ).1 h1)
end QuenchedIntermittency.Flat
