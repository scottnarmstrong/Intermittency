module

public import IntermittentField.Frozen.Defs.IsInviscidLimit
public import IntermittentField.Inviscid.Negative.Path.Solution

/-!
# The zero-trace parts converge in `L²(D)` to `u⁰ - ℓ_ξ`

`sections/07-inviscid.tex:149-150, 181`: along a sequence `ν_k ↓ 0` the functions
`w^{ν_k} = u^{ν_k}_0[ξ] - ℓ_ξ` converge uniformly on `D` (the definition of the inviscid limit), hence in
`L²(D)`, to `u⁰_0[ξ] - ℓ_ξ`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- If `ν_k ↓ 0` and `W k` is a.e. `u^{ν_k}_0[ξ] - ℓ_ξ`, then `W k → u⁰ - ℓ_ξ` in `L²(D)`. -/
theorem ivreg_tendsto_L2 [NeZero d] {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) (ν : ℕ → {v : ℝ // 0 < v})
    (hν : Tendsto (fun k ↦ (ν k).1) atTop (𝓝 0)) (W : ℕ → H1Function D)
    (hW : ∀ k, (W k).toFun =ᵐ[volume.restrict D] fun x ↦ TwoLevel.solutionFun (cube 0 0)
      (cube_isDomain 0 0) (coeffField (ν k).1 0 ω)
      (coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1) ξ 0 x - vecDot ξ x) :
    ∃ U : ScalarL2 D, (∀ᵐ x ∂volume.restrict D, U x = u x - vecDot ξ x) ∧
      Tendsto (fun k ↦ (W k).toScalarL2) atTop (𝓝 U) := by
  obtain ⟨hc, -, hlim⟩ := hu
  have hDb := (cube_isDomain (0 : Vec d) 0).2.1
  have hlin : Continuous fun x : Vec d ↦ vecDot ξ x := by
    unfold vecDot
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hfin : volume.restrict D Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict D) := ⟨hfin⟩
  have hg : MemLp (fun x ↦ u x - vecDot ξ x) 2 (volume.restrict D) := by
    obtain ⟨B, hB⟩ := (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      hDb.closure).exists_bound_of_continuousOn (hc.sub hlin).continuousOn
    refine MemLp.of_bound (hc.sub hlin).aestronglyMeasurable B ?_
    exact (ae_restrict_iff' (cube_isDomain 0 0).1.measurableSet).2
      (Eventually.of_forall fun x hx ↦ hB x (subset_closure hx))
  refine ⟨hg.toLp _, hg.coeFn_toLp, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm (p := 2)]
  have hν' : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hν, Eventually.of_forall fun k ↦ (ν k).2⟩)
  have hc0 : (volume.restrict D Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin.ne
  have hb2 := ENNReal.Tendsto.mul_const (hlim.comp hν') (Or.inr hc0)
  rw [zero_mul] at hb2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb2 (fun k ↦ zero_le)
    (fun k ↦ ?_)
  have hae : ∀ᵐ x ∂volume.restrict D, (W k).toFun x - (u x - vecDot ξ x) =
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField (ν k).1 0 ω)
        (coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1) ξ 0 x - u x := by
    filter_upwards [hW k] with x hx
    rw [hx]; ring
  calc _ = eLpNorm (fun x ↦ (W k).toFun x - (u x - vecDot ξ x)) 2 (volume.restrict D) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [H1Function.coeFn_toScalarL2 (W k), hg.coeFn_toLp] with x h1 h2
        simp only [Pi.sub_apply, h1]
    _ ≤ _ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top (by
          exact (W k).memL2.aestronglyMeasurable.sub (hc.sub hlin).aestronglyMeasurable)
    _ = _ := by rw [eLpNorm_congr_ae hae]; rfl

end IntermittentField
