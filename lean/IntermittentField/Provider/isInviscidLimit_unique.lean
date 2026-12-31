module

public import IntermittentField.Frozen.Defs.IsInviscidLimit

/-! Proof of the theorem `IntermittentField.isInviscidLimit_unique` (`sections/01-statements.tex:172-177`). -/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField.Provider

variable {d : ℕ}

theorem isInviscidLimit_unique [NeZero d] {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    {u v : Vec d → ℝ} (hu : IsInviscidLimit m ξ ω u) (hv : IsInviscidLimit m ξ ω v) : u = v := by
  obtain ⟨huc, huo, hul⟩ := hu
  obtain ⟨hvc, hvo, hvl⟩ := hv
  have hne : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := by
    refine comap_neBot fun t ht ↦ ?_
    obtain ⟨x, hx⟩ := (nhdsGT_neBot (0 : ℝ)).nonempty_of_mem
      (inter_mem ht self_mem_nhdsWithin)
    exact ⟨⟨x, hx.2⟩, hx.1⟩
  set μ : Measure (Vec d) := volume.restrict (cube 0 m)
  -- `‖u − v‖_{L^∞(□_m)} ≤ ‖w^ν − v‖ + ‖w^ν − u‖ → 0`.
  have h0 : eLpNorm (u - v) ⊤ μ = 0 := by
    refine le_antisymm (ge_of_tendsto (by simpa using hvl.add hul) (Eventually.of_forall
      fun ν ↦ ?_)) bot_le
    refine le_trans (le_of_eq (congrArg (eLpNorm · ⊤ μ) ?_)) (eLpNorm_sub_le le_top)
    funext x
    simp only [Pi.sub_apply]
    ring
  have hae : (u - v) =ᵐ[μ] (0 : Vec d → ℝ) := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 h0
  have hon := Measure.eqOn_open_of_ae_eq hae (cube_isDomain 0 m).1
    (huc.sub hvc).continuousOn continuousOn_const
  funext x
  by_cases hx : x ∈ cube 0 m
  · exact sub_eq_zero.1 (hon hx)
  · rw [huo x hx, hvo x hx]

end IntermittentField.Provider
