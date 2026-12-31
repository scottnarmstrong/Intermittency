module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import SpontaneousStochasticity.Frozen.InviscidEffectiveDiffusivity

/-! Proof of the theorem `IntermittentField.existsUnique_tendsto_sigmaBar` (`sections/01-statements.tex:167-169`). -/

public section

open Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField.Provider

theorem existsUnique_tendsto_sigmaBar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ, ∃! s : ℝ, 0 < s ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 s) := by
  obtain ⟨g0, _κ₁, _C, -, h⟩ :=
    SpontaneousStochasticity.inviscidEffectiveDiffusivity d hd cstar hcstar.1
  refine ⟨g0.1, g0.2.1, fun γ hγ hγA M hM _ m ↦ ?_⟩
  obtain ⟨rfl, hc, -⟩ := hM
  have hP : SpontaneousStochasticity.ShellLaw d M.gamma cstar M.P :=
    ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4, hc⟩
  obtain ⟨s0, hs0, -⟩ := h M.gamma ⟨hγ, hγA⟩ M.P hP
  have hT : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (s0 m)) := (hs0 m).2.1
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := by
    refine comap_neBot fun t ht ↦ ?_
    obtain ⟨x, hx⟩ := (nhdsGT_neBot (0 : ℝ)).nonempty_of_mem
      (inter_mem ht self_mem_nhdsWithin)
    exact ⟨⟨x, hx.2⟩, hx.1⟩
  exact ⟨s0 m, ⟨(hs0 m).1, hT⟩, fun s hs ↦ tendsto_nhds_unique hs.2 hT⟩

end IntermittentField.Provider
