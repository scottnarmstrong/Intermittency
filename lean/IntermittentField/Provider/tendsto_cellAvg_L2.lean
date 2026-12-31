module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Corollaries.LLN.Pair
import IntermittentField.Corollaries.LLN.Single
import IntermittentField.Limits.Convergence.PolyGrowth
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import IntermittentField.Frozen.tendsto_cell_uniform

/-! # Proof of `IntermittentField.tendsto_cellAvg_L2`

Corollary 3.12(a) at `ν > 0`: one environment (`sections/06-genealogy.tex:154-159`). Along a subsequence with
`n = m - 2` use Corollary 3.7(a) for `|g - ḡ|²` (`lln_core_eq`); along one with `n < m - 2` use Theorem 3.6(b) for
the sampling tree with a root of scale `m - 2` and two uniform children (`lln_core_lt`). Every sequence has a
subsequence of one of the two kinds.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

theorem tendsto_cellAvg_L2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ g : Mat d × Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      Integrable (fun ω ↦ g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
        ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
          MatrixChaos.brownianSL hG₀ lam.toNNReal ω))) P₀ ∧
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦
          g (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
            energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω)) -
          ∫ ω₀, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀, Real.exp (-lam) •
            ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀).transpose *
              MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀)) ∂P₀) 2 (M N).P.toMeasure)
        atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ g hg hgrowth
  obtain ⟨Cg, q, hCg⟩ := hgrowth
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, hpoly⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ
      lam hlam hlim
      Ω₀ P₀ G₀ hG₀
    exact (hpoly g hg ⟨Cg, q, hCg⟩).2.1
  obtain ⟨C', hC'⟩ := cvlaw_polyGrowth_nonneg_exponent hg hCg
  have hq : 0 ≤ max q 0 := le_max_right _ _
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  by_cases h : ∃ᶠ k in atTop, n (ns k) = m (ns k) - 2
  · obtain ⟨φ, hφ, hφ'⟩ := Filter.extraction_of_frequently_atTop h
    refine ⟨φ, ?_⟩
    have hσ : Tendsto (fun k ↦ ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
    exact Corollaries.LLN.lln_core_eq d hd cstar hcstar R (fun k ↦ γ (ns (φ k)))
      (fun k ↦ hγ _) (hγ0.comp hσ) (fun k ↦ M (ns (φ k))) (fun k ↦ hM _) (fun k ↦ hRot _)
      (fun k ↦ m (ns (φ k))) (fun k ↦ n (ns (φ k))) (fun k ↦ hn _) (fun k ↦ hϱ _) lam hlam
      (hlim.comp hσ) hφ' Ω₀ P₀ G₀ hG₀ g hg C' (max q 0) hC'
  · have h' : ∃ᶠ k in atTop, n (ns k) < m (ns k) - 2 := by
      rw [Filter.not_frequently] at h
      exact (Filter.Eventually.frequently (h.mono fun k hk ↦ lt_of_le_of_ne (hn _) hk))
    obtain ⟨φ, hφ, hφ'⟩ := Filter.extraction_of_frequently_atTop h'
    refine ⟨φ, ?_⟩
    have hσ : Tendsto (fun k ↦ ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
    exact Corollaries.LLN.lln_core_lt d hd cstar hcstar R (fun k ↦ γ (ns (φ k)))
      (fun k ↦ hγ _) (hγ0.comp hσ) (fun k ↦ M (ns (φ k))) (fun k ↦ hM _) (fun k ↦ hRot _)
      (fun k ↦ m (ns (φ k))) (fun k ↦ n (ns (φ k))) (fun k ↦ hn _) (fun k ↦ hϱ _) lam hlam
      (hlim.comp hσ) hφ' Ω₀ P₀ G₀ hG₀ g hg C' (max q 0) hq hC'

end

end IntermittentField.Provider
