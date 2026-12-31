module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Oscillation.FixedMain
import IntermittentField.Exponents.Oscillation.FixedSmall

/-!
# Lemma 8.5, Step 1: (e.ex.fixed) (08:178-180), on compact subsets of `D`

For `n ≥ 2`, `E ∑_{Q ∈ 𝒞_{-n}(D), Q ∩ W ≠ ∅} |Q| |𝔹_Q ξ|^p ≤ C 𝒮⁰_p(n)`, with `𝔹_Q` the inviscid cell matrix of
`Q` in `D = □_0` and `W ⊆ {|x|_∞ ≤ 1/2 - 3^{-k}/54}`. The cases `n ≥ k + 5` (`exosc_fixed_deep`) and `n ≤ k + 4`
(`exosc_fixed_shallow`) are glued here; `exosc_fixed` is the case `W = ½D`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- **(e.ex.fixed) on compact subsets** (Lemma 8.5, Step 1). For `γ` small, `2 ≤ p ≤ c_rg (γh)^{-1/2}` and every `k`
there is `C` such that for every rotation-invariant shell model, all unit `e', ξ`, every `n ≥ 2` and every
`W ⊆ {|x|_∞ ≤ 1/2 - 3^{-k}/54}` (in particular `W = [-1/2 + 3^{-k}, 1/2 - 3^{-k}]^d`),
`E ∑_{Q ∈ 𝒞_{-n}(D), Q ∩ W ≠ ∅} |Q| |𝔹_Q ξ|^p ≤ C 𝒮⁰_p(n)`. -/
theorem exosc_fixed_compact (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ n : ℤ, ∀ hn : 2 ≤ n,
      ∀ W : Set (Vec d), W ⊆ Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(k : ℤ)) / 54) →
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-n) 0 | (cube (latticePt (-n) y) (-n) ∩ W).Nonempty},
          (3 : ℝ) ^ (-(n * d : ℤ)) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-n) y) (-n) ω) ξ) ^ p)
          ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e' p n hn := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, crg, h1, hc, H1⟩ := exosc_fixed_deep d hd cstar hcstar κ hκ
  obtain ⟨γ2, h2, H2⟩ := exosc_fixed_shallow d hd cstar hcstar
  refine ⟨min γ1 γ2, crg, lt_min h1 h2, hc, fun γ hγ hle p hp hpc k ↦ ?_⟩
  obtain ⟨C1, hC1, HC1⟩ := H1 γ hγ (hle.trans (min_le_left _ _)) p hp hpc k
  obtain ⟨C2, hC2, HC2⟩ := H2 γ hγ (hle.trans (min_le_right _ _)) p hp (k + 4)
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun M hM hrot e' ξ he' hξ n hn W hW ↦ ?_⟩
  by_cases h5 : (k : ℤ) + 5 ≤ n
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = (t : ℤ) + (k + 5) := ⟨(n - (k + 5)).toNat, by omega⟩
    exact (HC1 M hM hrot e' ξ he' hξ t W hW).trans (by gcongr; exact le_max_left _ _)
  · exact (HC2 M hM hrot e' ξ he' hξ n hn (by omega) W).trans (by gcongr; exact le_max_right _ _)

/-- **(e.ex.fixed)** (Lemma 8.5, Step 1). For `γ` small and `2 ≤ p ≤ c_rg (γh)^{-1/2}` there is `C` such that for
every rotation-invariant shell model, all unit `e', ξ` and every `k ≥ 2`,
`E ∑_{Q ∈ 𝒞_{-k}(D), Q ∩ ½D ≠ ∅} |Q| |𝔹_Q ξ|^p ≤ C 𝒮⁰_p(k)`. -/
theorem exosc_fixed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ k : ℤ, ∀ hk : 2 ≤ k,
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
            (cube (latticePt (-k) y) (-k) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
          (3 : ℝ) ^ (-(k * d : ℤ)) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ^ p)
          ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e' p k hk := by
  obtain ⟨γB, crg, hγB, hcrg, H⟩ := exosc_fixed_compact d hd cstar hcstar κ hκ
  exact ⟨γB, crg, hγB, hcrg, fun γ hγ hle p hp hpc ↦ (H γ hγ hle p hp hpc 0).imp fun _ h ↦
    ⟨h.1, fun M hM hrot e' ξ he' hξ k hk ↦ h.2 M hM hrot e' ξ he' hξ k hk _
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))⟩⟩

end IntermittentField
