module

public import IntermittentField.Zero.Comparison.Main
public import IntermittentField.Zero.Cells.Close
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Corollaries.LLN.Facts
import AnomalousScaling.Model.Core.Facts

/-! # The comparison sequence for sequences of laws, eventually (09:4)

`zcells_sequence` is `zcomp_sequence` with the hypotheses of the energy measure needed
only eventually (the cell statements assume `IsEnergyMeasure` for large `N` only) and the
conclusions for large `N`, together with the a.e. measurability of `δ(ν_N)`; the other lemmas are the
elementary bookkeeping of the transfer (a bound for all `N` from one for large `N`, monotonicity of
`ϱ`, heights, and the a.e. measurability of the inviscid cell matrix).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace IntermittentField

variable {d : ℕ}

/-- The inviscid cell matrix of a cell of `□_m` is a.e. measurable in the shells. -/
theorem zcells_aemeasurable_inviscidCellMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 m →
        AEMeasurable (inviscidCellMatrix m (latticePt n y) n) M.P.toMeasure := by
  obtain ⟨γA, hγA, H⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot _ n y hsub ↦ aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦
    H γ hγ hle M hM hrot n y hsub _ (continuous_apply_apply a b)⟩

/-- A bound that holds for all large `N` holds, with a larger constant, for all `N`. -/
theorem zcells_exists_bound {g : ℕ → ℝ} (h : ∀ᶠ N in atTop, g N ≤ 1) : ∃ R : ℝ, ∀ N, g N ≤ R := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨1 + ∑ N ∈ Finset.range N₀, |g N|, fun N ↦ ?_⟩
  have hs : 0 ≤ ∑ N ∈ Finset.range N₀, |g N| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hN : N₀ ≤ N
  · linarith [hN₀ N hN]
  · have := Finset.single_le_sum (f := fun N ↦ |g N|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (not_le.1 hN))
    linarith [le_abs_self (g N)]

/-- The molecular ratio `ϱ_{n+2}` decreases with the scale `n`. -/
theorem zcells_molecularRatio_mono {ν γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {nb n : ℤ}
    (h : nb ≤ n) : molecularRatio ν γ cstar (n + 2) ≤ molecularRatio ν γ cstar (nb + 2) :=
  Corollaries.LLN.molecularRatio_anti hγ hc (by omega)

/-- If `a_N → l` and `0 ≤ a_N - b_N ≤ 1/(2N)` eventually, then `b_N → l`. -/
theorem zcells_tendsto_of_close {a b : ℕ → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ᶠ N : ℕ in atTop, 0 ≤ a N - b N ∧ a N - b N ≤ 1 / (2 * N)) : Tendsto b atTop (𝓝 l) := by
  have h0 : Tendsto (fun N : ℕ ↦ a N - b N) atTop (𝓝 0) := by
    have hu : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at this
      exact this.congr fun N ↦ by simp only [one_div, mul_inv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (h.mono fun N hN ↦ hN.1) (h.mono fun N hN ↦ hN.2)
  simpa using ha.sub h0

/-- **The comparison sequence, eventually** (09:4). -/
theorem zcells_sequence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (γ : ℕ → ℝ) (M : ℕ → ABKModel d) (m nb : ℕ → ℤ)
      (μ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
      (C : ℕ → Finset (ℤ × (Fin d → ℤ))), (∀ N, 0 < γ N) → Tendsto γ atTop (𝓝 0) →
      (∀ N, IsShellModel (M N) (γ N) cstar) → (∀ N, IsRotationInvariant (M N)) →
      (∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (μ N)) →
      (∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N)) →
      ∃ ν : ℕ → {v : ℝ // 0 < v}, ∀ᶠ N : ℕ in atTop,
        molecularRatio (ν N).1 (γ N) cstar (nb N + 2) ≤ 1 / N ∧
        (∀ l : ℤ, nb N ≤ l → l ≤ m N - 2 →
          0 ≤ height 0 (γ N) cstar (m N) l - height (ν N).1 (γ N) cstar (m N) l ∧
            height 0 (γ N) cstar (m N) l - height (ν N).1 (γ N) cstar (m N) l ≤ 1 / (2 * N)) ∧
        AEMeasurable (zcomp_delta (M N) (m N) (μ N) (C N) (ν N)) (M N).P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ N →
          eLpNorm (zcomp_delta (M N) (m N) (μ N) (C N) (ν N)) (ENNReal.ofReal q)
            (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := by
  have : NeZero d := ⟨by omega⟩
  intro γ M m nb μ C hγ hγ0 hM hRot hE hC
  obtain ⟨γA, hγA, H⟩ := zcomp_sequence d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := zcomp_aemeasurable_delta_all d hd cstar hcstar
  classical
  set A := min γA γ₂ with hA
  have hApos : 0 < A := lt_min hγA hγ₂
  let good : ℕ → Prop := fun N ↦ γ N ≤ A ∧ IsEnergyMeasure (M N) (m N) (μ N)
  let γ' : ℕ → ℝ := fun N ↦ if good N then γ N else γA + 1
  have hγ'pos : ∀ N, 0 < γ' N := fun N ↦ by
    simp only [γ']; split_ifs
    · exact hγ N
    · linarith
  have hg : ∀ N, good N → γ' N = γ N := fun N h ↦ by simp [γ', h]
  obtain ⟨ν, hν⟩ := H γ' M m nb μ C hγ'pos (fun N hN ↦ by
    by_cases h : good N
    · rw [hg N h] at hN ⊢
      exact ⟨hM N, hRot N, h.2, hC N⟩
    · exfalso
      have h' : γ' N = γA + 1 := by simp [γ', h]
      rw [h'] at hN
      linarith)
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ good N := by
    filter_upwards [eventually_ge_atTop 1, hγ0.eventually (Iic_mem_nhds hApos), hE] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨ν, hev.mono fun N ⟨h1, hgood⟩ ↦ ?_⟩
  have hN := hν N h1 (by rw [hg N hgood]; exact hgood.1.trans (min_le_left _ _))
  rw [hg N hgood] at hN
  exact ⟨hN.1, hN.2.1, H₂ (γ N) (hγ N) (hgood.1.trans (min_le_right _ _)) (M N) (hM N) (hRot N)
    (m N) (μ N) hgood.2 (C N) (hC N) (ν N), hN.2.2⟩

end IntermittentField
