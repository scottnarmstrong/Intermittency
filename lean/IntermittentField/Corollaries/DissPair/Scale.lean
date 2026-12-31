module

public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Heights.Profile

/-! # Passing from the scale `n` to `n - N₀` (`06:140`)

Eventually `ϱ_{n'+2} ≤ 2R` and `H_m(n') → λ` for `n' = n - N₀`, by the Lipschitz bound of the height.
-/

public section

open Filter Topology AnomalousScaling

namespace IntermittentField

theorem dpair_molecularRatio_le {cstar : ℝ} (hc : 0 < cstar) (ν γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (n : ℕ → ℤ) (R : ℝ) (N₀ : ℕ)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) :
    ∃ R' : ℝ, ∀ N, molecularRatio (ν N) (γ N) cstar (n N - N₀ + 2) ≤ R' := by
  obtain ⟨Γ, hΓ⟩ := hγ0.bddAbove_range
  have hΓ' : ∀ N, γ N ≤ Γ := fun N ↦ hΓ ⟨N, rfl⟩
  have hR : 0 ≤ R := by
    refine le_trans ?_ (hϱ 0)
    unfold molecularRatio
    have := hγ 0
    positivity
  refine ⟨R * (3 : ℝ) ^ (2 * Γ * N₀), fun N ↦ ?_⟩
  have h1 : molecularRatio (ν N) (γ N) cstar (n N - N₀ + 2) =
      molecularRatio (ν N) (γ N) cstar (n N + 2) * (3 : ℝ) ^ (2 * γ N * N₀) := by
    unfold molecularRatio
    have : (3 : ℝ) ^ (2 * γ N * (((n N - N₀ + 2 : ℤ)) : ℝ)) * (3 : ℝ) ^ (2 * γ N * N₀) =
        (3 : ℝ) ^ (2 * γ N * (((n N + 2 : ℤ)) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [← this]
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (2 * γ N * (((n N - N₀ + 2 : ℤ)) : ℝ))
    have h2 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (2 * γ N * N₀)
    field_simp
  rw [h1]
  refine mul_le_mul (hϱ N) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) hR
  have := hΓ' N
  have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  nlinarith

theorem dpair_tendsto_height {cstar : ℝ} (hc : 0 < cstar) (ν γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2) (N₀ : ℕ) (lam : ℝ)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N - N₀)) atTop (𝓝 lam) := by
  have hup : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N) + γ N * N₀ * Real.log 3) atTop
      (𝓝 lam) := by
    simpa using hlim.add ((hγ0.mul_const (N₀ : ℝ)).mul_const (Real.log 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hup (fun N ↦ ?_) (fun N ↦ ?_)
  · have := height_sub_mem (ν := ν N) (hγ N) hc (m := m N) (l := n N - N₀) (l' := n N)
      (by omega) (hn N)
    linarith [this.1]
  · have := height_sub_mem (ν := ν N) (hγ N) hc (m := m N) (l := n N - N₀) (l' := n N)
      (by omega) (hn N)
    have h2 : ((n N : ℤ) : ℝ) - ((n N - N₀ : ℤ) : ℝ) = N₀ := by push_cast; ring
    rw [h2] at this
    linarith [this.2]

end IntermittentField
