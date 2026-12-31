module

public import IntermittentField.Frozen.Defs.height
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import Mathlib.Algebra.Order.Floor.Ring

/-! # Small molecular ratio and prescribed heights

Lemma 2.4(1), with the molecular ratio at the shifted bottom scale. The floor specialization uses
the scale of the Dirichlet cube in *The multifractal structure* (11-increments.tex:61,73).
-/

public section

open AnomalousScaling Filter Topology

namespace IntermittentField.Setting

/-- At vanishing molecular ratio, the height has the same limit as the uncorrected depth. -/
theorem tendsto_height_of_molecularRatio_add_two {cstar lam : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {ν γ : ℕ → ℝ}
    (hν : ∀ N, 0 ≤ ν N) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    {m n : ℕ → ℤ} (hn : ∀ N, n N ≤ m N - 2)
    (hρ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (n N + 2)) atTop (𝓝 0))
    (ht : Tendsto (fun N ↦ γ N * ((m N : ℝ) - n N - 2) * Real.log 3) atTop (𝓝 lam)) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam) := by
  have hlog : Tendsto (fun N ↦ Real.log (1 + molecularRatio (ν N) (γ N) cstar (n N + 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.add hρ).log (by norm_num : (1 + 0 : ℝ) ≠ 0)
  have hlo := ht.sub (hlog.const_mul (1 / 2))
  rw [mul_zero, sub_zero] at hlo
  have hb : ∀ᶠ N in atTop, γ N < 1 / 4 := hγ0.eventually (gt_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ht ?_ ?_
  · filter_upwards [hb] with N hN
    exact le_trans (le_max_right _ _)
      (exp_two_mul_height_and_bounds cstar hcstar (γ N) ⟨hγ N, hN.le⟩
        (ν N) (hν N) (n N) (m N) (hn N)).2.1
  · filter_upwards [hb] with N hN
    exact (exp_two_mul_height_and_bounds cstar hcstar (γ N) ⟨hγ N, hN.le⟩
      (ν N) (hν N) (n N) (m N) (hn N)).2.2

/-- Scale l minus the floor depth in the central ninth of the outer cube of scale l + 2. -/
theorem tendsto_height_floor_one {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {ν γ : ℕ → ℝ} (hν : ∀ N, 0 ≤ ν N) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (l : ℕ → ℤ)
    (hρ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar
      (l N - ⌊1 / (γ N * Real.log 3)⌋ + 2)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (l N + 2)
      (l N - ⌊1 / (γ N * Real.log 3)⌋)) atTop (𝓝 1) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let a := fun N ↦ γ N * Real.log 3
  have ha (N : ℕ) : 0 < a N := mul_pos (hγ N) hlog
  have ha0 : Tendsto a atTop (𝓝 0) := by simpa [a] using hγ0.mul_const (Real.log 3)
  refine tendsto_height_of_molecularRatio_add_two hcstar hν hγ hγ0 ?_ hρ ?_
  · intro N
    have hh : 0 ≤ ⌊1 / a N⌋ := Int.floor_nonneg.mpr (one_div_nonneg.mpr (ha N).le)
    change l N - ⌊1 / a N⌋ ≤ l N + 2 - 2
    omega
  · have hlo : Tendsto (fun N ↦ 1 - a N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha0
    have hdepth : Tendsto (fun N ↦ a N * (⌊1 / a N⌋ : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun N ↦ ?_) (fun N ↦ ?_)
      · have hb := (div_lt_iff₀ (ha N)).1 (Int.lt_floor_add_one (1 / a N))
        linarith only [hb]
      · have hb := (le_div_iff₀ (ha N)).1 (Int.floor_le (1 / a N))
        simpa only [mul_comm] using hb
    convert hdepth using 1
    ext N
    push_cast
    dsimp [a]
    ring

end IntermittentField.Setting
