module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
import IntermittentField.Genealogy.Split.Main.Scales
public import MatrixChaos.Frozen.Defs.IsTreeData
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Heights.PairScale
import IntermittentField.Heights.Profile

/-! # The limits of the pair heights form a marked tree (`06:40`, `01-statements.tex:293`)

`IsTreeData (λ_ii) (λ_ij)` for limits `λ_ij` of `H_m(l_ij)`, from `e.gen.pairs`: `l_ij ≥ max {n_i, n_j}`,
`l_ik ≤ max {l_ij, l_jk} + 1`, the monotonicity and Lipschitz bound of the height, and `γ → 0`. -/

public section

open Filter Topology Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

theorem gncells_isTreeData {k : ℕ} {cstar : ℝ} (hc : 0 < cstar) {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {ν : ℕ → ℝ} {m : ℕ → ℤ} {n : ℕ → Fin k → ℤ} {r : ℕ → Fin k → Vec d}
    (hn : ∀ N i, n N i ≤ m N - 2) {lam : Fin k → Fin k → ℝ}
    (hlim : ∀ i j, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))) :
    MatrixChaos.IsTreeData (fun i ↦ lam i i) lam := by
  have hle : ∀ N i j, pairScale (m N) (r N i) (r N j) (n N i) (n N j) ≤ m N - 2 :=
    fun N i j ↦ min_le_left _ _
  have hself : ∀ i, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N i)) atTop (𝓝 (lam i i)) :=
    fun i ↦ by simpa only [gnsplit_pairScale_self _ _ (hn _ i)] using hlim i i
  intro i j l
  refine ⟨rfl, ge_of_tendsto' (hlim i j) fun N ↦ gnsplit_height_nonneg (hγ N) hc (hle N i j),
    tendsto_nhds_unique (hlim i j) ?_, le_min ?_ ?_, ?_⟩
  · simpa only [gnsplit_pairScale_comm (m _) (r _ i)] using hlim j i
  · refine le_of_tendsto_of_tendsto' (hlim i j) (hself i) fun N ↦ ?_
    have := (height_sub_mem (ν := ν N) (hγ N) hc
      ((le_max_left _ _).trans (gndesc_le_pairScale (m N) (r N i) (r N j) (hn N i) (hn N j)))
      (hle N i j)).1
    linarith
  · refine le_of_tendsto_of_tendsto' (hlim i j) (hself j) fun N ↦ ?_
    have := (height_sub_mem (ν := ν N) (hγ N) hc
      ((le_max_right _ _).trans (gndesc_le_pairScale (m N) (r N i) (r N j) (hn N i) (hn N j)))
      (hle N i j)).1
    linarith
  · have hg : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
        (pairScale (m N) (r N i) (r N l) (n N i) (n N l)) + γ N * Real.log 3) atTop
        (𝓝 (lam i l + 0 * Real.log 3)) := (hlim i l).add (hγ0.mul_const _)
    rw [zero_mul, add_zero] at hg
    refine le_of_tendsto_of_tendsto' ((hlim i j).min (hlim j l)) hg fun N ↦ ?_
    set a := pairScale (m N) (r N i) (r N j) (n N i) (n N j)
    set b := pairScale (m N) (r N j) (r N l) (n N j) (n N l)
    set c := pairScale (m N) (r N i) (r N l) (n N i) (n N l)
    have hc3 : c ≤ max a b + 1 := pairScale_le_max_add_one _ _ _ _ _ _ _
    have hcm : c ≤ m N - 2 := hle N i l
    have hamax : max a b ≤ m N - 2 := max_le (hle N i j) (hle N j l)
    have h1 := height_sub_mem (ν := ν N) (hγ N) hc (l := max a b) (l' := min (m N - 2) (max a b + 1))
      (by omega) (min_le_left _ _)
    have h2 := height_sub_mem (ν := ν N) (hγ N) hc (l := c) (l' := min (m N - 2) (max a b + 1))
      (by omega) (min_le_left _ _)
    have h3 : height (ν N) (γ N) cstar (m N) (max a b) ≥
        min (height (ν N) (γ N) cstar (m N) a) (height (ν N) (γ N) cstar (m N) b) := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact min_le_right _ _
      · rw [max_eq_left h]; exact min_le_left _ _
    have h4 : ((min (m N - 2) (max a b + 1) : ℤ) : ℝ) - (max a b : ℤ) ≤ 1 := by
      have : min (m N - 2) (max a b + 1) - max a b ≤ 1 := by omega
      exact_mod_cast this
    have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hγ N).le hlog)
    show min _ _ ≤ _
    nlinarith [h1.1, h1.2, h2.1, h2.2]

end IntermittentField
