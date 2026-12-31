module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Frozen.Defs.profile
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Heights.Profile
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-! # The starting scale `m₀` (Step 3 of Lemma 9.2, 06:76-81)

`gnsplitM0 n_* m j₁ h` is the integer `m₀` of Theorem 4.4(2) (01:557): the smallest integer
`m₀ ≥ n_* + 2 + (j₁ - 1) h` with `m - m₀ ∈ h ℤ` if it is at most `m`, and `m` otherwise. If
`(m - 2 - l_+)/h → ∞`, then eventually `n_* + 2 + (j₁ - 1) h ≤ m₀ < n_* + 2 + j₁ h` and `m₀ < m`.
`gnsplit_start` is (e.gen.start): `log (S_m/S_{m₀}) → λ_*` and `H_{m₀}(l_ij) → λ_ij - λ_*`. -/

public section

open Filter Topology Homogenization

namespace IntermittentField

/-- The integer `m₀` of Theorem 4.4(2): `n_*` is the ambient scale, `m` the outer scale, `j₁` the
number of blocks and `h` the block length. -/
@[expose] def gnsplitM0 (nst m j₁ h : ℤ) : ℤ :=
  if nst + 2 + (j₁ - 1) * h ≤ m then m - h * ((m - (nst + 2 + (j₁ - 1) * h)) / h) else m

/-- `m₀ ≤ m`. -/
theorem gnsplitM0_le {nst m j₁ h : ℤ} (hh : 0 < h) : gnsplitM0 nst m j₁ h ≤ m := by
  unfold gnsplitM0
  split_ifs with hm
  · have := Int.ediv_nonneg (by omega : 0 ≤ m - (nst + 2 + (j₁ - 1) * h)) hh.le
    nlinarith
  · exact le_rfl

/-- If `n_* + 2 + (j₁ - 1) h ≤ m`, then `m₀` lies in `[n_* + 2 + (j₁ - 1) h, n_* + 2 + j₁ h)` and
`m - m₀ ∈ h ℤ`. -/
theorem gnsplitM0_spec {nst m j₁ h : ℤ} (hh : 0 < h) (hm : nst + 2 + (j₁ - 1) * h ≤ m) :
    nst + 2 + (j₁ - 1) * h ≤ gnsplitM0 nst m j₁ h ∧ gnsplitM0 nst m j₁ h < nst + 2 + j₁ * h ∧
      h ∣ m - gnsplitM0 nst m j₁ h := by
  have h1 := Int.emod_add_mul_ediv (m - (nst + 2 + (j₁ - 1) * h)) h
  have h2 := Int.emod_nonneg (m - (nst + 2 + (j₁ - 1) * h)) hh.ne'
  have h3 := Int.emod_lt_of_pos (m - (nst + 2 + (j₁ - 1) * h)) hh
  simp only [gnsplitM0, hm, ↓reduceIte]
  exact ⟨by nlinarith, by nlinarith, ⟨(m - (nst + 2 + (j₁ - 1) * h)) / h, by ring⟩⟩


/-- The pair scales with respect to the outer scale `m₀ ≤ m` are those with respect to `m`, if they are
smaller than `m₀ - 2` (06:81: "their pair scales with respect to the outer scale `m₀` are the `l_ij`"). -/
theorem gnsplit_pairScale_of_lt {d : ℕ} {m m' ni nj : ℤ} (hm : m' ≤ m) (x y : Vec d)
    (h : pairScale m x y ni nj < m' - 2) : pairScale m' x y ni nj = pairScale m x y ni nj := by
  unfold pairScale at h ⊢
  omega

/-- (e.gen.start) (06:81). Let `l_+ + 2 ≤ m₀ ≤ m` with `(m₀ - 2 - l_+)/h` bounded, `γ h → 0`, and
`H_m(l_+) → λ_*`. Then `log (S_m/S_{m₀}) → λ_*`, and `H_{m₀}(l) → λ - λ_*` whenever `l ≤ l_+` and
`H_m(l) → λ`. If `m₀ = m`, then `λ_* = 0`. -/
theorem gnsplit_start {ν γ : ℕ → ℝ} {cstar : ℝ} (hγ : ∀ N, 0 < γ N) (hc : 0 < cstar)
    {m lp m₀ h : ℕ → ℤ} (hγh : Tendsto (fun N ↦ γ N * (h N : ℝ)) atTop (𝓝 0))
    (hlp : ∀ N, lp N + 2 ≤ m₀ N) (hm₀ : ∀ N, m₀ N ≤ m N)
    (hbd : ∃ C : ℝ, ∀ᶠ N in atTop, ((m₀ N - 2 - lp N : ℤ) : ℝ) ≤ C * h N) {lstar : ℝ}
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (lp N)) atTop (𝓝 lstar)) :
    Tendsto (fun N ↦ Real.log (profile (ν N) (γ N) cstar (m N) / profile (ν N) (γ N) cstar (m₀ N)))
      atTop (𝓝 lstar) ∧
    (∀ (l : ℕ → ℤ) (lam : ℝ), (∀ N, l N ≤ lp N) →
      Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (l N)) atTop (𝓝 lam) →
      Tendsto (fun N ↦ height (ν N) (γ N) cstar (m₀ N) (l N)) atTop (𝓝 (lam - lstar))) ∧
    ((∀ N, m₀ N = m N) → lstar = 0) := by
  obtain ⟨C, hC⟩ := hbd
  have hS : ∀ N, Real.log (profile (ν N) (γ N) cstar (m N) / profile (ν N) (γ N) cstar (m₀ N)) =
      height (ν N) (γ N) cstar (m N) (m₀ N - 2) := fun N ↦ by
    rw [height_eq_log_profile_div _ (hγ N) hc (by have := hm₀ N; omega)]
    simp
  have hmain : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (m₀ N - 2)) atTop (𝓝 lstar) := by
    have hz : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (lp N) -
        height (ν N) (γ N) cstar (m N) (m₀ N - 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N ↦
        (height_sub_mem (hγ N) hc (by have := hlp N; omega) (by have := hm₀ N; omega)).1) ?_
        (by simpa using hγh.mul_const (C * Real.log 3))
      filter_upwards [hC] with N hN
      refine (height_sub_mem (hγ N) hc (by have := hlp N; omega) (by have := hm₀ N; omega)).2.trans ?_
      have h6 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have : ((m₀ N - 2 : ℤ) : ℝ) - lp N ≤ C * h N := by push_cast at hN ⊢; linarith
      calc _ ≤ γ N * (C * h N) * Real.log 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (hγ N).le) h6
        _ = _ := by ring
    simpa using hlim.sub hz
  refine ⟨by simpa only [hS] using hmain, fun l lam hl hlam ↦ ?_, fun hmm ↦ ?_⟩
  · refine (hlam.sub hmain).congr fun N ↦ ?_
    rw [gndesc_height_eq_sub (hγ N) hc (by have := hl N; have := hlp N; omega) (hm₀ N), ← hS]
  · refine tendsto_nhds_unique hmain ?_
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun N ↦ ?_
    rw [← hS]
    simp [hmm N]

end IntermittentField
