module

public import QuenchedIntermittency.Common.Rates.LogRateMul

/-!
# From rational orders to all real orders (`06-zero.tex:24`)

If the lower log rate of `x_r` is at least `ξ_r` for rational `r ∈ [2, p_♭]`, `x_r^{p/r} ≤ x_p` for `r ≤ p`
(monotonicity of power means) and `r ↦ (p/r) ξ_r` is continuous at `p`, then the lower log rate of `x_p` is at least `ξ_p`
for every real `p ∈ [2, p_♭]`.
-/

public section

open Filter Topology

namespace QuenchedIntermittency.Zero

theorem qizero_liminf_real {x : ℝ → ℕ → ENNReal} {ξf : ℝ → ℝ} {pf : ℝ}
    (hQ : ∀ r : ℚ, 2 ≤ (r : ℝ) → (r : ℝ) ≤ pf → (ξf r : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (x r k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop)
    (hJ : ∀ r p : ℝ, 0 < r → r ≤ p → ∀ k, x r k ^ (p / r) ≤ x p k)
    (hC : ∀ p : ℝ, 2 < p → p ≤ pf → ContinuousAt (fun r ↦ p / r * ξf r) p)
    {p : ℝ} (h2 : 2 ≤ p) (hp : p ≤ pf) :
    (ξf p : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (x p k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  rcases h2.eq_or_lt with rfl | hlt
  · simpa using hQ 2 (by norm_num) (by simpa using hp)
  by_contra hcon
  obtain ⟨w, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hcon)
  have hev : ∀ᶠ r in 𝓝 p, w < p / r * ξf r := by
    refine (hC p hlt hp).eventually (lt_mem_nhds ?_)
    show w < p / p * ξf p
    rw [div_self (by linarith : p ≠ 0), one_mul]
    exact_mod_cast hw2
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (p - δ) 2 < p from max_lt (by linarith) hlt)
  have hr0 : (2 : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr1
  have hrp : |(r : ℝ) - p| < δ := by
    rw [abs_sub_lt_iff]; constructor <;> linarith [(le_max_left (p - δ) 2).trans_lt hr1]
  have h := Common.qicommon_liminf_logRate_ge_of_rpow (x := x p) (y := x r) (a := ξf r)
    (t := p / r) (div_pos (by linarith) (by linarith))
    (Eventually.of_forall fun k ↦ hJ r p (by linarith) hr2.le k) (hQ r hr0.le (by linarith))
  have hw := hδ' (y := r) (by simpa [Real.dist_eq] using hrp)
  have hw' : ((w : ℝ) : EReal) < ((p / r * ξf r : ℝ) : EReal) := by exact_mod_cast hw
  exact absurd (hw1.trans_le (hw'.le.trans h)) (lt_irrefl _)

end QuenchedIntermittency.Zero
