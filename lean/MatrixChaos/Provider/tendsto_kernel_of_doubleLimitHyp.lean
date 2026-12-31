module

public import MatrixChaos.Frozen.Defs.DoubleLimitHyp
import MatrixChaos.Tree.Kernel.Data

/-! Proof of `MatrixChaos.tendsto_kernel_of_doubleLimitHyp`.

Lemma 6.1(i), (e.tree.limit.kernel) (`sections/06-pf-brownian.tex:69`): below `λ_ij` the argument of
`k` tends to `0`; above `λ_ij` it tends to infinity whenever the indicator does not vanish. The
boundedness of `k`, part of the statement, is not needed. -/

public section

open Filter Topology Real

namespace MatrixChaos.Provider

theorem tendsto_kernel_of_doubleLimitHyp {d m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hkc : Continuous k) (hkb : ∃ C, ∀ z, |k z| ≤ C)
    (hk0 : Tendsto k (Bornology.cobounded _) (𝓝 0)) (i j : Fin m) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτij : τ ≠ lam₂ i j) :
    Tendsto (fun γ => (if τ < γ * min (u γ i) (u γ j) then (1 : ℝ) else 0)
        * k (Real.exp (τ / γ) • (x γ i - x γ j)))
      (𝓝[>] 0) (𝓝 ((if τ < lam₂ i j then (1 : ℝ) else 0) * k 0)) := by
  -- boundedness is implied by continuity and the limit at infinity
  obtain ⟨-, -⟩ := hkb
  set D : ℝ → ℝ := fun γ =>
    max (max ‖x γ i - x γ j‖ (exp (-u γ i))) (exp (-u γ j)) with hD
  have hlim : Tendsto (fun γ => γ * posLog (1 / D γ)) (𝓝[>] 0) (𝓝 (lam₂ i j)) := (h.2 i j).2
  have hDpos : ∀ γ, 0 < D γ := fun γ => (exp_pos _).trans_le (le_max_right _ _)
  have hxD : ∀ γ, ‖x γ i - x γ j‖ ≤ D γ := fun γ => (le_max_left _ _).trans (le_max_left _ _)
  have hpos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ := self_mem_nhdsWithin
  have hnorm : ∀ γ, ‖exp (τ / γ) • (x γ i - x γ j)‖ = exp (τ / γ) * ‖x γ i - x γ j‖ :=
    fun γ => by rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  have hdiv : ∀ ε : ℝ, 0 < ε → Tendsto (fun γ : ℝ => ε / γ) (𝓝[>] 0) atTop := fun ε hε => by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hε
  rcases hτij.lt_or_gt with hlt | hgt
  · obtain ⟨ε, hε, hlam⟩ : ∃ ε > 0, lam₂ i j = τ + 2 * ε :=
      ⟨(lam₂ i j - τ) / 2, by linarith, by ring⟩
    have htree := Tree.isTreeData_of_doubleLimit hu h i j i
    have hi : τ < lam i := hlt.trans_le (htree.2.2.2.1.trans (min_le_left _ _))
    have hj : τ < lam j := hlt.trans_le (htree.2.2.2.1.trans (min_le_right _ _))
    have hind : ∀ᶠ γ in 𝓝[>] (0 : ℝ), τ < γ * min (u γ i) (u γ j) := by
      filter_upwards [hpos, (h.1 i).2.eventually_const_lt hi,
        (h.1 j).2.eventually_const_lt hj] with γ hγ h1 h2
      rw [mul_min_of_nonneg _ _ hγ.le]
      exact lt_min h1 h2
    have harg : Tendsto (fun γ => exp (τ / γ) • (x γ i - x γ j)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_exp_neg_atTop_nhds_zero.comp (hdiv ε hε))
      filter_upwards [hpos, hlim.eventually_const_lt (show τ + ε < lam₂ i j by linarith)]
        with γ hγ h1
      have h2 : (τ + ε) / γ < posLog (1 / D γ) := by
        rwa [div_lt_iff₀' hγ]
      have h3 : (τ + ε) / γ < log (1 / D γ) := by
        rw [posLog_apply, lt_max_iff] at h2
        exact h2.resolve_left (div_nonneg (by linarith) hγ.le).not_gt
      rw [one_div, log_inv, lt_neg, log_lt_iff_lt_exp (hDpos γ)] at h3
      rw [hnorm]
      refine (mul_le_mul_of_nonneg_left ((hxD γ).trans h3.le) (exp_pos _).le).trans_eq ?_
      rw [Function.comp_apply, ← exp_add]
      ring_nf
    rw [ite_eq_left hlt, one_mul]
    refine ((hkc.tendsto 0).comp harg).congr' ?_
    filter_upwards [hind] with γ hγ
    rw [ite_eq_left hγ, one_mul, Function.comp_apply]
  · obtain ⟨ε, hε, hτε⟩ : ∃ ε > 0, τ = lam₂ i j + 2 * ε :=
      ⟨(τ - lam₂ i j) / 2, by linarith, by ring⟩
    rw [ite_eq_right hgt.not_gt, zero_mul, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm.eventually_iff).1
      (Metric.tendsto_nhds.1 hk0 δ hδ)
    filter_upwards [hpos, hlim.eventually_lt_const (show lam₂ i j < τ - ε by linarith),
      (tendsto_exp_atTop.comp (hdiv ε hε)).eventually_ge_atTop R] with γ hγ h1 hRγ
    split_ifs with hind
    swap
    · simpa using hδ
    rw [one_mul]
    refine hR (hRγ.trans ?_)
    have h2 : log (1 / D γ) < (τ - ε) / γ := by
      refine (le_max_right 0 _).trans_lt ?_
      rwa [← posLog_apply, lt_div_iff₀' hγ]
    rw [one_div, log_inv, neg_lt, lt_log_iff_exp_lt (hDpos γ)] at h2
    have hsmall : ∀ v, τ < γ * v → exp (-v) < D γ := fun v hv => by
      refine lt_trans (exp_lt_exp.2 ?_) h2
      rw [neg_lt_neg_iff, div_lt_iff₀' hγ]
      linarith
    have h3 : D γ ≤ ‖x γ i - x γ j‖ := by
      have hi := hsmall _ (hind.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hγ.le))
      have hj := hsmall _ (hind.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hγ.le))
      by_contra hc
      exact lt_irrefl (D γ) (max_lt (max_lt (not_le.1 hc) hi) hj)
    change exp (ε / γ) ≤ ‖exp (τ / γ) • (x γ i - x γ j)‖
    rw [hnorm]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (h2.le.trans h3) (exp_pos _).le)
    rw [← exp_add]
    ring_nf

end MatrixChaos.Provider
