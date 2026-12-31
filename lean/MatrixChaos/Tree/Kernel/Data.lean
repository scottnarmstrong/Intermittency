module

public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.DoubleLimitHyp

/-! # Tree data of a double limit

Lemma 6.1(i), first assertion (`sections/06-pf-brownian.tex:69`): with
`d_ij = |x_i - x_j| ∨ e^{-u_i} ∨ e^{-u_j}` one has `d_ii = e^{-u_i}`, `d_ij = d_ji ≥ e^{-u_i}` and
`d_ik ≤ 2 (d_ij ∨ d_jk)`; the relations (e.tree.data) follow in the limit `γ → 0`. -/

public section

open Filter Topology Real

namespace MatrixChaos.Tree

theorem isTreeData_of_doubleLimit {d m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) :
    IsTreeData lam lam₂ := by
  intro i j k
  set D : ℝ → Fin m → Fin m → ℝ := fun γ a b =>
    max (max ‖x γ a - x γ b‖ (exp (-u γ a))) (exp (-u γ b)) with hD
  have hlim : ∀ a b, Tendsto (fun γ => γ * posLog (1 / D γ a b)) (𝓝[>] 0) (𝓝 (lam₂ a b)) :=
    fun a b => (h.2 a b).2
  have hsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hsymm : ∀ γ a b, D γ a b = D γ b a := fun γ a b => by
    simp only [hD, norm_sub_rev (x γ a), max_right_comm]
  have hleft : ∀ γ a b, exp (-u γ a) ≤ D γ a b := fun γ a b =>
    (le_max_right _ _).trans (le_max_left _ _)
  have hpos : ∀ γ a b, 0 < D γ a b := fun γ a b => (exp_pos _).trans_le (hleft γ a b)
  have hexp : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ a, posLog (1 / exp (-u γ a)) = u γ a := by
    intro γ hγ a
    rw [exp_neg, one_div, inv_inv, posLog_eq_log, log_exp]
    rw [abs_exp]
    exact one_le_exp (hu γ hγ a)
  have hbound : ∀ a b, lam₂ a b ≤ lam a := by
    intro a b
    refine le_of_tendsto_of_tendsto (hlim a b) (h.1 a).2 ?_
    filter_upwards [hsmall] with γ hγ
    refine mul_le_mul_of_nonneg_left ?_ hγ.1.le
    refine (posLog_le_posLog (neg_one_lt_zero.le.trans (one_div_nonneg.2 (hpos γ a b).le))
      ?_).trans_eq (hexp γ hγ a)
    exact one_div_le_one_div_of_le (exp_pos _) (hleft γ a b)
  have hsymm₂ : ∀ a b, lam₂ a b = lam₂ b a := fun a b =>
    tendsto_nhds_unique (hlim a b) (by simpa only [hsymm _ b a] using hlim b a)
  refine ⟨?_, (h.2 i j).1, hsymm₂ i j,
    le_min (hbound i j) (hsymm₂ i j ▸ hbound j i), ?_⟩
  · refine tendsto_nhds_unique (hlim i i) ((h.1 i).2.congr' ?_)
    filter_upwards [hsmall] with γ hγ
    have hDii : D γ i i = exp (-u γ i) := by
      simp [hD, (exp_pos _).le]
    rw [hDii, hexp γ hγ]
  · have htri : ∀ γ, D γ i k ≤ 2 * max (D γ i j) (D γ j k) := by
      intro γ
      have h1 : ‖x γ i - x γ j‖ ≤ D γ i j := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : ‖x γ j - x γ k‖ ≤ D γ j k := (le_max_left _ _).trans (le_max_left _ _)
      have h3 := le_max_left (D γ i j) (D γ j k)
      have h4 := le_max_right (D γ i j) (D γ j k)
      have h5 := (hpos γ i j).le.trans h3
      refine max_le (max_le ?_ ?_) ?_
      · linarith [norm_sub_le_norm_sub_add_norm_sub (x γ i) (x γ j) (x γ k)]
      · linarith [hleft γ i j]
      · have : exp (-u γ k) ≤ D γ j k := le_max_right _ _
        linarith
    have hhalf : ∀ a b : ℝ, 0 < a → a ≤ 2 * b → posLog (1 / b) - log 2 ≤ posLog (1 / a) := by
      intro a b ha hab
      have hb : 0 < b := by linarith
      have h1 : posLog (1 / b) ≤ posLog 2 + posLog (1 / (2 * b)) := by
        have := posLog_mul (x := 2) (y := 1 / (2 * b))
        rwa [show 2 * (1 / (2 * b)) = 1 / b by field_simp] at this
      have h2 : posLog (1 / (2 * b)) ≤ posLog (1 / a) :=
        posLog_le_posLog (neg_one_lt_zero.le.trans (one_div_nonneg.2 (by linarith)))
          (one_div_le_one_div_of_le ha hab)
      have h3 : posLog 2 = log 2 := posLog_eq_log (by norm_num)
      linarith
    have hγ0 : Tendsto (fun γ : ℝ => γ * log 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const (log 2)
    have hmin := ((hlim i j).min (hlim j k)).sub hγ0
    rw [sub_zero] at hmin
    refine le_of_tendsto_of_tendsto hmin (hlim i k) ?_
    filter_upwards [hsmall] with γ hγ
    rw [← mul_min_of_nonneg _ _ hγ.1.le, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hγ.1.le
    refine le_trans (sub_le_sub_right ?_ _) (hhalf _ _ (hpos γ i k) (htri γ))
    rcases le_total (D γ i j) (D γ j k) with hc | hc
    · rw [max_eq_right hc]
      exact min_le_right _ _
    · rw [max_eq_left hc]
      exact min_le_left _ _

end MatrixChaos.Tree
