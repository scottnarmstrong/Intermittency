module

public import MatrixChaos.Frozen.Defs.CrossDoubleLimitHyp
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MatrixChaos.Composition.TreeData.Cross
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The covariance density of the cross drivers and its limit

`sections/07-pf-composition.tex:75-77` (Theorem 3.6(iv)). With `γ(r) = γ / (1 + ρ e^{2γr})` and the
clock `τ(u) = ∫_0^u γ(r) dr` (`crossClock`), the drivers `B^γ_i(s)` of the `τ` clock have the
covariance density `Σ^γ_ij(s) = 𝖪(e^u (x_i - x_j))` if `s = τ(u)` with `u < u_i ∧ u_j`, and `0`
otherwise (`crossKernel`). Under `CrossDoubleLimitHyp`, `Σ^γ_ij(s) → 1_{s < λ_ij} 𝖪(0)` for
`s ≠ λ_ij` (`tendsto_crossKernel`); `𝖪` is any continuous function tending to `0` at infinity.
-/

public section

open Filter Topology Real

namespace MatrixChaos

variable {d : ℕ}

/-- The clock `τ(u) = ∫_0^u γ / (1 + ρ e^{2γr}) dr` of the crossover intensity (Theorem 3.6(iv)). -/
@[expose] noncomputable def crossClock (γ ρ u : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..u, γ / (1 + ρ * Real.exp (2 * γ * r))

open Classical in
/-- The covariance density `Σ^γ_ij(s)` of the drivers in the `τ` clock (`07:75`):
`k(e^u (x - y))` if `s = τ(u)` for some `0 ≤ u < a ∧ b`, and `0` otherwise. -/
@[expose] noncomputable def crossKernel (k : EuclideanSpace ℝ (Fin d) → ℝ) (γ ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (a b s : ℝ) : ℝ :=
  if h : ∃ u, 0 ≤ u ∧ u < min a b ∧ crossClock γ ρ u = s then k (Real.exp h.choose • (x - y))
  else 0

private theorem continuous_crossClock {γ ρ : ℝ} (hρ : 0 ≤ ρ) :
    Continuous (crossClock γ ρ) := by
  have hpos : ∀ r : ℝ, 0 < 1 + ρ * exp (2 * γ * r) := fun r => by positivity
  have hcont : Continuous fun r : ℝ => γ / (1 + ρ * exp (2 * γ * r)) :=
    continuous_const.div (by fun_prop) fun r => (hpos r).ne'
  exact intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable _ _) 0

/-- Points at which the clock differs by `δ` are at least `δ / γ` apart. -/
private theorem crossClock_gap {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) {w ℓ δ : ℝ} (hδ : 0 < δ)
    (h : crossClock γ ρ w + δ ≤ crossClock γ ρ ℓ) : w + δ / γ ≤ ℓ := by
  have hwℓ : w ≤ ℓ := by
    by_contra hc
    have := (treeData_tau_sub_mem hγ hρ (not_le.1 hc).le).1
    unfold crossClock at h
    linarith
  have h1 := (treeData_tau_sub_mem hγ hρ hwℓ).2
  unfold crossClock at h
  have : δ / γ ≤ ℓ - w := by rw [div_le_iff₀ hγ]; linarith
  linarith

private theorem exp_neg_posLog {D : ℝ} (hD : 0 < D) : exp (-posLog (1 / D)) = min 1 D := by
  rcases le_total 1 D with h | h
  · rw [posLog_apply, one_div, log_inv, max_eq_left (by linarith [log_nonneg h]), neg_zero,
      exp_zero, min_eq_left h]
  · rw [posLog_apply, one_div, log_inv, max_eq_right (by linarith [log_nonpos hD.le h]),
      neg_neg, exp_log hD, min_eq_right h]

variable {x y : EuclideanSpace ℝ (Fin d)} {a b : ℝ}

/-- Below `λ_ij`: the argument of `k` is `O(e^{-ε/γ})`. -/
private theorem crossKernel_near (k : EuclideanSpace ℝ (Fin d) → ℝ) {γ ρ : ℝ} (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε)
    (h : s + ε ≤ crossClock γ ρ (posLog (1 / max (max ‖x - y‖ (exp (-a))) (exp (-b))))) :
    ∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ exp (-(ε / γ)) ∧ crossKernel k γ ρ x y a b s = k z := by
  set D := max (max ‖x - y‖ (exp (-a))) (exp (-b)) with hD
  have hDpos : 0 < D := (exp_pos _).trans_le (le_max_right _ _)
  have hℓa : posLog (1 / D) ≤ a := treeData_ell_le x y ha b
  have hℓb : posLog (1 / D) ≤ b := by
    have := treeData_ell_le y x hb a
    rwa [← treeData_ell_comm] at this
  have hex : ∃ w, 0 ≤ w ∧ w < min a b ∧ crossClock γ ρ w = s := by
    obtain ⟨w, hw, hws⟩ := intermediate_value_Icc (posLog_nonneg : 0 ≤ posLog (1 / D))
      (continuous_crossClock hρ).continuousOn
      (show s ∈ Set.Icc (crossClock γ ρ 0) (crossClock γ ρ (posLog (1 / D))) from
        ⟨by simpa [crossClock] using hs, by linarith⟩)
    refine ⟨w, hw.1, lt_min ((lt_of_le_of_ne hw.2 ?_).trans_le hℓa)
      ((lt_of_le_of_ne hw.2 ?_).trans_le hℓb), hws⟩ <;>
    · rintro rfl
      linarith
  obtain ⟨hw0, -, hws⟩ := hex.choose_spec
  refine ⟨exp hex.choose • (x - y), ?_, by simp only [crossKernel, hex, ↓reduceDIte]⟩
  have hgap := crossClock_gap hγ hρ hε (w := hex.choose) (ℓ := posLog (1 / D))
    (by rw [hws]; linarith)
  have hℓpos : 0 < posLog (1 / D) := by
    have : 0 < ε / γ := by positivity
    linarith
  have hD1 : D < 1 := by
    by_contra hc
    have := exp_neg_posLog hDpos
    rw [min_eq_left (not_lt.1 hc)] at this
    have := exp_lt_exp.2 (neg_neg_of_pos hℓpos)
    rw [exp_zero] at this
    linarith
  rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  have hxD : ‖x - y‖ ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have h3 : exp (-posLog (1 / D)) = D := by rw [exp_neg_posLog hDpos, min_eq_right hD1.le]
  calc exp hex.choose * ‖x - y‖ ≤ exp hex.choose * exp (-posLog (1 / D)) :=
        mul_le_mul_of_nonneg_left (hxD.trans_eq h3.symm) (exp_pos _).le
    _ ≤ exp (-(ε / γ)) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)

/-- Above `λ_ij`: either `Σ = 0`, or the argument of `k` is at least `e^{ε/γ}`. -/
private theorem crossKernel_far (k : EuclideanSpace ℝ (Fin d) → ℝ) {γ ρ : ℝ} (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) {s ε : ℝ} (hε : 0 < ε)
    (h : crossClock γ ρ (posLog (1 / max (max ‖x - y‖ (exp (-a))) (exp (-b)))) + ε ≤ s) :
    crossKernel k γ ρ x y a b s = 0 ∨
      ∃ z : EuclideanSpace ℝ (Fin d), exp (ε / γ) ≤ ‖z‖ ∧ crossKernel k γ ρ x y a b s = k z := by
  by_cases hex : ∃ w, 0 ≤ w ∧ w < min a b ∧ crossClock γ ρ w = s
  swap
  · exact Or.inl (by simp only [crossKernel, hex, ↓reduceDIte])
  right
  set D := max (max ‖x - y‖ (exp (-a))) (exp (-b)) with hD
  have hDpos : 0 < D := (exp_pos _).trans_le (le_max_right _ _)
  obtain ⟨hw0, hwu, hws⟩ := hex.choose_spec
  refine ⟨exp hex.choose • (x - y), ?_, by simp only [crossKernel, hex, ↓reduceDIte]⟩
  have hgap : posLog (1 / D) + ε / γ ≤ hex.choose := by
    have : ∀ {ℓ w : ℝ}, crossClock γ ρ ℓ + ε ≤ crossClock γ ρ w → ℓ + ε / γ ≤ w := by
      intro ℓ w hlw
      have hℓw : ℓ ≤ w := by
        by_contra hc
        have := (treeData_tau_sub_mem hγ hρ (not_le.1 hc).le).1
        unfold crossClock at hlw
        linarith
      have h1 := (treeData_tau_sub_mem hγ hρ hℓw).2
      unfold crossClock at hlw
      have : ε / γ ≤ w - ℓ := by rw [div_le_iff₀ hγ]; linarith
      linarith
    exact this (by rw [hws]; exact h)
  have hℓw : posLog (1 / D) < min a b := by
    have : 0 < ε / γ := by positivity
    exact lt_of_lt_of_le (by linarith) hgap |>.trans hwu
  have hnum : exp (-posLog (1 / D)) ≤ ‖x - y‖ := by
    by_contra hc
    have hmin : exp (-posLog (1 / D)) ≤ D := by
      rw [exp_neg_posLog hDpos]; exact min_le_right _ _
    have hia : exp (-a) < D :=
      lt_of_lt_of_le (exp_lt_exp.2 (neg_lt_neg ((hℓw.trans_le (min_le_left _ _))))) hmin
    have hib : exp (-b) < D :=
      lt_of_lt_of_le (exp_lt_exp.2 (neg_lt_neg ((hℓw.trans_le (min_le_right _ _))))) hmin
    exact lt_irrefl D (max_lt (max_lt (lt_of_lt_of_le (not_le.1 hc) hmin) hia) hib)
  rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  calc exp (ε / γ) ≤ exp hex.choose * exp (-posLog (1 / D)) := by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    _ ≤ exp hex.choose * ‖x - y‖ := mul_le_mul_of_nonneg_left hnum (exp_pos _).le

/-- **The kernel limit of Theorem 3.6(iv)** (`07:77`): under `CrossDoubleLimitHyp`, for `s ≥ 0`,
`s ≠ λ_ij`, `Σ^γ_ij(s) → 1_{s < λ_ij} 𝖪(0)` as `γ → 0`. -/
theorem tendsto_crossKernel {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin m → ℝ}
    (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {ρ : ℝ → ℝ}
    (hρ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ρ γ) {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ}
    (h : CrossDoubleLimitHyp x u ρ lam lam₂) {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hkc : Continuous k) (hk0 : Tendsto k (Bornology.cobounded _) (𝓝 0)) (i j : Fin m) {s : ℝ}
    (hs : 0 ≤ s) (hsij : s ≠ lam₂ i j) :
    Tendsto (fun γ => crossKernel k γ (ρ γ) (x γ i) (x γ j) (u γ i) (u γ j) s) (𝓝[>] 0)
      (𝓝 ((if s < lam₂ i j then (1 : ℝ) else 0) * k 0)) := by
  have hlim : Tendsto (fun γ => crossClock γ (ρ γ) (posLog (1 /
      max (max ‖x γ i - x γ j‖ (exp (-u γ i))) (exp (-u γ j))))) (𝓝[>] 0) (𝓝 (lam₂ i j)) :=
    (h.2 i j).2
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  have hdiv : ∀ ε : ℝ, 0 < ε → Tendsto (fun γ : ℝ => ε / γ) (𝓝[>] 0) atTop := fun ε hε => by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hε
  rcases hsij.lt_or_gt with hlt | hgt
  · obtain ⟨ε, hε, hlam⟩ : ∃ ε > 0, lam₂ i j = s + 2 * ε :=
      ⟨(lam₂ i j - s) / 2, by linarith, by ring⟩
    rw [ite_eq_left hlt, one_mul, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨η, hη, hηk⟩ := Metric.continuous_iff.1 hkc 0 δ hδ
    filter_upwards [hJ, hlim.eventually_const_lt (show s + ε < lam₂ i j by linarith),
      (tendsto_exp_neg_atTop_nhds_zero.comp (hdiv ε hε)).eventually (gt_mem_nhds hη)]
      with γ hγ h1 h2
    obtain ⟨z, hz, hkz⟩ := crossKernel_near k hγ.1 (hρ γ hγ) (hu γ hγ i) (hu γ hγ j) hs hε
      (x := x γ i) (y := x γ j) (by linarith)
    rw [hkz]
    exact hηk z (by rw [dist_zero_right]; exact hz.trans_lt h2)
  · obtain ⟨ε, hε, hlam⟩ : ∃ ε > 0, s = lam₂ i j + 2 * ε :=
      ⟨(s - lam₂ i j) / 2, by linarith, by ring⟩
    rw [ite_eq_right hgt.not_gt, zero_mul, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm.eventually_iff).1
      (Metric.tendsto_nhds.1 hk0 δ hδ)
    filter_upwards [hJ, hlim.eventually_lt_const (show lam₂ i j < s - ε by linarith),
      (tendsto_exp_atTop.comp (hdiv ε hε)).eventually_ge_atTop R] with γ hγ h1 hRγ
    rcases crossKernel_far k hγ.1 (hρ γ hγ) hε (x := x γ i) (y := x γ j) (a := u γ i)
      (b := u γ j) (s := s) (by linarith) with h0 | ⟨z, hz, hkz⟩
    · simpa [h0] using hδ
    · rw [hkz]
      exact hR (hRγ.trans hz)

end MatrixChaos
