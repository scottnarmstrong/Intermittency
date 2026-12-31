module

public import MatrixChaos.Frozen.Defs.CrossDoubleLimitHyp
public import MatrixChaos.Frozen.Defs.IsTreeData
import MatrixChaos.Composition.TreeData.Cross

/-! Proof of `MatrixChaos.isTreeData_of_crossDoubleLimitHyp`: pass to the limit along `𝓝[>] 0` in
the identities for `ℓ_ij` and the clock `τ` (`sections/07-pf-composition.tex:77`); `R` is not
needed. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem isTreeData_of_crossDoubleLimitHyp {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ρ γ ∧ ∀ i, ρ γ * Real.exp (2 * γ * u γ i) ≤ R)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : CrossDoubleLimitHyp x u ρ lam lam₂) :
    MatrixChaos.IsTreeData lam lam₂ := by
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  -- the clock `τ` and the lengths `ℓ_ij`
  let T : ℝ → ℝ → ℝ := fun γ a => ∫ r in (0 : ℝ)..a, γ / (1 + ρ γ * Real.exp (2 * γ * r))
  let ell : ℝ → Fin m → Fin m → ℝ := fun γ i j => Real.posLog
    (1 / max (max ‖x γ i - x γ j‖ (Real.exp (-u γ i))) (Real.exp (-u γ j)))
  have hT : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ a b, a ≤ b →
      0 ≤ T γ b - T γ a ∧ T γ b - T γ a ≤ γ * (b - a) := fun γ hγ a b hab =>
    treeData_tau_sub_mem hγ.1 (hρ γ hγ).1 hab
  have hlim : ∀ i j, Tendsto (fun γ => T γ (ell γ i j)) (𝓝[>] 0) (𝓝 (lam₂ i j)) :=
    fun i j => (h.2 i j).2
  have hself : ∀ i, Tendsto (fun γ => T γ (u γ i)) (𝓝[>] 0) (𝓝 (lam i)) := fun i => (h.1 i).2
  have hsymm : ∀ i j, lam₂ i j = lam₂ j i := fun i j =>
    tendsto_nhds_unique (hlim i j) ((hlim j i).congr fun γ => by
      simp only [T, ell]; rw [treeData_ell_comm])
  have hle : ∀ i j, lam₂ i j ≤ lam i := fun i j =>
    le_of_tendsto_of_tendsto (hlim i j) (hself i) (by
      filter_upwards [hev] with γ hγ
      have := (hT γ hγ (ell γ i j) (u γ i) (treeData_ell_le _ _ (hu γ hγ i) _)).1
      linarith)
  intro i j k
  refine ⟨?_, (h.2 i j).1, hsymm i j, le_min (hle i j) (hsymm i j ▸ hle j i), ?_⟩
  · refine tendsto_nhds_unique (hlim i i) ((hself i).congr' ?_)
    filter_upwards [hev] with γ hγ
    simp only [T, ell]; rw [treeData_ell_self _ (hu γ hγ i)]
  · have hmin := (hlim i j).min (hlim j k)
    have hγ0 : Tendsto (fun γ : ℝ => γ * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const
        (Real.log 2)
    refine le_of_tendsto_of_tendsto (by simpa using hmin.sub hγ0) (hlim i k) ?_
    filter_upwards [hev] with γ hγ
    set a := min (ell γ i j) (ell γ j k) with ha
    have hmono : ∀ p q, p ≤ q → T γ p ≤ T γ q := fun p q hpq => by
      linarith [(hT γ hγ p q hpq).1]
    have h1 : T γ a = min (T γ (ell γ i j)) (T γ (ell γ j k)) := by
      rcases le_total (ell γ i j) (ell γ j k) with hh | hh
      · rw [ha, min_eq_left hh, min_eq_left (hmono _ _ hh)]
      · rw [ha, min_eq_right hh, min_eq_right (hmono _ _ hh)]
    have h2 := (hT γ hγ (a - Real.log 2) a (by linarith [Real.log_pos (one_lt_two (α := ℝ))])).2
    have h3 : T γ (a - Real.log 2) ≤ T γ (ell γ i k) :=
      hmono _ _ (treeData_ell_triangle (x γ i) (x γ j) (x γ k) (u γ i) (u γ j) (u γ k))
    show min (T γ (ell γ i j)) (T γ (ell γ j k)) - γ * Real.log 2 ≤ T γ (ell γ i k)
    rw [← h1]
    linarith

end MatrixChaos.Provider
