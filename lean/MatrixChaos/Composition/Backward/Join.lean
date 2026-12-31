module

public import MatrixChaos.Composition.Backward.Convergence

/-! Partition independence for backward schemes split at a deterministic intermediate time. -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ} {s r t T : ℝ≥0}

/-- The joined grid acts first on the later physical interval. -/
theorem backFlow_euler_join_eq (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    compEulerBack W g s r N ω ∘ compEulerBack W g r t N ω =
      flowEuler (revNoise W T) (fun _ v => Real.sqrt (g (T - v)))
        (gridOn (T - t) (T - r) N ++ (gridOn (T - r) (T - s) N).tail) ω := by
  rw [compEulerBack_eq_flowEuler_horizon hsr (hrt.trans ht) hN,
    compEulerBack_eq_flowEuler_horizon hrt ht hN]
  exact (flowEuler_append (isFlowPartition_gridOn (tsub_le_tsub_left hrt T) hN).2.1
    (isFlowPartition_gridOn (tsub_le_tsub_left hsr T) hN).1 ω).symm

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The composition of the two schemes and its Jacobian converge to the same
limits as the unsplit scheme over the combined interval. -/
theorem backFlow_tendsto_join (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hsr : s ≤ r) (hrt : r ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) {q : ℕ} (hq : 2 ≤ q)
    {L : Ω → EuclideanSpace ℝ (Fin d)}
    {J : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - L ω) q P) atTop (𝓝 0))
    (hJ : Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω) q P) atTop (𝓝 0)) :
    let F (n : ℕ) (ω : Ω) := compEulerBack W g s r (2 ^ n) ω ∘ compEulerBack W g r t (2 ^ n) ω
    Tendsto (fun n => eLpNorm (fun ω => F n ω x - L ω) q P) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun ω => fderiv ℝ (F n ω) x - J ω) q P) atTop (𝓝 0) := by
  obtain ⟨hπ, hmesh⟩ := backFlow_joined_grid (T := t) hsr hrt
  have h := backFlow_tendsto_partitions hd hQ hW hg (hsr.trans hrt) le_rfl x hq hL hJ hπ hmesh
  simpa only [backFlow_euler_join_eq hsr hrt (le_refl t) (pow_pos (by decide : 0 < (2 : ℕ)) _)] using h

end MatrixChaos
