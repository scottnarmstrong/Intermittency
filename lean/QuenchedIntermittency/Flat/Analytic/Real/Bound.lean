module

public import QuenchedIntermittency.Flat.Analytic.Real.Poly
public import Mathlib.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Geometric bounds for pointwise-summable homogeneous series (Banach–Steinhaus)

If `∑_k ‖P_k(y)‖ < ∞` for all `y` in a ball of a Banach space (`IsRealAnalytic` gives this and
nothing more), then Baire's theorem bounds the continuous homogeneous polynomials `P_k` uniformly on
a small ball `B(y₁, r)`, and `qianalytic_diag_le` moves this bound to the centred ball:
`‖P_k(w)‖ ≤ m 2^{-k}` for `‖w‖ < ρ`. -/

public section

open Finset Metric Set

namespace QuenchedIntermittency

/-- Homogeneity of the diagonal of a multilinear map. -/
theorem qianalytic_diag_smul {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ X) E) (c : ℝ) (w : X) :
    p (fun _ ↦ c • w) = c ^ k • p (fun _ ↦ w) := by
  have := p.map_smul_univ (fun _ ↦ c) (fun _ ↦ w)
  simpa using this

/-- Banach–Steinhaus for the homogeneous terms of a pointwise absolutely summable series on a
Banach space: a geometric bound on a centred ball. -/
theorem qianalytic_geom_bound {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ X E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hs : ∀ y : X, ‖y‖ < ε₀ → Summable fun k ↦ ‖P k (fun _ ↦ y)‖) :
    ∃ ρ > 0, ∃ m : ℝ, ∀ (k : ℕ) (w : X), ‖w‖ < ρ → ‖P k (fun _ ↦ w)‖ ≤ m * (1 / 2) ^ k := by
  let F : ℕ → Set X := fun m ↦ {y | ∀ k, ‖P k (fun _ ↦ y)‖ ≤ m} ∪ (ball (0 : X) ε₀)ᶜ
  have hcont : ∀ k, Continuous fun y : X ↦ P k (fun _ ↦ y) := fun k ↦
    (P k).cont.comp (continuous_pi fun _ ↦ continuous_id)
  have hFc : ∀ m, IsClosed (F m) := fun m ↦ by
    refine IsClosed.union ?_ isOpen_ball.isClosed_compl
    simp only [ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le (hcont k).norm continuous_const
  have hcover : ⋃ m, F m = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    by_cases hy : y ∈ ball (0 : X) ε₀
    · obtain ⟨m, hm⟩ := exists_nat_ge (∑' j, ‖P j (fun _ ↦ y)‖)
      have hy' := hs y (by simpa using hy)
      exact mem_iUnion.2 ⟨m, Or.inl fun k ↦ ((hy'.le_tsum k fun _ _ ↦ norm_nonneg _).trans hm)⟩
    · exact mem_iUnion.2 ⟨0, Or.inr hy⟩
  obtain ⟨y₁, hy₁, hy₁B⟩ := (dense_iUnion_interior_of_closed hFc hcover).exists_mem_open
    isOpen_ball ⟨0, mem_ball_self hε₀⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 hy₁
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_ball) y₁ ⟨hm, hy₁B⟩
  have hbound : ∀ (k : ℕ) (u : X), ‖u‖ < r → ‖P k (fun _ ↦ y₁ + u)‖ ≤ m := fun k u hu ↦ by
    have hmem : y₁ + u ∈ ball y₁ r := by simpa using hu
    obtain ⟨h1, h2⟩ := hrsub hmem
    rcases interior_subset h1 with h | h
    · exact h k
    · exact absurd h2 h
  refine ⟨r / 12, by positivity, m, fun k w hw ↦ ?_⟩
  have h12 : ‖(12 : ℝ) • w‖ < r := by
    rw [norm_smul]; norm_num; linarith
  have := qianalytic_diag_le (P k) (hbound k) h12
  rw [qianalytic_diag_smul, norm_smul, norm_pow] at this
  have h12k : (0 : ℝ) < 12 ^ k := by positivity
  have : ‖P k (fun _ ↦ w)‖ ≤ (6 / 12) ^ k * m := by
    rw [div_pow]
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 12)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ h12k]
    linarith
  simpa [mul_comm, show (6 : ℝ) / 12 = 1 / 2 by norm_num] using this

end QuenchedIntermittency
