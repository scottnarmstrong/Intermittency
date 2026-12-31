module

public import SpontaneousStochasticity.Closed.ContinuousData
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Uniform approximation by dense discount and load tests

For a fixed finite tuple of tests, sufficiently close approximations
by dense sequences give uniformly close iterates at every positive viscosity.
-/

public section

namespace SpontaneousStochasticity.Closed

open Homogenization Resolvent Set

/-- Dense discount and load sequences approximate every continuous iterate
uniformly over positive viscosities. -/
theorem closedCubeContinuousIterate_approx {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {k : ℕ} :
    let Q := openCube z r
    let hQ := killed_openCube_domain z r
    letI : CompactSpace (closure Q) :=
      isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
    ∀ (ρ : ℕ → Ioi (0 : ℝ)) (F : ℕ → C(closure Q, ℝ)), DenseRange ρ → DenseRange F →
      ∀ (p : Fin (k + 1) → Ioi (0 : ℝ) × C(closure Q, ℝ)) (ε : ℝ), 0 < ε →
        ∃ (m n : Fin (k + 1) → ℕ), ∀ nu : Ioi (0 : ℝ),
          dist (closedCubeContinuousIterate hd hg j z hr nu p)
            (closedCubeContinuousIterate hd hg j z hr nu (fun i => (ρ (m i), F (n i)))) ≤ ε := by
  intro Q hQ ρ F hρ hF p ε hε
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (k + 1) => ((p i).1 : ℝ)) ⟨0, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (k + 1) => ‖(p i).2‖) ⟨0, Finset.mem_univ _⟩
  let b := ((p i₀).1 : ℝ) / 2
  have hb : 0 < b := half_pos (p i₀).1.property
  let D := ‖(p i₁).2‖ + 1
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) zero_le_one
  let K := max 1 (b⁻¹ * D)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  let C := ((k + 1 : ℕ) : ℝ) * K ^ (k + 1) * (b⁻¹ + b⁻¹ * (b⁻¹ * D))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let e := min b (min 1 (ε / (C + 1)))
  have he : 0 < e := lt_min hb (lt_min zero_lt_one (div_pos hε (by positivity)))
  have heb : e ≤ b := min_le_left ..
  have he1 : e ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have heε : e ≤ ε / (C + 1) := (min_le_right ..).trans (min_le_right ..)
  choose m hm using (fun i => Metric.denseRange_iff.mp hρ (p i).1 e he)
  choose n hn using (fun i => Metric.denseRange_iff.mp hF (p i).2 e he)
  let q (i : Fin (k + 1)) := (ρ (m i), F (n i))
  refine ⟨m, n, fun nu => ?_⟩
  have hdata (i : Fin (k + 1)) :
      b ≤ ((p i).1 : ℝ) ∧ b ≤ ((q i).1 : ℝ) ∧ |((q i).1 : ℝ) - (p i).1| ≤ e ∧
        ‖(p i).2‖ ≤ D ∧ ‖(q i).2‖ ≤ D ∧ ‖(p i).2 - (q i).2‖ ≤ e := by
    have hl := hi₀ i (Finset.mem_univ i)
    have hload := hi₁ i (Finset.mem_univ i)
    have hdis : |((q i).1 : ℝ) - (p i).1| < e := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, q] using hm i
    have hfd : ‖(p i).2 - (q i).2‖ < e := by
      simpa only [q, dist_eq_norm] using hn i
    have hqLam : b ≤ ((q i).1 : ℝ) := by
      have hh := (abs_lt.mp hdis).1
      dsimp only [b] at *
      linarith only [hh, hl, heb]
    have hqD : ‖(q i).2‖ ≤ D := by
      have hh : ‖(q i).2‖ ≤ ‖(p i).2‖ + ‖(p i).2 - (q i).2‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (p i).2 ((p i).2 - (q i).2)
      dsimp only [D]
      linarith only [hh, hload, hfd, he1]
    exact ⟨(half_le_self (p i₀).1.property.le).trans hl, hqLam, hdis.le,
      hload.trans (le_add_of_nonneg_right zero_le_one), hqD, hfd.le⟩
  rw [dist_eq_norm]
  apply (closedCubeContinuousIterate_stability hd hg j z hr nu p q hb hD he.le he.le hdata).trans
  change _ ≤ ε
  calc
    _ = C * e := by dsimp only [C, K]; ring
    _ ≤ (C + 1) * e := mul_le_mul_of_nonneg_right (by linarith) he.le
    _ ≤ ε := by
      have hh := (le_div_iff₀ (by positivity : 0 < C + 1)).1 heε
      simpa only [mul_comm] using hh

end SpontaneousStochasticity.Closed
