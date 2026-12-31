module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Int

/-! # A counting estimate for maximal averages on the integer lattice -/

public section

namespace SpontaneousStochasticity.Ergodic

open scoped ENNReal
open Metric

variable {d : ℕ}

/-- The lattice cube with integer center and radius, including its boundary. -/
@[expose] def latticeCube (x : Fin d → ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (x i - (n : ℤ)) (x i + n)

theorem mem_latticeCube_iff {x y : Fin d → ℤ} {n : ℕ} :
    y ∈ latticeCube x n ↔ ∀ i, |y i - x i| ≤ (n : ℤ) := by
  simp only [latticeCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  constructor
  · intro hl i
    exact ⟨by linarith [(hl i).1], by linarith [(hl i).2]⟩
  · intro h i
    exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩

theorem latticeCube_card (x : Fin d → ℤ) (n : ℕ) :
    (latticeCube x n).card = (2 * n + 1) ^ d := by
  rw [latticeCube, Fintype.card_piFinset]
  have h (i : Fin d) : (Finset.Icc (x i - (n : ℤ)) (x i + n)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem coe_latticeCube (x : Fin d → ℤ) (n : ℕ) :
    (latticeCube x n : Set (Fin d → ℤ)) = closedBall x (n : ℝ) := by
  ext y
  rw [Finset.mem_coe, mem_latticeCube_iff, mem_closedBall, dist_pi_le_iff (by positivity)]
  exact forall_congr' fun i => by
    rw [Int.dist_eq]
    exact_mod_cast Iff.rfl

theorem mem_latticeCube_center (x : Fin d → ℤ) (n : ℕ) : x ∈ latticeCube x n := by
  rw [mem_latticeCube_iff]
  simp

theorem latticeCube_add_mem {x y z : Fin d → ℤ} {n m : ℕ}
    (hy : y ∈ latticeCube x n) (hz : z ∈ latticeCube y m) :
    z ∈ latticeCube x (n + m) := by
  rw [← Finset.mem_coe, coe_latticeCube] at hy hz ⊢
  simp only [mem_closedBall, Nat.cast_add] at hy hz ⊢
  exact (dist_triangle z y x).trans (by linarith)

theorem latticeCube_mem_translate {x y z : Fin d → ℤ} {n : ℕ} :
    y + z ∈ latticeCube (x + z) n ↔ y ∈ latticeCube x n := by
  simp only [mem_latticeCube_iff, Pi.add_apply, add_sub_add_right_eq_sub]

private theorem latticeCube_card_mul_le (x : Fin d → ℤ) (k n : ℕ) (hk : 1 ≤ k) :
    (latticeCube x (k * n)).card ≤ k ^ d * (latticeCube x n).card := by
  rw [latticeCube_card, latticeCube_card, ← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    2 * (k * n) + 1 ≤ 2 * (k * n) + k := Nat.add_le_add_left hk _
    _ = k * (2 * n + 1) := by ring

/-- The number of centers with a heavy cube of radius at most `N` is bounded
by the mass on the cube of twice that radius. -/
theorem latticeCube_count_heavy (h : (Fin d → ℤ) → ℝ≥0∞) (a₀ : ℝ≥0∞) (N : ℕ) :
    haveI := Classical.propDecidable
    let centers := (latticeCube (0 : Fin d → ℤ) N).filter
      fun x => ∃ n ≤ N, a₀ * (↑(latticeCube x n).card : ℝ≥0∞) < ∑ y ∈ latticeCube x n, h y
    a₀ * (↑centers.card : ℝ≥0∞) ≤
      (4 : ℝ≥0∞) ^ d * ∑ y ∈ latticeCube (0 : Fin d → ℤ) (2 * N), h y := by
  classical
  intro centers
  let B (a : (Fin d → ℤ) × ℕ) := latticeCube a.1 a.2
  let t : Set ((Fin d → ℤ) × ℕ) :=
    {a | a.1 ∈ latticeCube (0 : Fin d → ℤ) N ∧ a.2 ≤ N ∧
      a₀ * (↑(B a).card : ℝ≥0∞) < ∑ y ∈ B a, h y}
  have ht : t.Finite := by
    refine ((latticeCube (0 : Fin d → ℤ) N).finite_toSet.prod
      (Finset.range (N + 1)).finite_toSet).subset ?_
    intro a ha
    exact ⟨ha.1, Finset.mem_range.mpr (Nat.lt_succ_of_le ha.2.1)⟩
  obtain ⟨u, hut, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t Prod.fst
      (fun a => (a.2 : ℝ)) (N : ℝ) (fun a ha => by exact_mod_cast ha.2.1) 4 (by norm_num)
  let s := (ht.subset hut).toFinset
  have hs : ∀ a, a ∈ s ↔ a ∈ u := fun a => Set.Finite.mem_toFinset _
  let B' (a : (Fin d → ℤ) × ℕ) := latticeCube a.1 (4 * a.2)
  have hc : centers ⊆ s.biUnion B' := by
    intro x hx
    simp only [centers, Finset.mem_filter] at hx
    obtain ⟨hxN, n, hn, hheavy⟩ := hx
    obtain ⟨b, hb, hsub⟩ := hcover (x, n) ⟨hxN, hn, hheavy⟩
    refine Finset.mem_biUnion.mpr ⟨b, (hs b).2 hb, ?_⟩
    change x ∈ latticeCube b.1 (4 * b.2)
    rw [← Finset.mem_coe, coe_latticeCube, Nat.cast_mul, Nat.cast_ofNat]
    exact hsub (mem_closedBall_self (by positivity))
  have hsdisj : (s : Set ((Fin d → ℤ) × ℕ)).PairwiseDisjoint B := by
    intro a ha b hb hab
    change Disjoint (B a) (B b)
    rw [← Finset.disjoint_coe, show (B a : Set (Fin d → ℤ)) = _ from coe_latticeCube _ _,
      show (B b : Set (Fin d → ℤ)) = _ from coe_latticeCube _ _]
    exact hdisj ((hs a).1 ha) ((hs b).1 hb) hab
  have houter : s.biUnion B ⊆ latticeCube (0 : Fin d → ℤ) (2 * N) := by
    intro y hy
    obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.mp hy
    have hat := hut ((hs a).1 ha)
    have hrad : a.2 ≤ N := hat.2.1
    have hmem := latticeCube_add_mem hat.1 hy
    rw [mem_latticeCube_iff] at hmem ⊢
    intro i
    exact (hmem i).trans (by omega)
  have hcard : centers.card ≤ ∑ a ∈ s, 4 ^ d * (B a).card :=
    ((Finset.card_le_card hc).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun a _ => latticeCube_card_mul_le a.1 4 a.2 (by decide))
  calc
    a₀ * (↑centers.card : ℝ≥0∞) ≤
        a₀ * ↑(∑ a ∈ s, 4 ^ d * (B a).card) := by gcongr
    _ = ∑ a ∈ s, (4 : ℝ≥0∞) ^ d * (a₀ * ↑(B a).card) := by
      push_cast
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ac_rfl
    _ ≤ ∑ a ∈ s, (4 : ℝ≥0∞) ^ d * (∑ y ∈ B a, h y) := by
      gcongr with a ha
      exact (hut ((hs a).1 ha)).2.2.le
    _ = (4 : ℝ≥0∞) ^ d * ∑ y ∈ s.biUnion B, h y := by
      rw [Finset.sum_biUnion hsdisj, Finset.mul_sum]
    _ ≤ (4 : ℝ≥0∞) ^ d * ∑ y ∈ latticeCube 0 (2 * N), h y := by
      gcongr

end SpontaneousStochasticity.Ergodic
