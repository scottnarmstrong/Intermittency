module

public import LagrangianIntermittency.Ext.Floor.Layer.Boundary
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.LocallyFinite

/-! # Closed tiles and the interior of a filled layer

Step 3 of Lemma 9.3 of `sections/06-floor.tex`. The tiles containing a
point form a product of integer intervals. Local finiteness allows this
incidence property to be used on the frontier of the interior. -/

public section

namespace LagrangianIntermittency.FloorLayer

open SimpleGraph Set Metric Homogenization AnomalousScaling Algsuperdiff.Section5.Percolation
open scoped Topology

variable {d : ℕ}

/-- The tile `V_v` has scale `j = i - 2` and centre `x + 3^j v`. -/
@[expose] def floorTile (x : Vec d) (j : ℤ) (v : Fin d → ℤ) : Set (Vec d) :=
  closedBall (x + latticePt j v) ((3 : ℝ) ^ j / 2)

/-- The domain `Ω_in` cut out by the filled set of sites. -/
@[expose] def floorInterior (x : Vec d) (j : ℤ) (P : Set (Fin d → ℤ)) : Set (Vec d) :=
  interior (⋃ v ∈ P, floorTile x j v)

private theorem floorTile_mem_iff {x y : Vec d} {j : ℤ} {v : Fin d → ℤ} :
    y ∈ floorTile x j v ↔ ∀ i, |(y i - x i) / (3 : ℝ) ^ j - (v i : ℝ)| ≤ 1 / 2 := by
  let a := (3 : ℝ) ^ j
  have ha : 0 < a := zpow_pos (by norm_num) _
  rw [floorTile, mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun i ↦ ?_
  change |y i - (x i + a * (v i : ℝ))| ≤ a / 2 ↔ |(y i - x i) / a - (v i : ℝ)| ≤ 1 / 2
  have h : (y i - x i) / a - (v i : ℝ) = (y i - (x i + a * (v i : ℝ))) / a := by
    field_simp [ha.ne']
    ring
  rw [h, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  have hr : a / 2 = 1 / 2 * a := by ring
  rw [hr]

private theorem floorTile_locallyFinite (x : Vec d) (j : ℤ) : LocallyFinite (floorTile x j) := by
  intro y
  let a := (3 : ℝ) ^ j
  have ha : 0 < a := zpow_pos (by norm_num) _
  refine ⟨ball y (a / 2), ball_mem_nhds _ (by positivity), ?_⟩
  let m (i : Fin d) : ℤ := ⌊(y i - x i) / a⌋
  refine (Set.Finite.pi' (fun i ↦ Set.finite_Icc (m i - 2) (m i + 2))).subset ?_
  rintro v ⟨z, hzv, hzy⟩ i
  have hz := floorTile_mem_iff.1 hzv i
  have hynorm : ‖z - y‖ < a / 2 := by
    rw [← dist_eq_norm]
    exact mem_ball.1 hzy
  have hy : |z i - y i| < a / 2 := (pi_norm_lt_iff (div_pos ha two_pos)).1 hynorm i
  have hdist : |(y i - x i) / a - (v i : ℝ)| < 1 := by
    have hdiff : |(y i - x i) / a - (z i - x i) / a| < 1 / 2 := by
      rw [← sub_div, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
      have h : y i - x i - (z i - x i) = -(z i - y i) := by ring
      rw [h, abs_neg]
      linarith
    have h := abs_add_le ((y i - x i) / a - (z i - x i) / a) ((z i - x i) / a - (v i : ℝ))
    rw [sub_add_sub_cancel] at h
    linarith
  have hfloor := Int.floor_le ((y i - x i) / a)
  have hceil := Int.lt_floor_add_one ((y i - x i) / a)
  obtain ⟨hl, hh⟩ := abs_lt.1 hdist
  change (m i : ℝ) ≤ _ at hfloor
  change _ < (m i : ℝ) + 1 at hceil
  constructor
  · have h : (m i : ℝ) - 2 ≤ (v i : ℝ) := by linarith
    exact_mod_cast h
  · have h : (v i : ℝ) ≤ (m i : ℝ) + 2 := by linarith
    exact_mod_cast h

private theorem floorTile_union_closed (x : Vec d) (j : ℤ) (P : Set (Fin d → ℤ)) :
    IsClosed (⋃ v ∈ P, floorTile x j v) := by
  rw [← iUnion_subtype (· ∈ P) (fun v ↦ floorTile x j v.1)]
  exact ((floorTile_locallyFinite x j).comp_injective (g := Subtype.val (p := (· ∈ P)))
    Subtype.val_injective).isClosed_iUnion (fun _ ↦ isClosed_closedBall)

private theorem floorTile_cover (x y : Vec d) (j : ℤ) : ∃ v, y ∈ floorTile x j v :=
  ⟨fun i ↦ round ((y i - x i) / (3 : ℝ) ^ j),
    floorTile_mem_iff.2 fun _ ↦ abs_sub_round _⟩

private theorem floorTile_incident_preconnected (x y : Vec d) (j : ℤ) :
    ((floorGrid d).induce {v | y ∈ floorTile x j v}).Preconnected := by
  let I (i : Fin d) : Set ℤ := {t | |(y i - x i) / (3 : ℝ) ^ j - (t : ℝ)| ≤ 1 / 2}
  have heq : {v | y ∈ floorTile x j v} = {v | ∀ i, v i ∈ I i} := Set.ext fun _ ↦ floorTile_mem_iff
  rw [heq]
  apply floorGrid_preconnected_pi
  intro i
  refine ⟨fun {a} ha {b} hb t ht ↦ ?_⟩
  change |(y i - x i) / (3 : ℝ) ^ j - (a : ℝ)| ≤ 1 / 2 at ha
  change |(y i - x i) / (3 : ℝ) ^ j - (b : ℝ)| ≤ 1 / 2 at hb
  have ha' := (abs_le.1 ha).2
  have hb' := (abs_le.1 hb).1
  have ht₁ : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
  have ht₂ : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast ht.2
  change |(y i - x i) / (3 : ℝ) ^ j - (t : ℝ)| ≤ 1 / 2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem walk_meets_cut {α : Type*} {G : SimpleGraph α} {u v : α} (P : Set α)
    (p : G.Walk u v) (hu : u ∈ P) (hv : v ∉ P) :
    ∃ a b, a ∈ p.support ∧ b ∈ p.support ∧ a ∈ P ∧ b ∉ P ∧ G.Adj a b := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v h p ih =>
    by_cases hw : w ∈ P
    · obtain ⟨a, b, ha, hb, haP, hbP, hab⟩ := ih hw hv
      exact ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, haP, hbP, hab⟩
    · exact ⟨u, w, List.mem_cons_self .., List.mem_cons_of_mem _ p.start_mem_support, hu, hw, h⟩

/-- Each frontier point of the interior lies in a tile of the exterior
nearest-neighbour boundary of the set of sites. -/
theorem floorInterior_frontier_subset (x : Vec d) (j : ℤ) (P : Set (Fin d → ℤ)) :
    frontier (floorInterior x j P) ⊆ ⋃ w ∈ floorBoundary P, floorTile x j w := by
  intro y hy
  have hycl : y ∈ closure (floorInterior x j P) := hy.1
  have hyni : y ∉ floorInterior x j P := by
    simpa [floorInterior, interior_interior] using hy.2
  obtain ⟨v, hv, hyv⟩ := Set.mem_iUnion₂.1 (closure_minimal interior_subset (floorTile_union_closed x j P) hycl)
  have houter : y ∈ ⋃ w ∈ Pᶜ, floorTile x j w := by
    by_contra hn
    have hopen := (floorTile_union_closed x j Pᶜ).isOpen_compl
    apply hyni
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (hopen.mem_nhds hn) ?_)
    intro z hz
    obtain ⟨w, hw⟩ := floorTile_cover x z j
    by_cases h : w ∈ P
    · exact Set.mem_iUnion₂.2 ⟨w, h, hw⟩
    · exact (hz (Set.mem_iUnion₂.2 ⟨w, h, hw⟩)).elim
  obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.1 houter
  let S : Set (Fin d → ℤ) := {v | y ∈ floorTile x j v}
  obtain ⟨p⟩ := floorTile_incident_preconnected x y j ⟨v, hyv⟩ ⟨w, hyw⟩
  obtain ⟨a, b, _, _, ha, hb, hab⟩ :=
    walk_meets_cut (Subtype.val ⁻¹' P : Set S) p hv hw
  exact Set.mem_iUnion₂.2 ⟨b.1, ⟨hb, a.1, ha, hab⟩, b.2⟩

private theorem scaled_cube_closure (x : Vec d) (j : ℤ) (r : ℕ) :
    closure (cube x (j + r)) = closedBall x ((3 : ℝ) ^ j * (3 : ℝ) ^ r / 2) := by
  have hscale : (3 : ℝ) ^ (j + (r : ℤ)) = (3 : ℝ) ^ j * (3 : ℝ) ^ r := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
  have hball : cube x (j + r) = ball x ((3 : ℝ) ^ j * (3 : ℝ) ^ r / 2) := by
    ext y
    rw [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm, hscale]
  rw [hball, closure_ball x (by positivity : (3 : ℝ) ^ j * (3 : ℝ) ^ r / 2 ≠ 0)]

private theorem mem_scaled_cube_closure {x y : Vec d} {j : ℤ} {r : ℕ} :
    y ∈ closure (cube x (j + r)) ↔
      ∀ i, |(y i - x i) / (3 : ℝ) ^ j| ≤ (3 : ℝ) ^ r / 2 := by
  rw [scaled_cube_closure, mem_closedBall, dist_eq_norm,
    pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun i ↦ ?_
  have hp : 0 < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
  change |y i - x i| ≤ (3 : ℝ) ^ j * (3 : ℝ) ^ r / 2 ↔ _
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hr : (3 : ℝ) ^ j * (3 : ℝ) ^ r / 2 = (3 : ℝ) ^ r / 2 * (3 : ℝ) ^ j := by ring
  rw [hr]

/-- The union of the tiles indexed by the centered triadic lattice cube is
the corresponding closed cube in real space. -/
theorem floorTile_union_cube (x : Vec d) (j : ℤ) (r : ℕ) :
    (⋃ v ∈ {v : Fin d → ℤ | inCube r v}, floorTile x j v) = closure (cube x (j + r)) := by
  ext y
  rw [mem_scaled_cube_closure]
  let q := 3 ^ r
  let n : ℤ := (q / 2 : ℕ)
  let t (i : Fin d) := (y i - x i) / (3 : ℝ) ^ j
  have hodd : Odd q := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  have hn := Nat.two_mul_div_two_add_one_of_odd hodd
  have hreal : (3 : ℝ) ^ r / 2 = (n : ℝ) + 1 / 2 := by
    have he : 2 * (n : ℝ) + 1 = (q : ℝ) := by
      dsimp only [n]
      exact_mod_cast hn
    have he' : (q : ℝ) = (3 : ℝ) ^ r := by simp [q]
    rw [he'] at he
    linarith
  constructor
  · intro h i
    obtain ⟨v, hv, hyv⟩ := Set.mem_iUnion₂.1 h
    have hvi := hv i
    change 2 * (v i).natAbs < q at hvi
    have habs : (v i).natAbs ≤ q / 2 := by omega
    have hbound : |v i| ≤ n := by
      rw [← Int.natCast_natAbs]
      change ((v i).natAbs : ℤ) ≤ ((q / 2 : ℕ) : ℤ)
      exact_mod_cast habs
    have hbound' : |(v i : ℝ)| ≤ (n : ℝ) := by exact_mod_cast hbound
    have hdist := floorTile_mem_iff.1 hyv i
    rw [hreal]
    have htri := abs_sub_le (t i) (v i : ℝ) 0
    simp only [sub_zero] at htri
    change |t i| ≤ _
    linarith
  · intro hy
    let v (i : Fin d) := max (-n) (min n (round (t i)))
    have hn0 : 0 ≤ n := Int.natCast_nonneg _
    have hv (i : Fin d) : -n ≤ v i ∧ v i ≤ n :=
      ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
    refine Set.mem_iUnion₂.2 ⟨v, ?_, floorTile_mem_iff.2 ?_⟩
    · intro i
      change 2 * (v i).natAbs < q
      have := hv i
      omega
    · intro i
      change |t i - (v i : ℝ)| ≤ 1 / 2
      have hr := abs_sub_round (t i)
      have ht := hy i
      change |t i| ≤ _ at ht
      rw [hreal] at ht
      obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
      obtain ⟨hr₁, hr₂⟩ := abs_le.1 hr
      by_cases hl : round (t i) < -n
      · have hv' : v i = -n := by
          exact max_eq_left (le_trans (min_le_right _ _) hl.le)
        have hl' : (round (t i) : ℝ) ≤ -(n : ℝ) := by exact_mod_cast hl.le
        rw [hv', Int.cast_neg]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · by_cases hh : n < round (t i)
        · have hv' : v i = n := by
            dsimp [v]
            rw [min_eq_left hh.le, max_eq_right (by omega)]
          have hh' : (n : ℝ) ≤ (round (t i) : ℝ) := by exact_mod_cast hh.le
          rw [hv']
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have hv' : v i = round (t i) := by
            dsimp [v]
            rw [min_eq_right (le_of_not_gt hh), max_eq_right (le_of_not_gt hl)]
          rwa [hv']

/-- The filled layer surrounds the smaller open cube, and its closure
lies in the next closed cube, hence in the open cube at scale `k`. -/
theorem floorInterior_cube_bounds (x : Vec d) (k : ℤ) (r : ℕ) (P : Set (Fin d → ℤ))
    (hinner : {v | inCube r v} ⊆ P) (houter : P ⊆ {v | inCube (r + 1) v}) :
    cube x (k - 2) ⊆ floorInterior x (k - r - 2) P ∧
    closure (floorInterior x (k - r - 2) P) ⊆ closure (cube x (k - 1)) ∧
    closure (cube x (k - 1)) ⊆ cube x k := by
  let j : ℤ := k - r - 2
  have hj : j + (r : ℤ) = k - 2 := by dsimp [j]; omega
  have hj' : j + ((r + 1 : ℕ) : ℤ) = k - 1 := by dsimp [j]; omega
  have hK₀ := floorTile_union_cube x j r
  rw [hj] at hK₀
  have hK₁ := floorTile_union_cube x j (r + 1)
  rw [hj'] at hK₁
  have hin : closure (cube x (k - 2)) ⊆ ⋃ v ∈ P, floorTile x j v := by
    rw [← hK₀]
    intro y hy
    obtain ⟨v, hv, hyv⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨v, hinner hv, hyv⟩
  have hout : (⋃ v ∈ P, floorTile x j v) ⊆ closure (cube x (k - 1)) := by
    rw [← hK₁]
    intro y hy
    obtain ⟨v, hv, hyv⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨v, houter hv, hyv⟩
  refine ⟨?_, closure_minimal (interior_subset.trans hout) isClosed_closure, ?_⟩
  · have hopen : IsOpen (cube x (k - 2)) := by
      have heq : cube x (k - 2) = ball x ((3 : ℝ) ^ (k - 2) / 2) := by
        ext y
        rw [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm]
      rw [heq]
      exact isOpen_ball
    intro y hy
    exact mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (hopen.mem_nhds hy) (subset_closure.trans hin))
  · have hcl := scaled_cube_closure x (k - 1) 0
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at hcl
    rw [hcl]
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    apply mem_cube_iff_norm_sub_lt.2
    have heq : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1) * 3 := by
      nth_rw 1 [show k = k - 1 + 1 by omega]
      rw [zpow_add_one₀ (by norm_num)]
    rw [heq]
    have hpos : 0 < (3 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) _
    linarith

end LagrangianIntermittency.FloorLayer
