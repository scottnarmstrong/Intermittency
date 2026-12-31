module

public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.Events
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import AZCondensed.Maximal.Geometry.Separated
import AZCondensed.Maximal.Pairs.Count
import AZCondensed.Prelim.Grid.Partition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! # Regrouping the double sum over separated and nearby cell pairs. -/

public section

open Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped BigOperators Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem sum_cover_le {α ι : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset ι) (V : ι → Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hcover : ∀ x ∈ s, ∃ i ∈ t, x ∈ V i) :
    ∑ x ∈ s, f x ≤ ∑ i ∈ t, ∑ x ∈ V i, f x := by
  classical
  calc
    _ ≤ ∑ x ∈ s, ∑ i ∈ t, if x ∈ V i then f x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, hi, hxi⟩ := hcover x hx
      have h := Finset.single_le_sum (f := fun i ↦ if x ∈ V i then f x else 0)
        (fun j _ ↦ by split_ifs; exacts [hf _, le_rfl]) hi
      simpa only [ite_eq_left hxi] using h
    _ = ∑ i ∈ t, ∑ x ∈ s.filter (fun x ↦ x ∈ V i), f x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun x _ _ ↦ hf x)

private noncomputable def pairGrid (d : ℕ) (n k : ℤ) (y : Vec d) : Finset (Vec d) := by
  classical
  exact (latticeCubeFinset d n k).image fun x ↦ y + triadicLatticePoint n x

private theorem pairGrid_mem_iff {n k : ℤ} (hnk : n ≤ k) (y x : Vec d) :
    x ∈ pairGrid d n k y ↔
      ∃ u ∈ cellIndex d n k, x = y + triadicLatticePoint n u := by
  classical
  unfold pairGrid
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (mem_latticeCubeFinset_iff hnk u).1 hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (mem_latticeCubeFinset_iff hnk u).2 hu, rfl⟩

private theorem pairGrid_card {n k : ℤ} (hnk : n ≤ k) (y : Vec d) :
    (pairGrid d n k y).card = (cellIndex d n k).ncard := by
  classical
  have hinj : Function.Injective (fun u : Fin d → ℤ ↦ y + triadicLatticePoint n u) := by
    intro u v huv
    have H := add_left_cancel huv
    funext j
    have hj := congrFun H j
    change (3 : ℝ) ^ n * (u j : ℝ) = (3 : ℝ) ^ n * (v j : ℝ) at hj
    exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℝ) ^ n ≠ 0) hj
  rw [pairGrid, Finset.card_image_of_injective _ hinj]
  have hset : (cellIndex d n k) = (latticeCubeFinset d n k : Set (Fin d → ℤ)) := by
    ext x
    exact (mem_latticeCubeFinset_iff hnk x).symm
  rw [hset, Set.ncard_coe_finset]

private theorem pairGrid_sum {n k : ℤ} (hnk : n ≤ k) (y : Vec d) (f : Vec d → ℝ) :
    ∑ x ∈ pairGrid d n k y, f x =
      ((cellIndex d n k).ncard : ℝ) * latticeAverage y n k f := by
  classical
  have hinj : Function.Injective (fun u : Fin d → ℤ ↦ y + triadicLatticePoint n u) := by
    intro u v huv
    have H := add_left_cancel huv
    funext j
    have hj := congrFun H j
    change (3 : ℝ) ^ n * (u j : ℝ) = (3 : ℝ) ^ n * (v j : ℝ) at hj
    exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℝ) ^ n ≠ 0) hj
  have hset : (cellIndex d n k) = (latticeCubeFinset d n k : Set (Fin d → ℤ)) := by
    ext x
    exact (mem_latticeCubeFinset_iff hnk x).symm
  have hcard : (cellIndex d n k).ncard ≠ 0 := by
    rw [AZCondensed.Prelim.ncard_cellIndex hnk]
    positivity
  rw [pairGrid, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), latticeAverage, hset,
    finsum_mem_coe_finset, ← hset]
  rw [mul_div_cancel₀ _ (by exact_mod_cast hcard)]
  rfl

private theorem pairGrid_child_mem {n k : ℤ} (hnk : n ≤ k)
    (z u : Fin d → ℤ) (hx : triadicLatticePoint n u ∈ cube (triadicLatticePoint k z) k) :
    triadicLatticePoint n u ∈ pairGrid d n k (triadicLatticePoint k z) := by
  have hr : triadicLatticePoint n u ∈ Set.range (fun b ↦ triadicLatticePoint k z + triadicLatticePoint n b) := by
    rw [AZCondensed.Prelim.range_latticePoint_add_eq hnk]
    exact ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hr
  apply (pairGrid_mem_iff hnk _ _).2
  refine ⟨v, ?_, hv.symm⟩
  rw [← hv, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] at hx
  exact hx

private theorem pairGrid_card_ratio {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) :
    ((cellIndex d n k).ncard : ℝ) / (cellIndex d n l).ncard =
      (3 : ℝ) ^ ((d : ℤ) * (k - l)) := by
  rw [AZCondensed.Prelim.ncard_cellIndex hnk, AZCondensed.Prelim.ncard_cellIndex (hnk.trans hkl)]
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  congr 1
  push_cast
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k - n), Int.toNat_of_nonneg (by omega : 0 ≤ l - n)]
  ring

/-- Double-sum regrouping for any nonnegative cell observable, with a
uniform upper bound on the individual fine-grid summands. -/
theorem latticeAverage_sq_le_separated_sum (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ n g₀ : ℤ, n + 2 ≤ g₀ →
        g₀ ≤ n + blockLength γ + 1 → ∀ b : ℕ,
      let h := blockLength γ
      let g (a : ℕ) := g₀ + (a : ℤ) * h
      ∀ (f : Vec d → ℝ) (H : ℝ), 0 ≤ H → (∀ x, 0 ≤ f x) →
      (∀ u ∈ cellIndex d n (g b - 2), f (triadicLatticePoint n u) ≤ H) →
      latticeAverage 0 n (g b - 2) f ^ 2 ≤
        (∑ a ∈ Finset.range b, (3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)) *
          ∑ᶠ q ∈ {q : (Fin d → ℤ) × (Fin d → ℤ) |
            q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧
            q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
            (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤
              ‖triadicLatticePoint (g a - 2) q.1 - triadicLatticePoint (g a - 2) q.2‖ ∧
            ‖triadicLatticePoint (g a - 2) q.1 - triadicLatticePoint (g a - 2) q.2‖ ≤
              (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)},
            latticeAverage (triadicLatticePoint (g a - 2) q.1) n (g a - 2) f *
              latticeAverage (triadicLatticePoint (g a - 2) q.2) n (g a - 2) f) +
        C * (3 : ℝ) ^ (-(d : ℤ) * (b : ℤ) * h) * H ^ 2 := by
  classical
  obtain ⟨C₁, C, _, hC, Hnear⟩ := nearby_fine_grid_fraction_le d
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγ₁ n g₀ hg₀ hg₁ b h g f H hH hf hcell
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  have hg (a : ℕ) : n ≤ g a - 2 := by
    have ha := mul_nonneg (by positivity : 0 ≤ (a : ℤ)) hh
    dsimp [g]
    omega
  have hmono : Monotone g := fun a c hac ↦ add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hac : (a : ℤ) ≤ c) hh) _
  let S := pairGrid d n (g b - 2) 0
  let G (a : ℕ) := latticeCubeFinset d (g a - 2) (g b - 2)
  let z (a : ℕ) (u : Fin d → ℤ) := triadicLatticePoint (g a - 2) u
  let P (a : ℕ) := (G a ×ˢ G a).filter (fun q ↦
    (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤ ‖z a q.1 - z a q.2‖ ∧
    ‖z a q.1 - z a q.2‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1))
  let V (a : ℕ) (q : (Fin d → ℤ) × (Fin d → ℤ)) :=
    pairGrid d n (g a - 2) (z a q.1) ×ˢ pairGrid d n (g a - 2) (z a q.2)
  let r := (2 + Real.sqrt d) * (3 : ℝ) ^ g₀
  let F (q : Vec d × Vec d) := f q.1 * f q.2
  have hF (q : Vec d × Vec d) : 0 ≤ F q := mul_nonneg (hf _) (hf _)
  let N := (cellIndex d n (g b - 2)).ncard
  have hN : 0 < (N : ℝ) := by
    dsimp [N]
    rw [AZCondensed.Prelim.ncard_cellIndex (hg b)]
    positivity
  have hsmem (x : Vec d) : x ∈ S ↔ ∃ u ∈ cellIndex d n (g b - 2), x = triadicLatticePoint n u := by
    simp only [S, pairGrid_mem_iff (hg b), zero_add]
  have hnear (x : Vec d) (hx : x ∈ S) :
      (((S.filter (fun y ↦ ‖x - y‖ ≤ r)).card : ℝ) / N) ≤
        C * (3 : ℝ) ^ (-(d : ℤ) * (b : ℤ) * h) := by
    obtain ⟨u, hu, rfl⟩ := (hsmem x).1 hx
    have hset : (↑(S.filter (fun y ↦ ‖triadicLatticePoint n u - y‖ ≤ r)) : Set (Vec d)) =
        triadicLatticePoint n '' {v | v ∈ cellIndex d n (g b - 2) ∧
          ‖triadicLatticePoint n u - triadicLatticePoint n v‖ ≤ r} := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter, hsmem, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hdist⟩
        exact ⟨v, ⟨hv, hdist⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hdist⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, hdist⟩
    have hinj : Function.Injective (triadicLatticePoint (d := d) n) := by
      intro v w h
      funext i
      have he := congrFun h i
      change (3 : ℝ) ^ n * (v i : ℝ) = (3 : ℝ) ^ n * (w i : ℝ) at he
      exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℝ) ^ n ≠ 0) he
    rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ hinj]
    exact (Hnear γ n g₀ hg₀ b u hu).1.trans (Hnear γ n g₀ hg₀ b u hu).2
  have hpoint (x : Vec d) (hx : x ∈ S) : f x ≤ H := by
    obtain ⟨u, hu, rfl⟩ := (hsmem x).1 hx
    exact hcell u hu
  have hclose : ∑ q ∈ (S ×ˢ S).filter (fun q ↦ ‖q.1 - q.2‖ ≤ r), F q ≤
      (N : ℝ) ^ 2 * (C * (3 : ℝ) ^ (-(d : ℤ) * (b : ℤ) * h) * H ^ 2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    calc
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, if ‖x - y‖ ≤ r then H ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        split_ifs with hxy
        · exact (mul_le_mul (hpoint x hx) (hpoint y hy) (hf _) hH).trans_eq (by ring)
        · exact le_rfl
      _ = ∑ x ∈ S, (((S.filter (fun y ↦ ‖x - y‖ ≤ r)).card : ℝ) * H ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _ ∈ S, (N : ℝ) * (C * (3 : ℝ) ^ (-(d : ℤ) * (b : ℤ) * h)) * H ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        have hcnt := (div_le_iff₀ hN).1 (hnear x hx)
        rw [mul_comm (C * _) (N : ℝ)] at hcnt
        exact mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, pairGrid_card (hg b)]
        change (N : ℝ) * _ = _
        ring
  have hfar : ∑ q ∈ (S ×ˢ S).filter (fun q ↦ r < ‖q.1 - q.2‖), F q ≤
      ∑ a ∈ Finset.range b, ∑ q ∈ P a, ∑ w ∈ V a q, F w := by
    let T := (Finset.range b).sigma P
    have hcover (q : Vec d × Vec d) (hq : q ∈ (S ×ˢ S).filter (fun q ↦ r < ‖q.1 - q.2‖)) :
        ∃ i ∈ T, q ∈ V i.1 i.2 := by
      obtain ⟨hmem, hdist⟩ := Finset.mem_filter.mp hq
      obtain ⟨hx, hx'⟩ := Finset.mem_product.mp hmem
      obtain ⟨u, hu, he⟩ := (hsmem q.1).1 hx
      obtain ⟨v, hv, he'⟩ := (hsmem q.2).1 hx'
      rw [he, he'] at hdist
      obtain ⟨a, hab, _, _, w, hw, _⟩ :=
        exists_separated_child_cubes hγ hγ₁ n g₀ hg₀ hg₁ b u v hu hv hdist
      obtain ⟨hw1, hw2, hxu, hxv, hlow, hupp, _⟩ := hw
      have hgap := sub_le_sub_right (hmono hab.le) 2
      refine ⟨⟨a, w⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hab, ?_⟩, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hlow, hupp⟩
        · exact (mem_latticeCubeFinset_iff hgap w.1).2 hw1
        · exact (mem_latticeCubeFinset_iff hgap w.2).2 hw2
      · exact Finset.mem_product.2 ⟨he ▸ pairGrid_child_mem (hg a) w.1 u hxu,
          he' ▸ pairGrid_child_mem (hg a) w.2 v hxv⟩
    exact (sum_cover_le _ T (fun i ↦ V i.1 i.2) F hF hcover).trans_eq
      (Finset.sum_sigma' (Finset.range b) P (fun a q ↦ ∑ w ∈ V a q, F w)).symm
  have hsplit : ((N : ℝ) * latticeAverage 0 n (g b - 2) f) ^ 2 =
      (∑ q ∈ (S ×ˢ S).filter (fun q ↦ r < ‖q.1 - q.2‖), F q) +
      (∑ q ∈ (S ×ˢ S).filter (fun q ↦ ‖q.1 - q.2‖ ≤ r), F q) := by
    rw [← pairGrid_sum (hg b), sq, Finset.sum_mul_sum]
    change (∑ x ∈ S, ∑ y ∈ S, F (x, y)) = _
    rw [← Finset.sum_product]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : r < ‖q.1 - q.2‖
    · simp [h, not_le.mpr h, F]
    · simp [h, le_of_not_gt h, F]
  have hs := hsplit.le.trans (add_le_add hfar hclose)
  have hterm (a : ℕ) (ha : a ∈ Finset.range b) :
      (∑ q ∈ P a, ∑ w ∈ V a q, F w) / (N : ℝ) ^ 2 =
        (3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)) *
          ∑ q ∈ P a, latticeAverage (z a q.1) n (g a - 2) f *
            latticeAverage (z a q.2) n (g a - 2) f := by
    have ha' := Finset.mem_range.1 ha
    have hgap := sub_le_sub_right (hmono ha'.le) 2
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [V, F]
    rw [Finset.sum_product, ← Finset.sum_mul_sum,
      pairGrid_sum (hg a), pairGrid_sum (hg a)]
    have hr := pairGrid_card_ratio (d := d) (hg a) hgap
    rw [show -2 * (d : ℤ) * (g b - g a) = 2 * ((d : ℤ) * ((g a - 2) - (g b - 2))) by ring,
      zpow_mul', zpow_ofNat, ← hr]
    let M := (cellIndex d n (g a - 2)).ncard
    change ((M : ℝ) * latticeAverage (z a q.1) n (g a - 2) f) *
        ((M : ℝ) * latticeAverage (z a q.2) n (g a - 2) f) / (N : ℝ) ^ 2 =
      ((M : ℝ) / (N : ℝ)) ^ 2 *
        (latticeAverage (z a q.1) n (g a - 2) f * latticeAverage (z a q.2) n (g a - 2) f)
    rw [div_pow]
    ring
  have hscaled := (div_le_div_of_nonneg_right hs (sq_nonneg (N : ℝ)))
  rw [add_div, Finset.sum_div] at hscaled
  have hleft : ((N : ℝ) * latticeAverage 0 n (g b - 2) f) ^ 2 / (N : ℝ) ^ 2 =
      latticeAverage 0 n (g b - 2) f ^ 2 := by
    rw [mul_pow, mul_div_cancel_left₀ _ (by positivity)]
  rw [hleft, mul_div_cancel_left₀ _ (by positivity)] at hscaled
  have hterms :
      (∑ a ∈ Finset.range b, (∑ q ∈ P a, ∑ w ∈ V a q, F w) / (N : ℝ) ^ 2) =
        ∑ a ∈ Finset.range b, (3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)) *
          ∑ q ∈ P a, latticeAverage (z a q.1) n (g a - 2) f *
            latticeAverage (z a q.2) n (g a - 2) f :=
    Finset.sum_congr rfl hterm
  rw [hterms] at hscaled
  -- Convert the finite candidate sums back to the paper's sums over index sets.
  convert hscaled using 1
  apply congrArg₂ (· + ·) _ (by ring)
  apply Finset.sum_congr rfl
  intro a ha
  have hgap := sub_le_sub_right (hmono (Finset.mem_range.1 ha).le) 2
  congr 1
  have hset : {q : (Fin d → ℤ) × (Fin d → ℤ) |
            q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧
            q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
            (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤ ‖z a q.1 - z a q.2‖ ∧
            ‖z a q.1 - z a q.2‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)} =
        (P a : Set ((Fin d → ℤ) × (Fin d → ℤ))) := by
    ext q
    simp only [P, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      G, mem_latticeCubeFinset_iff hgap, and_assoc]
    rfl
  rw [hset, finsum_mem_coe_finset]

end AZCondensed.Maximal
