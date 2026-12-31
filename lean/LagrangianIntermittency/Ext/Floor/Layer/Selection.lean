module

public import LagrangianIntermittency.Ext.Floor.Layer.Crossing
public import LagrangianIntermittency.Ext.Floor.Layer.Tiles
import LagrangianIntermittency.Ext.Floor.BadScales.Crossings
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Card

/-! # Selection of a separating good layer

Step 1 of Lemma 9.3 of `sections/06-floor.tex` in the centered triadic
boxes. The disjoint external boundaries fit in a finite lattice box;
averaging their sizes gives the layer used by the comparison chain. -/

public section

namespace LagrangianIntermittency.FloorLayer

open SimpleGraph Set Algsuperdiff.Section5.Percolation

variable {d : ℕ}

private theorem floor_inCube_zero (r : ℕ) : inCube r (0 : Fin d → ℤ) := by
  intro i
  simp only [Pi.zero_apply, Int.natAbs_zero, mul_zero]
  positivity

private theorem floor_inCube_succ (r : ℕ) :
    {v : Fin d → ℤ | inCube r v} ⊆ {v | inCube (r + 1) v} := by
  intro v hv i
  have hi := hv i
  rw [pow_succ]
  omega

private theorem floor_inCube_preconnected (r : ℕ) :
    ((floorGrid d).induce {v | inCube r v}).Preconnected := by
  let I : Set ℤ := {t | 2 * t.natAbs < 3 ^ r}
  apply floorGrid_preconnected_pi (fun _ ↦ I)
  refine fun _ ↦ ⟨fun {a} ha {b} hb t ht ↦ ?_⟩
  change 2 * a.natAbs < 3 ^ r at ha
  change 2 * b.natAbs < 3 ^ r at hb
  change 2 * t.natAbs < 3 ^ r
  have ⟨_, _⟩ := ht
  omega

private theorem floor_outside_slice (r : ℕ) (i : Fin d) (z : ℤ)
    (hz : 3 ^ r ≤ 2 * z.natAbs)
    {u v : {w : Fin d → ℤ | ¬ inCube r w}} (hu : u.1 i = z) (hv : v.1 i = z) :
    ((floorGrid d).induce {w | ¬ inCube r w}).Reachable u v := by
  let I (a : Fin d) : Set ℤ := if a = i then {z} else univ
  let S : Set (Fin d → ℤ) := {w | ∀ a, w a ∈ I a}
  have hI (a : Fin d) : (I a).OrdConnected := by
    by_cases h : a = i <;> simp only [I, h, ite_true, ite_false] <;> infer_instance
  have hS : S ⊆ {w | ¬ inCube r w} := by
    intro w hw h
    have hi : w i = z := by simpa [I] using hw i
    exact (not_lt_of_ge hz) (hi ▸ h i)
  have hu' : u.1 ∈ S := by
    intro a
    by_cases h : a = i <;> simp [I, h, hu]
  have hv' : v.1 ∈ S := by
    intro a
    by_cases h : a = i <;> simp [I, h, hv]
  exact (floorGrid_preconnected_pi I hI ⟨u.1, hu'⟩ ⟨v.1, hv'⟩).map
    ((floorGrid d).induceHomOfLE hS).toHom

private theorem floor_outside_preconnected (hd : 2 ≤ d) (r : ℕ) :
    ((floorGrid d).induce {w : Fin d → ℤ | ¬ inCube r w}).Preconnected := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  let Q : ℕ := 3 ^ r
  let S : Set (Fin d → ℤ) := {w | ¬ inCube r w}
  have hQ : Q ≤ 2 * (Q : ℤ).natAbs := by simp; omega
  let b : S := ⟨fun _ ↦ Q, fun hb ↦ (not_lt_of_ge hQ) (hb (Classical.arbitrary (Fin d)))⟩
  have hto (u : S) : ((floorGrid d).induce S).Reachable u b := by
    have hu := u.2
    change ¬∀ i, 2 * (u.1 i).natAbs < Q at hu
    push Not at hu
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hji⟩ := exists_ne i
    let v₀ := Function.update u.1 j (Q : ℤ)
    have hvi : v₀ i = u.1 i := Function.update_of_ne hji.symm ..
    have hvj : v₀ j = Q := Function.update_self ..
    let v : S := ⟨v₀, fun h ↦ not_lt_of_ge hi (hvi ▸ h i)⟩
    exact (floor_outside_slice r i (u.1 i) hi (u := u) (v := v) rfl hvi).trans
      (floor_outside_slice r j Q hQ (u := v) (v := b) hvj rfl)
  intro u v
  exact (hto u).trans (hto v).symm

private theorem floor_annulus_finite_and_card (r : ℕ) :
    let A : Set (Fin d → ℤ) := {v | inCube r v} ∪ floorBoundary {v | inCube r v}
    A.Finite ∧ A.ncard ≤ (3 ^ r + 2) ^ d := by
  let A : Set (Fin d → ℤ) := {v | inCube r v} ∪ floorBoundary {v | inCube r v}
  let T : ℕ := (3 ^ r + 1) / 2
  let I : Set ℤ := Icc (-(T : ℤ)) T
  have hsub : A ⊆ Set.pi univ (fun _ : Fin d ↦ I) := by
    intro v hv i _
    have hi : 2 * (v i).natAbs ≤ 3 ^ r + 1 := by
      rcases hv with hv | ⟨_, w, hw, hadj⟩
      · exact le_trans (Nat.le_of_lt (hv i)) (Nat.le_succ _)
      · exact floorBad_outer_site_bound hw hadj i
    change -(T : ℤ) ≤ v i ∧ v i ≤ (T : ℤ)
    dsimp only [T]
    omega
  have hfin : (Set.pi univ (fun _ : Fin d ↦ I)).Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  have hI : I.encard ≤ (3 ^ r + 2 : ℕ) := by
    rw [Set.encard_Icc, Int.card_Icc]
    have hT : (T : ℤ) + 1 - -(T : ℤ) = ((2 * T + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hT, Int.toNat_natCast]
    exact_mod_cast (show 2 * T + 1 ≤ 3 ^ r + 2 by dsimp [T]; omega)
  apply ENat.toNat_le_of_le_natCast
  rw [Set.encard_pi_eq_prod_encard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left' hI _

private theorem floor_layer_boundary {K₀ K₁ good : Set (Fin d → ℤ)}
    (hne : K₀.Nonempty) (s : ℕ) (hS : {v | floorCostDistance K₀ (floorCost K₀ K₁ good) v ≤ s} ⊆ K₁)
    {w : Fin d → ℤ}
    (hw : w ∈ floorBoundary (floorFill K₁ {v | floorCostDistance K₀ (floorCost K₀ K₁ good) v ≤ s})) :
    w ∈ (K₁ ∪ floorBoundary K₁) \ K₀ ∧ w ∈ good ∧
      floorCostDistance K₀ (floorCost K₀ K₁ good) w = s + 1 := by
  classical
  obtain ⟨hws, v, hv, ha⟩ := floorBoundary_fill_neighbor hw
  change ¬floorCostDistance K₀ (floorCost K₀ K₁ good) w ≤ s at hws
  have hup := (floorCostDistance_adj_le hne (floorCost K₀ K₁ good) ha).trans
    (Nat.add_le_add_right hv _)
  have hwK : w ∈ K₁ ∪ floorBoundary K₁ := by
    by_cases hw₁ : w ∈ K₁
    · exact Or.inl hw₁
    · exact Or.inr ⟨hw₁, v, hS hv, ha⟩
  have hw₀ : w ∉ K₀ := by
    intro h
    rw [floorCostDistance_eq_zero _ h] at hws
    exact hws (Nat.zero_le _)
  by_cases hg : w ∈ good
  · simp only [floorCost, hwK, hw₀, hg, not_false_eq_true, and_self, ite_true] at hup
    exact ⟨⟨hwK, hw₀⟩, hg, by omega⟩
  · simp only [floorCost, hwK, hw₀, hg, and_false, ite_false, Nat.add_zero] at hup
    exact (hws hup).elim

private theorem floor_small_layer {d L : ℕ} (hd : 0 < d) (hL : 3 ≤ L)
    (A : Set (Fin d → ℤ)) (hAfin : A.Finite) (hAcard : A.ncard ≤ (3 * L + 2) ^ d)
    (B : Fin (L / 2) → Set (Fin d → ℤ)) (hB : ∀ s, B s ⊆ A)
    (hdisj : Pairwise fun s t ↦ Disjoint (B s) (B t)) :
    ∃ s, (B s).ncard ≤ 3 * 4 ^ d * L ^ (d - 1) := by
  classical
  have hm : 0 < L / 2 := by omega
  have hsum : ∑ s, (B s).ncard ≤ (3 * L + 2) ^ d := by
    rw [← finsum_eq_sum_of_fintype, ← Set.ncard_iUnion_of_finite (fun i ↦ hAfin.subset (hB i)) hdisj]
    exact (Set.ncard_le_ncard (iUnion_subset hB) hAfin).trans hAcard
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (L / 2)))
    (fun s ↦ (B s).ncard) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmul : (L / 2) * (B s).ncard ≤ (3 * L + 2) ^ d := by
    have hle : (∑ _ : Fin (L / 2), (B s).ncard) ≤ ∑ t, (B t).ncard :=
      Finset.sum_le_sum hs
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_id] using hle.trans hsum
  refine ⟨s, ?_⟩
  have hbound : L * (B s).ncard ≤ L * (3 * 4 ^ d * L ^ (d - 1)) := calc
    L * (B s).ncard ≤ (3 * (L / 2)) * (B s).ncard :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 3 * ((L / 2) * (B s).ncard) := by ring
    _ ≤ 3 * (3 * L + 2) ^ d := Nat.mul_le_mul_left _ hmul
    _ ≤ 3 * (4 * L) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by
      have hpow : L ^ d = L ^ (d - 1) * L := by
        nth_rw 1 [show d = (d - 1) + 1 by omega]
        rw [pow_succ]
      rw [mul_pow, hpow]
      ring
  exact Nat.le_of_mul_le_mul_left hbound (by omega)

/-- There are `⌊L/2⌋` nonempty, disjoint, star-preconnected good layers.
Each is the external boundary of the fill of its cost sublevel. One
of them has at most `3 * 4^d * L^(d-1)` sites. -/
theorem floorLayers_of_crossings (hd : 2 ≤ d) (r : ℕ) (hr : 4 ≤ r)
    (good : Set (Fin d → ℤ))
    (hcross : ∀ (u : Fin d → ℤ) (us : List (Fin d → ℤ)),
      (u :: us).IsChain (floorGrid d).Adj → inCube r u →
      (∀ w ∈ us, ¬ inCube r w) → (∀ w ∈ us.dropLast, inCube (r + 1) w) →
      ¬ inCube (r + 1) ((u :: us).getLast (List.cons_ne_nil u us)) → (u :: us).Nodup →
      (3 : ℝ) ^ r / 2 ≤ ({w | w ∈ us ∧ w ∈ good}.ncard : ℝ)) :
    let L : ℕ := 3 ^ r
    let K₀ : Set (Fin d → ℤ) := {v | inCube r v}
    let K₁ : Set (Fin d → ℤ) := {v | inCube (r + 1) v}
    let D := floorCostDistance K₀ (floorCost K₀ K₁ good)
    let S (s : Fin (L / 2)) : Set (Fin d → ℤ) := {v | D v ≤ s.1}
    let P (s : Fin (L / 2)) := floorFill K₁ (S s)
    ((∀ s, K₀ ⊆ S s ∧ S s ⊆ P s ∧ P s ⊆ K₁ ∧ (P s).Finite ∧
      (∃ C : ((floorGrid d).induce (S s)ᶜ).ConnectedComponent,
        floorExterior K₁ (S s) = Subtype.val '' C.supp ∧ (Subtype.val '' C.supp).Infinite ∧
        ∀ E : ((floorGrid d).induce (S s)ᶜ).ConnectedComponent, (Subtype.val '' E.supp).Infinite → E = C) ∧
      (floorBoundary (P s)).Nonempty ∧ (floorBoundary (P s)).Finite ∧
      ((floorStar d).induce (floorBoundary (P s))).Preconnected ∧
      ∀ w ∈ floorBoundary (P s), (w ∈ (K₁ ∪ floorBoundary K₁) \ K₀ ∧ w ∈ good) ∧ D w = s.1 + 1) ∧
    Pairwise (fun s t ↦ Disjoint (floorBoundary (P s)) (floorBoundary (P t))) ∧
    ∃ s, (floorBoundary (P s)).ncard ≤ 3 * 4 ^ d * L ^ (d - 1)) := by
  classical
  dsimp only
  let L : ℕ := 3 ^ r
  let K₀ : Set (Fin d → ℤ) := {v | inCube r v}
  let K₁ : Set (Fin d → ℤ) := {v | inCube (r + 1) v}
  let D := floorCostDistance K₀ (floorCost K₀ K₁ good)
  let S (s : Fin (L / 2)) : Set (Fin d → ℤ) := {v | D v ≤ s.1}
  let P (s : Fin (L / 2)) := floorFill K₁ (S s)
  have hne : K₀.Nonempty := ⟨0, floor_inCube_zero r⟩
  have hK : K₀ ⊆ K₁ := floor_inCube_succ r
  have hL : 3 ≤ L := by
    simpa [L] using (Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ r by omega))
  have hlower : ∀ v ∉ K₁, L / 2 ≤ D v := by
    intro v hv
    apply floorCostDistance_crossing_lower hne hK (N := L / 2) _ hv
    intro u v p h₀ h₁ hp ht₀ ht₁
    have hc := p.cons_tail_support
    have hend : (u :: p.support.tail).getLast (List.cons_ne_nil u p.support.tail) = v := by
      simpa only [hc] using p.getLast_support
    have hmid : ∀ w ∈ p.support.tail.dropLast, inCube (r + 1) w := by
      intro w hw
      rw [← List.tail_dropLast] at hw
      exact ht₁ w (List.tail_subset _ hw)
    have hgood := hcross u p.support.tail (hc ▸ p.isChain_adj_support) h₀ ht₀ hmid
      (by rw [hend]; exact h₁) (hc ▸ (Walk.isPath_def _).1 hp)
    have hnum : 2 * (L / 2) ≤ L := by omega
    have hnum' : 2 * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnum
    have hcast : (L : ℝ) = (3 : ℝ) ^ r := by simp [L]
    rw [hcast] at hnum'
    exact_mod_cast (show ((L / 2 : ℕ) : ℝ) ≤ _ from le_trans (by linarith only [hnum']) hgood)
  have hinner (s : Fin (L / 2)) : K₀ ⊆ S s :=
    fun v hv ↦ (floorCostDistance_eq_zero _ hv).trans_le (Nat.zero_le _)
  have houter (s : Fin (L / 2)) : S s ⊆ K₁ := by
    intro v hv
    by_contra hn
    exact (not_le_of_gt s.2) ((hlower v hn).trans hv)
  have ha (s : Fin (L / 2)) (w : Fin d → ℤ) (hw : w ∈ floorBoundary (P s)) :
      w ∈ (K₁ ∪ floorBoundary K₁) \ K₀ ∧ w ∈ good ∧ D w = s.1 + 1 :=
    floor_layer_boundary hne s.1 (houter s) hw
  obtain ⟨hAfin, hAcard⟩ := floor_annulus_finite_and_card (d := d) (r + 1)
  have hK₁fin : K₁.Finite := hAfin.subset Set.subset_union_left
  have hK₁inf : K₁ᶜ.Infinite := by
    have hFin : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (by omega)
    obtain ⟨i⟩ := hFin
    have : Infinite (Fin d → ℤ) := Infinite.of_injective (fun z : ℤ ↦ fun _ : Fin d ↦ z)
      (fun _ _ h ↦ congrFun h i)
    exact hK₁fin.infinite_compl
  have hO (s : Fin (L / 2)) : ((floorGrid d).induce (floorExterior K₁ (S s))).Preconnected :=
    floorExterior_preconnected K₁ (S s) (houter s) hK₁inf.nonempty
      (floor_outside_preconnected hd (r + 1))
  have hsep : Pairwise (fun s t ↦ Disjoint (floorBoundary (P s)) (floorBoundary (P t))) := by
    intro s t hst
    refine Set.disjoint_left.2 fun w hs ht ↦ hst (Fin.ext ?_)
    have hs' := (ha s w hs).2.2
    have ht' := (ha t w ht).2.2
    omega
  refine ⟨?_, hsep, ?_⟩
  · intro s
    obtain ⟨hSP, hPK⟩ := floorFill_bounds (houter s)
    have hconn := floorCostSublevel_preconnected hne (floor_inCube_preconnected r) (floorCost K₀ K₁ good) s.1
    have hPne := hne.mono ((hinner s).trans hSP)
    have hPconn := floorFill_preconnected (houter s) (hne.mono (hinner s)) hconn
    have hPcne : (P s)ᶜ.Nonempty := hK₁inf.nonempty.mono (compl_subset_compl.2 hPK)
    have hPc : (P s)ᶜ = floorExterior K₁ (S s) := compl_compl _
    have hstar := floorBoundary_star_preconnected (P s) hPconn (hPc.symm ▸ hO s)
    have huniq := floorExterior_uniqueInfinite K₁ (S s) (houter s) hK₁fin hK₁inf
      (floor_outside_preconnected hd (r + 1))
    exact ⟨hinner s, hSP, hPK, hK₁fin.subset hPK, huniq, floorBoundary_nonempty hPne hPcne,
      hAfin.subset (fun w hw ↦ (ha s w hw).1.1), hstar, fun w hw ↦
        ⟨⟨(ha s w hw).1, (ha s w hw).2.1⟩, (ha s w hw).2.2⟩⟩
  · have hAcard' : (K₁ ∪ floorBoundary K₁).ncard ≤ (3 * L + 2) ^ d := by
      simpa only [pow_succ, Nat.mul_comm (3 ^ r), L] using hAcard
    exact floor_small_layer (by omega) hL _ hAfin hAcard' _ (fun s w hw ↦ (ha s w hw).1.1) hsep

/-- The comparison chain can be chosen to use fewer edges than the
number of sites in the layer. -/
theorem floorStar_short_path {B : Set (Fin d → ℤ)} (hB : B.Finite)
    (hconn : ((floorStar d).induce B).Preconnected) (u v : B) :
    ∃ p : ((floorStar d).induce B).Walk u v, p.IsPath ∧ p.length < B.ncard := by
  classical
  obtain ⟨p, hp⟩ := (hconn u v).exists_isPath
  let : Fintype B := hB.fintype
  have hc := Finset.card_le_univ p.support.toFinset
  rw [List.toFinset_card_of_nodup ((Walk.isPath_def _).1 hp), Walk.length_support,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hc
  exact ⟨p, hp, hc⟩

end LagrangianIntermittency.FloorLayer
