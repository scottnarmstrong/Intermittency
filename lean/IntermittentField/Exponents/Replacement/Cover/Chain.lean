module

public import IntermittentField.Exponents.Replacement.Cover.Overlap
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Chains of cubes of `𝒯`

The graph on the index set of `𝒯` whose edges join indices differing by a coordinate vector
(`sections/08-exponents.tex:116–118`). For `d ≥ 2` it is connected (`exrepl_reachable`), and a
function whose increments along edges are bounded by `β k + β k'` varies by at most `2 ∑ β` between
any two indices (`exrepl_chain_bound`); this is the chain argument for `‖g - c_g‖_{L²(T)}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The graph on the indices of `𝒯`: `k ~ k'` if both lie in `exreplIdx d` and differ by `±e_a`. -/
@[expose] def exreplGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj k k' := k ∈ exreplIdx d ∧ k' ∈ exreplIdx d ∧
    ∃ a, k' = k + Pi.single a 1 ∨ k = k' + Pi.single a 1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, by obtain ⟨a, ha⟩ := h.2.2; exact ⟨a, ha.symm⟩⟩⟩
  loopless := ⟨fun k h ↦ by
    obtain ⟨a, ha | ha⟩ := h.2.2 <;>
    · have := congrFun ha a
      simp at this⟩

theorem exreplGraph_adj {k k' : Fin d → ℤ} : (exreplGraph d).Adj k k' ↔
    k ∈ exreplIdx d ∧ k' ∈ exreplIdx d ∧
      ∃ a, k' = k + Pi.single a 1 ∨ k = k' + Pi.single a 1 := Iff.rfl

/-- Adjacent cubes of `𝒯` overlap in `2/3` of their volume (both ways). -/
theorem exrepl_adj_overlap (x₀ : Vec d) (i : ℤ) {k k' : Fin d → ℤ} (h : (exreplGraph d).Adj k k') :
    ENNReal.ofReal (2 / 3) * volume (cube (exreplCentre x₀ i k) (i - 2)) ≤
        volume (cube (exreplCentre x₀ i k) (i - 2) ∩ cube (exreplCentre x₀ i k') (i - 2)) ∧
      ENNReal.ofReal (2 / 3) * volume (cube (exreplCentre x₀ i k') (i - 2)) ≤
        volume (cube (exreplCentre x₀ i k) (i - 2) ∩ cube (exreplCentre x₀ i k') (i - 2)) := by
  obtain ⟨a, rfl | rfl⟩ := (exreplGraph_adj.1 h).2.2
  · exact ⟨exrepl_overlap x₀ i k a, by
      rw [← exrepl_volume_cube_eq x₀ i k]; exact exrepl_overlap x₀ i k a⟩
  · refine ⟨by rw [exrepl_volume_cube_eq x₀ i _ k', Set.inter_comm]; exact exrepl_overlap x₀ i k' a,
      by rw [Set.inter_comm]; exact exrepl_overlap x₀ i k' a⟩

private theorem exrepl_mem_idx_iff' {k : Fin d → ℤ} :
    k ∈ exreplIdx d ↔ (∃ a, 27 ≤ k a ∨ k a ≤ -27) ∧ ∀ a, -54 ≤ k a ∧ k a ≤ 54 := by
  simp only [mem_exreplIdx_iff, le_abs', abs_le]
  exact and_congr (exists_congr fun a ↦ by omega) (forall_congr' fun a ↦ by omega)

private theorem exrepl_update_bounds {k : Fin d → ℤ} {a : Fin d} {r : ℤ}
    (hk : ∀ b, -54 ≤ k b ∧ k b ≤ 54) (hr : -54 ≤ r ∧ r ≤ 54) (b : Fin d) :
    -54 ≤ Function.update k a r b ∧ Function.update k a r b ≤ 54 := by
  by_cases hb : b = a
  · subst hb; simpa using hr
  · simpa [Function.update_of_ne hb] using hk b

private theorem exrepl_update_mem {k : Fin d → ℤ} {a : Fin d} {r : ℤ}
    (hk : ∀ b, -54 ≤ k b ∧ k b ≤ 54) (hr : -54 ≤ r ∧ r ≤ 54)
    (h : 27 ≤ r ∨ r ≤ -27 ∨ ∃ b, b ≠ a ∧ (27 ≤ k b ∨ k b ≤ -27)) :
    Function.update k a r ∈ exreplIdx d := by
  rw [exrepl_mem_idx_iff']
  refine ⟨?_, exrepl_update_bounds hk hr⟩
  rcases h with h | h | ⟨b, hb, h⟩
  · exact ⟨a, by simpa using Or.inl h⟩
  · exact ⟨a, by simpa using Or.inr h⟩
  · exact ⟨b, by simpa [Function.update_of_ne hb] using h⟩

/-- Moving one coordinate of an index one step at a time, through indices of `exreplIdx d`. -/
private theorem exrepl_reach_move (a : Fin d) (t : ℤ) : ∀ (n : ℕ) (k : Fin d → ℤ),
    (k a - t).natAbs = n → (∀ r ∈ Set.uIcc (k a) t, Function.update k a r ∈ exreplIdx d) →
    (exreplGraph d).Reachable k (Function.update k a t) := by
  intro n
  induction n with
  | zero =>
    intro k hn _
    have : k a = t := by omega
    subst this
    rw [Function.update_eq_self]
  | succ n ih =>
    intro k hn hmem
    obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℤ, s ∈ Set.uIcc (k a) t ∧ (s - t).natAbs = n ∧
        (s = k a + 1 ∨ k a = s + 1) := by
      by_cases hlt : k a < t
      · exact ⟨k a + 1, by rw [Set.mem_uIcc]; omega, by omega, Or.inl rfl⟩
      · exact ⟨k a - 1, by rw [Set.mem_uIcc]; omega, by omega, Or.inr (by ring)⟩
    have hadj : (exreplGraph d).Adj k (Function.update k a s) := by
      refine ⟨?_, hmem s hs1, a, ?_⟩
      · simpa using hmem (k a) Set.left_mem_uIcc
      · rcases hs3 with h | h
        · left; funext b
          by_cases hb : b = a
          · subst hb; simp [h]
          · simp [hb]
        · right; funext b
          by_cases hb : b = a
          · subst hb; simp [h]
          · simp [hb]
    refine hadj.reachable.trans ?_
    have := ih (Function.update k a s) (by simpa using hs2) fun r hr ↦ by
      rw [Function.update_idem]
      refine hmem r ?_
      simp only [Function.update_self, Set.mem_uIcc] at hr hs1 ⊢
      omega
    rwa [Function.update_idem] at this

/-- Every index with a coordinate `±54` is joined to the single-coordinate index. -/
private theorem exrepl_reach_single (a : Fin d) (k : Fin d → ℤ) (hk : ∀ b, -54 ≤ k b ∧ k b ≤ 54)
    (ha : k a = 54 ∨ k a = -54) :
    (exreplGraph d).Reachable k (Function.update (0 : Fin d → ℤ) a (k a)) := by
  classical
  have key : ∀ S : Finset (Fin d), a ∉ S →
      (exreplGraph d).Reachable k (fun b ↦ if b ∈ S then 0 else k b) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert b S hbS ih =>
      intro haS
      have hab : a ≠ b := fun h ↦ haS (h ▸ Finset.mem_insert_self _ _)
      have haS' : a ∉ S := fun h ↦ haS (Finset.mem_insert_of_mem h)
      refine (ih haS').trans ?_
      set k' : Fin d → ℤ := fun b ↦ if b ∈ S then 0 else k b with hk'
      have hk'a : k' a = k a := by simp [hk', haS']
      have hk'b : k' b = k b := by simp [hk', hbS]
      have hkb : ∀ c, -54 ≤ k' c ∧ k' c ≤ 54 := fun c ↦ by
        by_cases hc : c ∈ S <;> simp [hk', hc, hk c]
      have := exrepl_reach_move b 0 _ k' rfl fun r hr ↦ by
        rw [Set.mem_uIcc] at hr
        have h1 := hkb b
        refine exrepl_update_mem hkb (by omega) (Or.inr (Or.inr ⟨a, hab, ?_⟩))
        rw [hk'a]; omega
      convert this using 1
      funext c
      by_cases hc : c = b
      · subst hc; simp
      · by_cases hcS : c ∈ S <;> simp [hk', hc, hcS]
  have := key (Finset.univ.erase a) (by simp)
  have e : (fun b ↦ if b ∈ Finset.univ.erase a then (0 : ℤ) else k b) = Function.update (0 : Fin d → ℤ) a (k a) := by
    funext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  rwa [e] at this

private theorem exrepl_reach_to_single {k : Fin d → ℤ} (hk : k ∈ exreplIdx d) :
    ∃ a v, (v = 54 ∨ v = -54) ∧ (exreplGraph d).Reachable k (Function.update (0 : Fin d → ℤ) a v) := by
  obtain ⟨⟨a, ha⟩, hb⟩ := exrepl_mem_idx_iff'.1 hk
  obtain ⟨v, hv, hmove⟩ : ∃ v : ℤ, (v = 54 ∨ v = -54) ∧
      (exreplGraph d).Reachable k (Function.update k a v) := by
    have mv : ∀ v : ℤ, (v = 54 ∨ v = -54) → (27 ≤ k a ∧ v = 54 ∨ k a ≤ -27 ∧ v = -54) →
        (exreplGraph d).Reachable k (Function.update k a v) := fun v hv hv' ↦
      exrepl_reach_move a v _ k rfl fun r hr ↦ by
        rw [Set.mem_uIcc] at hr
        have := hb a
        exact exrepl_update_mem hb (by omega) (by omega)
    by_cases h : 27 ≤ k a
    · exact ⟨54, Or.inl rfl, mv 54 (Or.inl rfl) (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨-54, Or.inr rfl, mv (-54) (Or.inr rfl) (Or.inr ⟨by omega, rfl⟩)⟩
  refine ⟨a, v, hv, hmove.trans ?_⟩
  have := exrepl_reach_single a (Function.update k a v) (exrepl_update_bounds hb (by omega)) (by simpa)
  simpa using this

/-- Two single-coordinate indices on different axes are joined. -/
private theorem exrepl_reach_hop {a b : Fin d} (hab : a ≠ b) {u v : ℤ} (hu : u = 54 ∨ u = -54)
    (hv : v = 54 ∨ v = -54) :
    (exreplGraph d).Reachable (Function.update (0 : Fin d → ℤ) a u) (Function.update (0 : Fin d → ℤ) b v) := by
  have h0 : ∀ c : Fin d, -54 ≤ (0 : Fin d → ℤ) c ∧ (0 : Fin d → ℤ) c ≤ 54 := fun c ↦ by simp
  have hk0 := exrepl_update_bounds (a := a) h0 (r := u) (by omega)
  have h1 := exrepl_reach_move b v _ (Function.update (0 : Fin d → ℤ) a u) rfl fun r hr ↦ by
    rw [Set.mem_uIcc] at hr
    refine exrepl_update_mem hk0 (by simp [Function.update_of_ne hab.symm] at hr; omega)
      (Or.inr (Or.inr ⟨a, hab, ?_⟩))
    simp; omega
  have hk1 := exrepl_update_bounds (a := b) hk0 (r := v) (by omega)
  have h2 := exrepl_reach_move a 0 _ (Function.update (Function.update (0 : Fin d → ℤ) a u) b v) rfl fun r hr ↦ by
    rw [Set.mem_uIcc] at hr
    refine exrepl_update_mem hk1 (by simp [Function.update_of_ne hab] at hr; omega)
      (Or.inr (Or.inr ⟨b, hab.symm, ?_⟩))
    simp; omega
  refine h1.trans (h2.trans ?_)
  have : Function.update (Function.update (Function.update (0 : Fin d → ℤ) a u) b v) a 0 = Function.update (0 : Fin d → ℤ) b v := by
    funext c
    by_cases hc : c = a
    · subst hc; simp [Function.update_of_ne hab]
    · by_cases hcb : c = b
      · subst hcb; simp [Function.update_of_ne hc]
      · simp [hc, hcb]
  rw [this]

/-- For `d ≥ 2` the graph `exreplGraph d` is connected on `exreplIdx d`: any two indices of `𝒯`
are joined by a chain of neighbours (grow `|k|_∞` to `54`, move the other coordinates to `0`, and
change axes through a second coordinate fixed at `54`). -/
theorem exrepl_reachable (hd : 2 ≤ d) {k k' : Fin d → ℤ} (hk : k ∈ exreplIdx d)
    (hk' : k' ∈ exreplIdx d) : (exreplGraph d).Reachable k k' := by
  let a0 : Fin d := ⟨0, by omega⟩
  let a1 : Fin d := ⟨1, by omega⟩
  have h01 : a0 ≠ a1 := fun h ↦ by simpa [a0, a1] using congrArg Fin.val h
  have base : ∀ {k : Fin d → ℤ}, k ∈ exreplIdx d →
      (exreplGraph d).Reachable k (Function.update (0 : Fin d → ℤ) a0 54) := by
    intro k hk
    obtain ⟨a, v, hv, hr⟩ := exrepl_reach_to_single hk
    refine hr.trans ?_
    by_cases ha : a = a0
    · subst ha
      rcases hv with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact (exrepl_reach_hop h01 (Or.inr rfl) (Or.inl rfl)).trans
          (exrepl_reach_hop h01.symm (Or.inl rfl) (Or.inl rfl))
    · exact exrepl_reach_hop ha hv (Or.inl rfl)
  exact (base hk).trans (base hk').symm

/-- A function with increments bounded by `β k + β k'` along edges varies by at most `2 ∑ β`
between two vertices joined by a path. -/
private theorem exrepl_walk_bound (m β : (Fin d → ℤ) → ℝ)
    (hadj : ∀ k k', (exreplGraph d).Adj k k' → |m k - m k'| ≤ β k + β k') {u v : Fin d → ℤ}
    (p : (exreplGraph d).Walk u v) (hp : p.IsPath) (hu : u ∈ exreplIdx d) :
    |m u - m v| ≤ 2 * ∑ w ∈ p.support.toFinset, β w - β u - β v ∧
      ∀ w ∈ p.support, w ∈ exreplIdx d := by
  classical
  induction p with
  | @nil w =>
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp; linarith
    · simp at hx; subst hx; exact hu
  | @cons u w v h p ih =>
    obtain ⟨hp, hnot⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).1 hp
    obtain ⟨ih1, ih2⟩ := ih hp h.2.1
    refine ⟨?_, ?_⟩
    · have hw : w ∈ p.support.toFinset := List.mem_toFinset.2 p.start_mem_support
      rw [SimpleGraph.Walk.support_cons, List.toFinset_cons,
        Finset.sum_insert (fun hm ↦ hnot (List.mem_toFinset.1 hm))]
      have := hadj u w h
      have h3 := abs_sub_le (m u) (m w) (m v)
      linarith
    · intro x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hu
      · exact ih2 x hx

/-- The chain argument: if `|m k - m k'| ≤ β k + β k'` for adjacent indices, then
`|m k - m k'| ≤ 2 ∑_{T ∈ 𝒯} β` for any two indices (`d ≥ 2`). -/
theorem exrepl_chain_bound (hd : 2 ≤ d) (m β : (Fin d → ℤ) → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (hadj : ∀ k k', (exreplGraph d).Adj k k' → |m k - m k'| ≤ β k + β k') {k k' : Fin d → ℤ}
    (hk : k ∈ exreplIdx d) (hk' : k' ∈ exreplIdx d) :
    |m k - m k'| ≤ 2 * ∑ j ∈ exreplIdxFin d, β j := by
  classical
  obtain ⟨p, hp⟩ := (exrepl_reachable hd hk hk').exists_isPath
  obtain ⟨h1, h2⟩ := exrepl_walk_bound m β hadj p hp hk
  refine h1.trans ?_
  have : ∑ w ∈ p.support.toFinset, β w ≤ ∑ j ∈ exreplIdxFin d, β j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun w hw ↦ mem_exreplIdxFin.2 (h2 w (List.mem_toFinset.1 hw))) fun j _ _ ↦ hβ j
  linarith [hβ k, hβ k']

end IntermittentField
