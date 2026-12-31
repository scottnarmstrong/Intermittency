module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Locality
import AnomalousScaling.Prelim.CountGeo.Paths
import QuenchedIntermittency.Separation.Background.Errors.Indep

/-! # The vertices of the local lemma of Step D5.1

Step D5.1 of `sections/13-bshells.tex`: the labels of the events `A_base`, `A_unmod(r)`, `A_sh(k)` and
`A_fl(r)`, closed sets which contain the parts of the shells they observe, the count of the events and
of the neighbours, and the distances between the observed sets of two events which are not joined. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-- The events of the local lemma. -/
inductive Vertex : Type
  | base
  | unmod (r : ℤ)
  | shell (k : ℤ)
  | fluc (r : ℤ)
  deriving DecidableEq

namespace Vertex

/-- The label of an event; `q` is `n_tilt`. -/
@[expose] def label (q : ℤ) : Vertex → ℤ
  | base => q - 1
  | unmod r => r
  | shell k => k
  | fluc r => r

/-- The events which occur, for `q = n_tilt` and the window `[n, m]`. -/
@[expose] def all (L : ℕ) (q n m : ℤ) : Finset Vertex :=
  insert base ((Finset.Icc q m).image unmod ∪
    ((Finset.Icc (q - 3 * L - 4) m).image shell ∪ (Finset.Icc n m).image fluc))

/-- A set which contains the part of the shell `k` observed by the event. -/
@[expose] def read (d L : ℕ) (q : ℤ) : Vertex → ℤ → Set (Vec d)
  | base, k => {x | k ≤ q - 1 ∧ ‖x‖ ≤ (3 : ℝ) ^ (q - 1) / 2}
  | unmod r, k => {x | k ≤ r - 3 * L - 3 ∧ (3 : ℝ) ^ (r - 2 * L + 1) / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ (3 : ℝ) ^ r / 2}
  | shell j, k => {x | k = j ∧ ‖x‖ ≤ (3 : ℝ) ^ (j + 3 * L + 10) / 2}
  | fluc r, k => {x | (r - 3 * L - 3 < k ∧ k ≤ r) ∧ ‖x‖ ≤ (3 : ℝ) ^ r}

/-- Two events are joined if their labels differ by at most `6L + 20`. -/
@[expose] def Near (L : ℕ) (q : ℤ) (v w : Vertex) : Prop :=
  v.label q ≤ w.label q + (6 * L + 20) ∧ w.label q ≤ v.label q + (6 * L + 20)

instance (L : ℕ) (q : ℤ) (v w : Vertex) : Decidable (Near L q v w) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem mem_all {L : ℕ} {q n m : ℤ} {v : Vertex} : v ∈ all L q n m ↔ v = base ∨
    (∃ r, (q ≤ r ∧ r ≤ m) ∧ unmod r = v) ∨ (∃ k, (q - 3 * L - 4 ≤ k ∧ k ≤ m) ∧ shell k = v) ∨
      ∃ r, (n ≤ r ∧ r ≤ m) ∧ fluc r = v := by
  simp only [all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]

private theorem card_all_union_le (b : Vertex) (I₁ I₂ I₃ : Finset ℤ) :
    (insert b (I₁.image unmod ∪ (I₂.image shell ∪ I₃.image fluc))).card ≤
      I₁.card + I₂.card + I₃.card + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le (I₂.image shell) (I₃.image fluc)
  have h2 := Finset.card_image_le (s := I₁) (f := unmod)
  have h3 := Finset.card_image_le (s := I₂) (f := shell)
  have h4 := Finset.card_image_le (s := I₃) (f := fluc)
  omega

/-- There are at most `3N + 9L + 28 ≤ 4 (N + 10 L)` events. -/
theorem card_all_le {L : ℕ} (hL : 1 ≤ L) {n m : ℤ} {N : ℕ} (hN : m = n + N) :
    (all L (n - 3 * L - 10) n m).card ≤ 4 * (N + 10 * L) := by
  refine (card_all_union_le _ _ _ _).trans ?_
  rw [Int.card_Icc, Int.card_Icc, Int.card_Icc]
  omega

/-- An event is joined to at most `100 L` events. -/
theorem card_near_le {L : ℕ} (hL : 2 ≤ L) (q n m : ℤ) (v : Vertex) :
    ((all L q n m).filter (Near L q v)).card ≤ 100 * L := by
  have h : (all L q n m).filter (Near L q v) ⊆ insert base
      ((Finset.Icc (v.label q - (6 * L + 20)) (v.label q + (6 * L + 20))).image unmod ∪
        ((Finset.Icc (v.label q - (6 * L + 20)) (v.label q + (6 * L + 20))).image shell ∪
          (Finset.Icc (v.label q - (6 * L + 20)) (v.label q + (6 * L + 20))).image fluc)) := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hw
    generalize v.label q = c at h2 h3 ⊢
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rcases mem_all.1 h1 with h | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact .inl h
    · exact .inr (.inl ⟨r, ⟨by simp only [label] at h2 h3; omega, h3⟩, rfl⟩)
    · exact .inr (.inr (.inl ⟨r, ⟨by simp only [label] at h2 h3; omega, h3⟩, rfl⟩))
    · exact .inr (.inr (.inr ⟨r, ⟨by simp only [label] at h2 h3; omega, h3⟩, rfl⟩))
  refine (Finset.card_le_card h).trans ((card_all_union_le _ _ _ _).trans ?_)
  rw [Int.card_Icc]
  omega

theorem measurableSet_read (L : ℕ) (q : ℤ) (v : Vertex) (k : ℤ) : MeasurableSet (read d L q v k) := by
  have h (a : ℝ) : MeasurableSet {x : Vec d | ‖x‖ ≤ a} := measurableSet_le measurable_norm measurable_const
  have h' (a : ℝ) : MeasurableSet {x : Vec d | a ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  cases v with
  | base => exact (MeasurableSet.const _).inter (h _)
  | unmod r => exact (MeasurableSet.const _).inter ((h' _).inter (h _))
  | shell j => exact (MeasurableSet.const _).inter (h _)
  | fluc r => exact (MeasurableSet.const _).inter (h _)

/-- An event observes shells up to its label, on a ball of the scale of its label. -/
theorem read_subset (L : ℕ) (q : ℤ) (v : Vertex) (k : ℤ) :
    read d L q v k ⊆ {x | k ≤ v.label q ∧ ‖x‖ ≤ (3 : ℝ) ^ (v.label q + 3 * L + 10) / 2} := by
  have h (a : ℤ) : (3 : ℝ) ^ a ≤ 3 ^ (a + 3 * L + 10) / 2 := by
    rw [le_div_iff₀ two_pos]
    calc (3 : ℝ) ^ a * 2 ≤ 3 ^ a * 3 := by gcongr; norm_num
      _ = 3 ^ (a + 1) := (zpow_add_one₀ (by norm_num) a).symm
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h' (a : ℤ) : (3 : ℝ) ^ a / 2 ≤ 3 ^ (a + 3 * L + 10) / 2 :=
    (half_le_self (by positivity)).trans (h a)
  intro x hx
  cases v with
  | base => exact ⟨hx.1, hx.2.trans (h' _)⟩
  | unmod r => exact ⟨by have := hx.1; simp only [label]; omega, hx.2.2.trans (h' _)⟩
  | shell j => exact ⟨hx.1.le, hx.2⟩
  | fluc r => exact ⟨hx.1.2, hx.2.trans (h _)⟩

private theorem farSets_of_norm {a b δ : ℝ} (h : a + δ ≤ b) {U V : Set (Vec d)}
    (hU : ∀ x ∈ U, b ≤ ‖x‖) (hV : ∀ y ∈ V, ‖y‖ ≤ a) : FarSets δ U V := fun x hx y hy ↦ by
  have h1 := hU x hx
  have h2 := hV y hy
  have h3 := norm_sub_norm_le x y
  exact (by linarith : δ ≤ ‖x - y‖).trans (ShellField.norm_vec_le_vecNorm _)

/-- The event `A_unmod(r)` observes the shells far from the tilted cubes. -/
theorem farSets_unmod_tiltedSet {L : ℕ} (hL : Real.sqrt d ≤ 3 ^ L) {Z : Finset (Fin d → ℤ)}
    (hZ : siteUnion Z ⊆ cube 0 L) (S : Finset ℤ) (q r k : ℤ) :
    FarSets (Real.sqrt d * 3 ^ k) (read d L q (unmod r) k) (tiltedSet Z S k) := by
  by_cases hk : k ≤ r - 3 * L - 3
  · have h3 : (0 : ℝ) < 3 ^ k := by positivity
    refine farSets_of_norm (a := (3 : ℝ) ^ (k + L) / 2) (b := (3 : ℝ) ^ (r - 2 * L + 1) / 2) ?_
      (fun x hx ↦ hx.2.1) fun y hy ↦ ?_
    · have h1 : (3 : ℝ) ^ (r - 2 * L + 1) = 3 ^ (r - 2 * L - 3) * 81 := by
        rw [show r - 2 * L + 1 = r - 2 * L - 3 + 4 by ring, zpow_add₀ (by norm_num)]
        norm_num
      have h2 : (3 : ℝ) ^ (k + L) ≤ 3 ^ (r - 2 * L - 3) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 : Real.sqrt d * 3 ^ k ≤ 3 ^ (k + L) := by
        rw [zpow_add₀ (by norm_num), mul_comm, zpow_natCast]
        gcongr
      have h5 : (0 : ℝ) < 3 ^ (r - 2 * L - 3) := by positivity
      linarith
    · have h1 := mem_cube_iff_norm_sub_lt.1 (hZ hy.2)
      rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg h3.le, inv_mul_lt_iff₀ h3] at h1
      rw [zpow_add₀ (by norm_num), mul_div_assoc]
      exact h1.le
  · exact fun x hx ↦ absurd hx.1 hk

/-- `A_unmod(r)` and an event whose label is smaller by more than `6L + 20` observe far sets. -/
private theorem farSets_unmod {L : ℕ} (hL : Real.sqrt d ≤ 3 ^ L) {q r : ℤ} {w : Vertex}
    (h : w.label q + (6 * L + 20) < r) (k : ℤ) :
    FarSets (Real.sqrt d * 3 ^ k) (read d L q (unmod r) k) (read d L q w k) := by
  by_cases hk : k ≤ w.label q
  · refine farSets_of_norm (a := (3 : ℝ) ^ (w.label q + 3 * L + 10) / 2)
      (b := (3 : ℝ) ^ (r - 2 * L + 1) / 2) ?_ (fun x hx ↦ hx.2.1)
      fun y hy ↦ (read_subset L q w k hy).2
    have h1 : (3 : ℝ) ^ (w.label q + 3 * L + 10) * 3 ≤ 3 ^ (r - 2 * L + 1) := by
      rw [← zpow_add_one₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : Real.sqrt d * 3 ^ k ≤ 3 ^ (w.label q + 3 * L + 10) := by
      calc Real.sqrt d * 3 ^ k ≤ 3 ^ L * 3 ^ k := by gcongr
        _ = 3 ^ (L + k) := by rw [zpow_add₀ (by norm_num), zpow_natCast]
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · exact fun x _ y hy ↦ absurd (read_subset L q w k hy).1 hk

/-- Of two events which are not joined and observe the same shell, the one with the larger label is an
event `A_unmod(r)`. -/
private theorem eq_unmod {L : ℕ} {q n m : ℤ} (hqn : q ≤ n) {v w : Vertex} (hv : v ∈ all L q n m)
    (h : v.label q + (6 * L + 20) < w.label q) {k : ℤ} (hvk : (read d L q v k).Nonempty)
    (hwk : (read d L q w k).Nonempty) : ∃ r, w = unmod r := by
  obtain ⟨x, hx⟩ := hvk
  obtain ⟨y, hy⟩ := hwk
  have h1 := (read_subset L q v k hx).1
  have h2 : q - 3 * L - 4 ≤ v.label q := by
    rcases mem_all.1 hv with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
      simp only [label] <;> omega
  generalize v.label q = c at h h1 h2
  cases w with
  | base => simp only [label] at h; omega
  | unmod r => exact ⟨r, rfl⟩
  | shell j => have := hy.1; simp only [label] at h; omega
  | fluc r => have := hy.1.1; simp only [label] at h; omega

/-- The observed sets of two events which are not joined are far from each other, and one of the events
is an `A_unmod(r)` if both sets are nonempty. -/
theorem farSets_read {L : ℕ} (hL : Real.sqrt d ≤ 3 ^ L) {q n m : ℤ} (hqn : q ≤ n) {v w : Vertex}
    (hv : v ∈ all L q n m) (hw : w ∈ all L q n m) (h : ¬Near L q v w) (k : ℤ) :
    FarSets (Real.sqrt d * 3 ^ k) (read d L q v k) (read d L q w k) ∧
      ((read d L q v k).Nonempty → (read d L q w k).Nonempty →
        (∃ r, v = unmod r) ∨ ∃ r, w = unmod r) := by
  have h' : w.label q + (6 * L + 20) < v.label q ∨ v.label q + (6 * L + 20) < w.label q := by
    by_contra h1
    exact h ⟨by omega, by omega⟩
  by_cases hvk : (read d L q v k).Nonempty
  · by_cases hwk : (read d L q w k).Nonempty
    · rcases h' with h' | h'
      · obtain ⟨r, rfl⟩ := eq_unmod hqn hw h' hwk hvk
        exact ⟨farSets_unmod hL h' k, fun _ _ ↦ .inl ⟨r, rfl⟩⟩
      · obtain ⟨r, rfl⟩ := eq_unmod hqn hv h' hvk hwk
        exact ⟨(farSets_unmod hL h' k).symm, fun _ _ ↦ .inr ⟨r, rfl⟩⟩
    · exact ⟨fun x _ y hy ↦ absurd ⟨y, hy⟩ hwk, fun _ h ↦ absurd h hwk⟩
  · exact ⟨fun x hx ↦ absurd ⟨x, hx⟩ hvk, fun h ↦ absurd h hvk⟩

/-- **Independence of the events which are not joined.** Under the tilted law, the observations of an
event are independent of the joint observations of events which are not joined to it. -/
theorem indep_read_stackTilt [NeZero d] {M : ABKModel d} {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) {β : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) {L : ℕ} (hL : Real.sqrt d ≤ 3 ^ L)
    (hZ : siteUnion Z ⊆ cube 0 L) {q n m : ℤ} (hqn : q ≤ n) {v : Vertex} (hv : v ∈ all L q n m)
    (W : Finset Vertex) (hW : ∀ w ∈ W, w ∈ all L q n m ∧ ¬Near L q v w) :
    Indep (completion M.P.toMeasure (shellObs (read d L q v)))
      (completion M.P.toMeasure (shellObs fun k ↦ ⋃ w ∈ W, read d L q w k))
      (stackTilt M β Z A S) := by
  refine indep_shellObs_stackTilt hM hA hβ hβ₁ S (measurableSet_read L q v)
    (fun k ↦ .biUnion W.countable_toSet fun w _ ↦ measurableSet_read L q w k) (fun k x hx y hy ↦ ?_)
    fun k ↦ ?_
  · obtain ⟨w, hw, hy⟩ := Set.mem_iUnion₂.1 hy
    exact (farSets_read hL hqn hv (hW w hw).1 (hW w hw).2 k).1 x hx y hy
  · by_cases hvu : ∃ r, v = unmod r
    · obtain ⟨r, rfl⟩ := hvu
      exact .inl (farSets_unmod_tiltedSet hL hZ S q r k)
    · by_cases hvk : (read d L q v k).Nonempty
      · refine .inr fun y hy ↦ ?_
        obtain ⟨w, hw, hy⟩ := Set.mem_iUnion₂.1 hy
        obtain ⟨r, rfl⟩ := ((farSets_read hL hqn hv (hW w hw).1 (hW w hw).2 k).2 hvk ⟨y, hy⟩).resolve_left
          hvu
        exact farSets_unmod_tiltedSet hL hZ S q r k y hy
      · exact .inl fun x hx ↦ absurd ⟨x, hx⟩ hvk

end Vertex

end QuenchedIntermittency.ShellTiltLaw
