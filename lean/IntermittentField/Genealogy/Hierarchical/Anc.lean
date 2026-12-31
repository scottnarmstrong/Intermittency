module

public import IntermittentField.Frozen.Defs.SamplingTree
public import Mathlib.MeasureTheory.Integral.Marginal
public import MatrixChaos.Frozen.Defs.IsTreeData
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Ancestors, reference points and the last common ancestor of a sampling tree (`06:108-118`)

`IsAnc S u v` says that `u` is `v` or an ancestor of `v`; the scales strictly increase towards the root.
For increments `ω`, `pts S ω v` is the point of `v` (`pts root = ω root`, `pts w = pts (parent w) + ω w`); it
is linear with coefficient one in the coordinates of the ancestors of `v` (`pts_split`). A coordinate of a
product measure can be integrated out last (`gnhier_lintegral_update`). `meet S v w` is the common ancestor
of `v` and `w` of least scale, and `λ_{vw} = λ(v ∧ w)` satisfies (e.tree.data) (`06:109-110`). -/

public section

open MeasureTheory Function
open scoped ENNReal

namespace IntermittentField

variable {d V : ℕ}

namespace SamplingTree

/-- `u` is `v` or an ancestor of `v`. -/
@[expose] def IsAnc (S : SamplingTree d V) (u v : Fin V) : Prop := ∃ k : ℕ, S.parent^[k] v = u

theorem gnhier_iterate_root (S : SamplingTree d V) (k : ℕ) : S.parent^[k] S.root = S.root :=
  Function.iterate_fixed S.parent_root k

theorem gnhier_scale_le_parent (S : SamplingTree d V) (v : Fin V) :
    S.scale v ≤ S.scale (S.parent v) := by
  by_cases h : v = S.root
  · subst h; rw [S.parent_root]
  · exact (S.scale_lt v h).le

theorem gnhier_isAnc_refl (S : SamplingTree d V) (v : Fin V) : S.IsAnc v v := ⟨0, rfl⟩

theorem gnhier_isAnc_root (S : SamplingTree d V) (v : Fin V) : S.IsAnc S.root v := S.reach_root v

theorem gnhier_isAnc_parent (S : SamplingTree d V) (v : Fin V) : S.IsAnc (S.parent v) v := ⟨1, rfl⟩

theorem gnhier_isAnc_trans (S : SamplingTree d V) {a b c : Fin V} (h1 : S.IsAnc a b)
    (h2 : S.IsAnc b c) : S.IsAnc a c := by
  obtain ⟨j, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨j + k, by rw [Function.iterate_add_apply]⟩

theorem gnhier_isAnc_chain (S : SamplingTree d V) {a b v : Fin V} (h1 : S.IsAnc a v)
    (h2 : S.IsAnc b v) : S.IsAnc a b ∨ S.IsAnc b a := by
  obtain ⟨j, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  rcases le_total j k with h | h
  · right
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨i, by rw [add_comm, Function.iterate_add_apply]⟩
  · left
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨i, by rw [add_comm, Function.iterate_add_apply]⟩

theorem gnhier_isAnc_scale_le (S : SamplingTree d V) {u v : Fin V} (h : S.IsAnc u v) :
    S.scale v ≤ S.scale u := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (S.gnhier_scale_le_parent v).trans (ih)

theorem gnhier_isAnc_scale_lt (S : SamplingTree d V) {u v : Fin V} (h : S.IsAnc u v) (hne : u ≠ v) :
    S.scale v < S.scale u := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing v with
  | zero => exact absurd hk.symm hne
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hv : v ≠ S.root := by
      rintro rfl
      rw [S.parent_root] at hk
      exact hne (by rw [← hk, S.gnhier_iterate_root])
    by_cases hp : S.parent v = u
    · exact hp ▸ S.scale_lt v hv
    · exact (S.scale_lt v hv).trans (ih (fun h ↦ hp h.symm) hk)

theorem gnhier_isAnc_antisymm (S : SamplingTree d V) {a b : Fin V} (h1 : S.IsAnc a b)
    (h2 : S.IsAnc b a) : a = b := by
  by_contra h
  exact lt_asymm (S.gnhier_isAnc_scale_lt h1 h) (S.gnhier_isAnc_scale_lt h2 (Ne.symm h))

theorem gnhier_isAnc_of_ne (S : SamplingTree d V) {w v : Fin V} (h : S.IsAnc w v) (hne : w ≠ v) :
    S.IsAnc w (S.parent v) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact (hne hk.symm).elim
  | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩

/-- Induction along the tree from the root. -/
theorem gnhier_induction (S : SamplingTree d V) {P : Fin V → Prop} (hroot : P S.root)
    (hstep : ∀ v, v ≠ S.root → P (S.parent v) → P v) : ∀ v, P v := by
  have : ∀ k v, S.parent^[k] v = S.root → P v := by
    intro k
    induction k with
    | zero => intro v hv; have : v = S.root := hv; subst this; exact hroot
    | succ k ih =>
      intro v hv
      by_cases h : v = S.root
      · exact h ▸ hroot
      · exact hstep v h (ih _ (by rwa [Function.iterate_succ_apply] at hv))
  intro v
  obtain ⟨k, hk⟩ := S.reach_root v
  exact this k v hk

/-- The point of `v` for the increments `ω`. -/
noncomputable def pts (S : SamplingTree d V) (ω : Fin V → Fin d → ℝ) (v : Fin V) : Fin d → ℝ :=
  if v = S.root then ω v else pts S ω (S.parent v) + ω v
termination_by (S.outer - S.scale v).toNat
decreasing_by
  have := S.scale_lt v ‹_›
  have := S.scale_le (S.parent v)
  omega

theorem gnhier_pts_root (S : SamplingTree d V) (ω : Fin V → Fin d → ℝ) :
    S.pts ω S.root = ω S.root := by
  rw [pts]; simp

theorem gnhier_pts_of_ne (S : SamplingTree d V) (ω : Fin V → Fin d → ℝ) {v : Fin V}
    (h : v ≠ S.root) : S.pts ω v = S.pts ω (S.parent v) + ω v := by
  rw [pts]; simp [h]

theorem gnhier_measurable_pts (S : SamplingTree d V) (v : Fin V) :
    Measurable fun ω : Fin V → Fin d → ℝ ↦ S.pts ω v := by
  induction v using S.gnhier_induction with
  | hroot => simp only [gnhier_pts_root]; exact measurable_pi_apply _
  | hstep v hv ih =>
    simp only [S.gnhier_pts_of_ne _ hv]
    exact ih.add (measurable_pi_apply _)
  
theorem gnhier_pts_update_of_not_isAnc (S : SamplingTree d V) (ω : Fin V → Fin d → ℝ) (w : Fin V)
    (b : Fin d → ℝ) {v : Fin V} (h : ¬ S.IsAnc w v) :
    S.pts (update ω w b) v = S.pts ω v := by
  induction v using S.gnhier_induction with
  | hroot =>
    rw [gnhier_pts_root, gnhier_pts_root, update_of_ne]
    rintro rfl
    exact h (S.gnhier_isAnc_refl _)
  | hstep v hv ih =>
    rw [S.gnhier_pts_of_ne _ hv, S.gnhier_pts_of_ne _ hv, ih, update_of_ne]
    · intro hp; exact h (hp ▸ S.gnhier_isAnc_refl _)
    · exact fun h' ↦ h (S.gnhier_isAnc_trans h' (S.gnhier_isAnc_parent v))

theorem gnhier_pts_split (S : SamplingTree d V) (ω : Fin V → Fin d → ℝ) {w v : Fin V}
    (h : S.IsAnc w v) : S.pts ω v = S.pts (update ω w 0) v + ω w := by
  induction v using S.gnhier_induction with
  | hroot =>
    obtain ⟨k, hk⟩ := h
    rw [S.gnhier_iterate_root] at hk
    subst hk
    rw [gnhier_pts_root, gnhier_pts_root, update_self, zero_add]
  | hstep v hv ih =>
    rw [S.gnhier_pts_of_ne _ hv, S.gnhier_pts_of_ne _ hv]
    by_cases hw : w = v
    · subst hw
      have hn : ¬ S.IsAnc w (S.parent w) := fun h' ↦
        absurd (S.scale_lt w hv) (not_lt.2 (S.gnhier_isAnc_scale_le h'))
      rw [S.gnhier_pts_update_of_not_isAnc _ _ _ hn, update_self]
      abel
    · rw [ih (S.gnhier_isAnc_of_ne h hw), update_of_ne (Ne.symm hw)]
      abel

end SamplingTree

theorem gnhier_lintegral_update {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (i : ι) {F : (ι → E) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F ω ∂Measure.pi ν = ∫⁻ ω, ∫⁻ b, F (update ω i b) ∂ν i ∂Measure.pi ν := by
  have hG : Measurable fun ω ↦ ∫⁻ b, F (update ω i b) ∂ν i := by
    simp_rw [← lmarginal_singleton]; exact hF.lmarginal ν
  refine lintegral_eq_of_lmarginal_eq {i} hF hG ?_
  simp_rw [lmarginal_singleton (μ := ν)]
  funext ω
  simp [update_idem]

namespace SamplingTree

open Classical in
/-- The last common ancestor `v ∧ w`: a common ancestor of least scale. -/
@[expose] noncomputable def meet (S : SamplingTree d V) (v w : Fin V) : Fin V :=
  (Finset.exists_min_image (Finset.univ.filter fun u ↦ S.IsAnc u v ∧ S.IsAnc u w) S.scale
    ⟨S.root, by simp [S.gnhier_isAnc_root]⟩).choose

theorem gnhier_meet_spec (S : SamplingTree d V) (v w : Fin V) :
    S.IsAnc (S.meet v w) v ∧ S.IsAnc (S.meet v w) w ∧
      ∀ u, S.IsAnc u v → S.IsAnc u w → S.IsAnc u (S.meet v w) := by
  classical
  obtain ⟨hmem, hmin⟩ := (Finset.exists_min_image (Finset.univ.filter fun u ↦ S.IsAnc u v ∧
    S.IsAnc u w) S.scale ⟨S.root, by simp [S.gnhier_isAnc_root]⟩).choose_spec
  have hmem := (Finset.mem_filter.1 hmem).2
  refine ⟨hmem.1, hmem.2, fun u hu1 hu2 ↦ ?_⟩
  rcases S.gnhier_isAnc_chain hu1 hmem.1 with h | h
  · exact h
  · by_cases hne : S.meet v w = u
    · exact hne ▸ S.gnhier_isAnc_refl _
    · exact absurd (hmin u (by simp [hu1, hu2])) (not_le.2 (S.gnhier_isAnc_scale_lt h hne))

theorem gnhier_meet_self (S : SamplingTree d V) (v : Fin V) : S.meet v v = v := by
  obtain ⟨h1, -, h3⟩ := S.gnhier_meet_spec v v
  exact S.gnhier_isAnc_antisymm h1 (h3 v (S.gnhier_isAnc_refl v) (S.gnhier_isAnc_refl v))

/-- `v ∧ w` satisfies (e.tree.data) for `λ` nondecreasing down the tree. -/
theorem gnhier_isTreeData (S : SamplingTree d V) {lam : Fin V → ℝ}
    (hmono : ∀ u v, S.IsAnc u v → lam u ≤ lam v) (hnn : ∀ v, 0 ≤ lam v) :
    MatrixChaos.IsTreeData lam (fun v w ↦ lam (S.meet v w)) := by
  intro i j k
  obtain ⟨hij1, hij2, hij3⟩ := S.gnhier_meet_spec i j
  obtain ⟨hjk1, hjk2, hjk3⟩ := S.gnhier_meet_spec j k
  obtain ⟨hik1, hik2, hik3⟩ := S.gnhier_meet_spec i k
  obtain ⟨hji1, hji2, hji3⟩ := S.gnhier_meet_spec j i
  refine ⟨by simp only [S.gnhier_meet_self], hnn _, le_antisymm (hmono _ _ (hji3 _ hij2 hij1))
    (hmono _ _ (hij3 _ hji2 hji1)), le_min (hmono _ _ hij1) (hmono _ _ hij2), ?_⟩
  rcases S.gnhier_isAnc_chain hij2 hjk1 with h | h
  · exact (min_le_left _ _).trans (hmono _ _ (hik3 _ hij1 (S.gnhier_isAnc_trans h hjk2)))
  · exact (min_le_right _ _).trans (hmono _ _ (hik3 _ (S.gnhier_isAnc_trans h hij1) hjk2))

/-- The supremum over the common ancestors is attained at `v ∧ w`. -/
theorem gnhier_iSup_eq_meet (S : SamplingTree d V) {lam : Fin V → ℝ}
    (hmono : ∀ u v, S.IsAnc u v → lam u ≤ lam v) (v w : Fin V) :
    (⨆ u : {u : Fin V // (∃ k : ℕ, S.parent^[k] v = u) ∧ ∃ k : ℕ, S.parent^[k] w = u}, lam u) =
      lam (S.meet v w) := by
  obtain ⟨h1, h2, h3⟩ := S.gnhier_meet_spec v w
  have : Nonempty {u : Fin V // (∃ k : ℕ, S.parent^[k] v = u) ∧ ∃ k : ℕ, S.parent^[k] w = u} :=
    ⟨⟨_, h1, h2⟩⟩
  exact le_antisymm (ciSup_le fun u ↦ hmono _ _ (h3 _ u.2.1 u.2.2))
    (le_ciSup (f := fun u : {u : Fin V // (∃ k : ℕ, S.parent^[k] v = u) ∧
      ∃ k : ℕ, S.parent^[k] w = u} ↦ lam u) (Set.finite_range _).bddAbove ⟨_, h1, h2⟩)

end SamplingTree

end IntermittentField
