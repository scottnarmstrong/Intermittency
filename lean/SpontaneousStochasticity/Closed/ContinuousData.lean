module

public import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Closed.DataStability
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Stability for continuous cube data

The essential-supremum estimates for bounded classes apply to the continuous
representatives and hence to approximation in the closed-cube sup norm.
-/

public section

namespace SpontaneousStochasticity.Closed

open DivergenceFormProcess.Form Homogenization MeasureTheory Pairing Resolvent Set
open ZeroTraceSobolev

private theorem closed_forall₂_ofFn {α β : Type*} {R : α → β → Prop} {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.Forall₂.nil]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun i => h i.succ))

private theorem closed_continuousMap_norm_le_of_ae {d : ℕ} {Q : Set (Vec d)}
    [CompactSpace (closure Q)] (hQ : IsOpen Q) (v : C(closure Q, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volume.restrict Q, |pairingClosedMapExtension v x| ≤ C) :
    ‖v‖ ≤ C := by
  classical
  let w := pairingClosedMapExtension v
  have hw : ContinuousOn w (closure Q) := continuousOn_pairingClosedMapExtension v
  have hmin : ContinuousOn (fun x => min |w x| C) (closure Q) :=
    hw.abs.inf' continuousOn_const
  have hae : (fun x => min |w x| C) =ᵐ[volume.restrict Q] (fun x => |w x|) :=
    h.mono (fun _ hx => min_eq_left hx)
  have he := Measure.eqOn_open_of_ae_eq hae hQ (hmin.mono subset_closure) (hw.abs.mono subset_closure)
  apply (ContinuousMap.norm_le _ hC).mpr
  intro x
  have hx := min_eq_left_iff.mp
    (he.of_subset_closure hmin hw.abs subset_closure (Subset.rfl : closure Q ⊆ closure Q) x.2)
  simpa only [w, pairingClosedMapExtension, dite_eq_left x.2, Real.norm_eq_abs] using hx

/-- The iterate on a nonempty tuple of continuous loads, with its discounts. -/
@[expose] noncomputable def closedCubeContinuousIterate {d : ℕ} [NeZero d] {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (nu : Ioi (0 : ℝ)) {k : ℕ}
    (p : Fin (k + 1) → Ioi (0 : ℝ) × C(closure (openCube z r), ℝ)) :
    C(closure (openCube z r), ℝ) :=
  killedIteratedResolventRep hd hg j z hr nu (p 0).1 (closedCubeContinuousLoad z r (p 0).2)
    (List.ofFn fun i : Fin k => ((p i.succ).1, closedCubeContinuousLoad z r (p i.succ).2))

/-- The sup norm of the change in a continuous iterate is uniformly bounded
by the pairwise errors of its discounts and continuous loads. -/
theorem closedCubeContinuousIterate_stability {d : ℕ} [NeZero d] {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (nu : Ioi (0 : ℝ)) {k : ℕ} :
    let Q := openCube z r
    let hQ := killed_openCube_domain z r
    letI : CompactSpace (closure Q) :=
      isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
    ∀ (p q : Fin (k + 1) → Ioi (0 : ℝ) × C(closure Q, ℝ)) {b D δ η : ℝ},
      0 < b → 0 ≤ D → 0 ≤ δ → 0 ≤ η →
      (∀ i, b ≤ ((p i).1 : ℝ) ∧ b ≤ ((q i).1 : ℝ) ∧ |((q i).1 : ℝ) - (p i).1| ≤ η ∧
        ‖(p i).2‖ ≤ D ∧ ‖(q i).2‖ ≤ D ∧ ‖(p i).2 - (q i).2‖ ≤ δ) →
      let K := max 1 (b⁻¹ * D)
      let E := b⁻¹ * δ + η * (b⁻¹ * (b⁻¹ * D))
      ‖closedCubeContinuousIterate hd hg j z hr nu p -
        closedCubeContinuousIterate hd hg j z hr nu q‖ ≤ ((k + 1 : ℕ) : ℝ) * K ^ (k + 1) * E := by
  intro Q hQ p q b D δ η hb hD hδ hη h
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let P (p : Ioi (0 : ℝ) × C(closure Q, ℝ)) := (p.1, closedCubeContinuousLoad z r p.2)
  let L (p : Fin (k + 1) → Ioi (0 : ℝ) × C(closure Q, ℝ)) := List.ofFn (P ∘ p)
  have hh (i : Fin (k + 1)) :
      b ≤ ((P (p i)).1 : ℝ) ∧ b ≤ ((P (q i)).1 : ℝ) ∧
        |((P (q i)).1 : ℝ) - (P (p i)).1| ≤ η ∧
        ∀ᵐ x ∂volume.restrict Q,
          |(P (p i)).2.1 x| ≤ D ∧ |(P (q i)).2.1 x| ≤ D ∧
            |(P (p i)).2.1 x - (P (q i)).2.1 x| ≤ δ := by
    obtain ⟨hl, hl', hη', hD₁, hD₂, hδ'⟩ := h i
    refine ⟨hl, hl', hη', ?_⟩
    classical
    filter_upwards [closedCubeContinuousLoad_ae z r (p i).2,
      closedCubeContinuousLoad_ae z r (q i).2, ae_restrict_mem hQ.isOpen.measurableSet] with x hx hx' hxQ
    change |(closedCubeContinuousLoad z r (p i).2).1 x| ≤ D ∧
      |(closedCubeContinuousLoad z r (q i).2).1 x| ≤ D ∧
      |(closedCubeContinuousLoad z r (p i).2).1 x - (closedCubeContinuousLoad z r (q i).2).1 x| ≤ δ
    have hcl : x ∈ closure (openCube z r) := subset_closure hxQ
    rw [hx, hx', pairingClosedMapExtension, pairingClosedMapExtension]
    rw [dite_eq_left hcl, dite_eq_left hcl]
    exact ⟨(by simpa only [Real.norm_eq_abs] using ((p i).2.norm_coe_le_norm ⟨x, subset_closure hxQ⟩).trans hD₁),
      (by simpa only [Real.norm_eq_abs] using ((q i).2.norm_coe_le_norm ⟨x, subset_closure hxQ⟩).trans hD₂),
      (by simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        (((p i).2 - (q i).2).norm_coe_le_norm ⟨x, subset_closure hxQ⟩).trans hδ')⟩
  have hclass := closedCube_finiteIterate_data_stability hg j z r nu hb hD hδ hη
    (L p) (L q) (closed_forall₂_ofFn (P ∘ p) (P ∘ q) hh)
  let K := max 1 (b⁻¹ * D)
  let E := b⁻¹ * δ + η * (b⁻¹ * (b⁻¹ * D))
  let C := ((k + 1 : ℕ) : ℝ) * K ^ (k + 1) * E
  let U := closedCubeContinuousIterate hd hg j z hr nu p
  let V := closedCubeContinuousIterate hd hg j z hr nu q
  have hrep (p : Fin (k + 1) → Ioi (0 : ℝ) × C(closure Q, ℝ)) :
      ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q,
        killedFiniteIterateL2 hg j z r nu (L p) x =
          closedCubeContinuousIterate hd hg j z hr nu p ⟨x, hx⟩ := by
    have h' := (killedIteratedResolventRep_spec hd hg j z hr nu (p 0).1 (P (p 0)).2
      (List.ofFn fun i : Fin k => P (p i.succ))).2
    simpa only [L, List.ofFn_succ, Function.comp_apply, killedFiniteIterateL2,
      closedCubeContinuousIterate, P] using h'
  have hC : 0 ≤ C := by
    dsimp only [C, E]
    have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
    positivity
  change ‖U - V‖ ≤ C
  apply closed_continuousMap_norm_le_of_ae hQ.isOpen _ hC
  classical
  filter_upwards [hclass, hrep p, hrep q, ae_restrict_mem hQ.isOpen.measurableSet] with x hx hU hV hxQ
  rw [pairingClosedMapExtension, dite_eq_left (subset_closure hxQ), ContinuousMap.sub_apply,
    ← hU (subset_closure hxQ), ← hV (subset_closure hxQ)]
  simpa only [L, List.length_ofFn] using hx.2.2

end SpontaneousStochasticity.Closed
