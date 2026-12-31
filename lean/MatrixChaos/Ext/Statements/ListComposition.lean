module

public import MatrixChaos.Ext.Statements.SmallField
import MatrixChaos.Ext.Statements.TwoMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-! # The second-order expansion of a composition of random maps

Step 2 of the proof of Lemma 3.5: for random maps `Φ k ε` with an expansion
`Φ k ε = id + ε σ k c₀ ψ k + …`, the composition over a list of indices is, up to `o(ε²)` in every
`L^p(P; C^0(K))`, the identity plus the sum of the increments `Φ k ε - id` plus
`ε² ∑ σ k σ m c₀² Dψ k ψ m`, the sum over the pairs of the list with `k` on the left of `m`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatrixChaos

variable {Ω E κ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The composition of the maps `Φ k`, `k ∈ l`, the head of the list on the outside. -/
@[expose] def listComp {E κ : Type*} (Φ : κ → E → E) (l : List κ) : E → E :=
  l.foldr (fun k U => Φ k ∘ U) id

/-- The first-order field `∑ σ m c₀ ψ m` of a composition. -/
@[expose] def firstField (σ : κ → ℝ) (c₀ : ℝ) (ψ : κ → Ω → E → E) (l : List κ) (ω : Ω) (x : E) : E :=
  (l.map fun m => (σ m * c₀) • ψ m ω x).sum

omit [MeasurableSpace Ω] in
/-- The second-order field of a composition. -/
@[expose] noncomputable def secondField (σ : κ → ℝ) (c₀ : ℝ) (ψ : κ → Ω → E → E) :
    List κ → Ω → E → E
  | [], _, _ => 0
  | k :: l, ω, x => secondField σ c₀ ψ l ω x + (σ k * c₀) • fderiv ℝ (ψ k ω) x (firstField σ c₀ ψ l ω x)

variable [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {D : Set E} {σ : κ → ℝ}
  {c₀ : ℝ} {ψ : κ → Ω → E → E} {Φ : κ → ℝ → Ω → E → E}

theorem firstField_field_moments (hψ : ∀ k, IsC1RandomField P D (ψ k)) (l : List κ) :
    IsRandomField D (firstField σ c₀ ψ l) ∧ HasLocalMoments P D (firstField σ c₀ ψ l) := by
  induction l with
  | nil =>
    refine ⟨.of_deterministic continuousOn_const, fun K _ _ p hp => ?_⟩
    have hp0 : 0 < p := by linarith
    simp [firstField, lpSize, supNormOn, ENNReal.zero_rpow_of_pos hp0, hp0]
  | cons k l ih =>
    have h := (hψ k).field.const_smul (σ k * c₀)
    have h' := (hψ k).moments.const_smul (hψ k).field (σ k * c₀)
    have e : firstField σ c₀ ψ (k :: l) = fun ω x => (σ k * c₀) • ψ k ω x + firstField σ c₀ ψ l ω x := by
      funext ω x; simp [firstField]
    rw [e]
    exact ⟨h.add ih.1, h'.add ih.2 h ih.1⟩

theorem isRandomSelfMap_listComp {Φ : κ → Ω → E → E} (hΦ : ∀ k, IsRandomSelfMap D (Φ k)) (l : List κ) :
    IsRandomSelfMap D fun ω => listComp (fun k => Φ k ω) l := by
  induction l with
  | nil => exact ⟨.of_deterministic continuousOn_id, fun ω => mapsTo_id D⟩
  | cons k l ih =>
    exact ⟨⟨fun ω => ((hΦ k).field.continuousOn ω).comp (ih.field.continuousOn ω) (ih.mapsTo ω),
      fun x hx => (hΦ k).field.stronglyMeasurable_comp (ih.field.stronglyMeasurable x hx)
        fun ω => ih.mapsTo ω hx⟩, fun ω => ((hΦ k).mapsTo ω).comp (ih.mapsTo ω)⟩

variable (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hψ : ∀ k, IsC1RandomField P D (ψ k))
  (hΦ : ∀ᶠ ε in 𝓝[>] 0, ∀ k, IsRandomSelfMap D (Φ k ε))
  (hexp : ∀ k, ∀ K ⊆ D, IsCompact K → ∀ p : ℝ, 1 ≤ p →
    FirstOrderExpansion P K p (σ k) c₀ (ψ k) (Φ k) ∨ SecondOrderExpansion P D K p (σ k) c₀ (ψ k) (Φ k))

include hD hDb hψ hΦ hexp

/-- The increment of the outer map along the composition of the others. -/
private theorem smallField_step (k : κ) (l : List κ)
    (h1 : ∀ K ⊆ D, IsCompact K → ∀ p : ℝ, 1 ≤ p → SmallField P K p fun ε ω x =>
      ε⁻¹ • (listComp (fun k => Φ k ε ω) l x - x) - firstField σ c₀ ψ l ω x)
    {K : Set E} (hKD : K ⊆ D) (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p) :
    SmallField P K p fun ε ω x => (ε ^ 2)⁻¹ •
      ((Φ k ε ω (listComp (fun k => Φ k ε ω) l x) - listComp (fun k => Φ k ε ω) l x)
        - (Φ k ε ω x - x)) - (σ k * c₀) • fderiv ℝ (ψ k ω) x (firstField σ c₀ ψ l ω x) := by
  obtain ⟨hS, hSm⟩ := firstField_field_moments (σ := σ) (c₀ := c₀) hψ l
  refine ⟨?_, lpSmall_two_maps (Y := fun ε ω => listComp (fun k => Φ k ε ω) l) hD hDb (hψ k)
    (hΦ.mono fun _ h => h k) (hexp k) (hΦ.mono fun _ h => isRandomSelfMap_listComp h l) hS hSm hK hKD
    (fun q hq => (h1 K hKD hK q hq).small) hp⟩
  filter_upwards [hΦ] with ε h
  have hid : IsRandomField D fun (_ : Ω) (x : E) => x := .of_deterministic continuousOn_id
  exact (((((isRandomSelfMap_listComp h (k :: l)).field.sub (isRandomSelfMap_listComp h l).field).sub
    ((h k).field.sub hid)).const_smul _).sub
      (((hψ k).field_fderiv_apply hD hS).const_smul _)).mono hKD

/-- The first-order expansion of a composition. -/
theorem smallField_listComp_first (l : List κ) {K : Set E} (hKD : K ⊆ D) (hK : IsCompact K) {p : ℝ}
    (hp : 1 ≤ p) : SmallField P K p fun ε ω x =>
      ε⁻¹ • (listComp (fun k => Φ k ε ω) l x - x) - firstField σ c₀ ψ l ω x := by
  induction l generalizing K p with
  | nil => simpa [listComp, firstField] using SmallField.zero hp
  | cons k l ih =>
    obtain ⟨hS, hSm⟩ := firstField_field_moments (σ := σ) (c₀ := c₀) hψ l
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 := (smallField_step hD hDb hψ hΦ hexp k l (fun K hKD hK p hp => ih hKD hK hp) hKD hK
      hp).smul (c := fun ε => ε) hp ENNReal.one_ne_top
        ((by simpa using h0.enorm : Tendsto (fun ε : ℝ => ‖ε‖ₑ) (𝓝[>] 0) (𝓝 0)).eventually_le_const
          zero_lt_one)
    have hf := ((hψ k).field_fderiv_apply hD hS).const_smul (σ k * c₀)
    have h2 := SmallField.of_tendsto_zero (P := P) (hf.mono hKD) hp
      (((hψ k).moments_fderiv_apply hD hS hSm).const_smul ((hψ k).field_fderiv_apply hD hS)
        (σ k * c₀) K hKD hK p hp) h0
    have h3 := smallField_firstOrder hD hKD hK hp (hψ k) (hΦ.mono fun _ h => h k)
      (hexp k K hKD hK p hp)
    refine (((ih hKD hK hp).add h3 hp).add (h1.add h2 hp) hp).congr hp ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε ω x _
    have hε' : ε ≠ 0 := (mem_Ioi.1 hε).ne'
    have e : ε • (ε ^ 2)⁻¹ • ((Φ k ε ω (listComp (fun k => Φ k ε ω) l x)
        - listComp (fun k => Φ k ε ω) l x) - (Φ k ε ω x - x))
        = ε⁻¹ • ((Φ k ε ω (listComp (fun k => Φ k ε ω) l x)
        - listComp (fun k => Φ k ε ω) l x) - (Φ k ε ω x - x)) := by
      rw [smul_smul]; congr 1; field_simp
    rw [smul_sub ε, e]
    simp only [listComp, List.foldr_cons, Function.comp_apply, firstField, List.map_cons, List.sum_cons]
    module

/-- **The second-order expansion of a composition** (Step 2 of the proof of Lemma 3.5). -/
theorem smallField_listComp_second (l : List κ) {K : Set E} (hKD : K ⊆ D) (hK : IsCompact K) {p : ℝ}
    (hp : 1 ≤ p) : SmallField P K p fun ε ω x =>
      (ε ^ 2)⁻¹ • (listComp (fun k => Φ k ε ω) l x - x - (l.map fun m => Φ m ε ω x - x).sum)
        - secondField σ c₀ ψ l ω x := by
  induction l with
  | nil => simpa [listComp, secondField] using SmallField.zero hp
  | cons k l ih =>
    refine (ih.add (smallField_step hD hDb hψ hΦ hexp k l (fun K hKD hK p hp =>
      smallField_listComp_first hD hDb hψ hΦ hexp l hKD hK hp) hKD hK hp) hp).congr hp
      (Eventually.of_forall fun ε ω x _ => ?_)
    simp only [listComp, List.foldr_cons, Function.comp_apply, secondField, List.map_cons, List.sum_cons]
    module

end MatrixChaos
