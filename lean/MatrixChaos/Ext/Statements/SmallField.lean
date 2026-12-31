module

public import MatrixChaos.Ext.Statements.Expansion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Module

/-! # Random fields which tend to zero in `L^p(P; C^0(K))`

The rules for sums and multiples of such families, the moments of `Dψ χ`, and the first-order limit
`ε⁻¹ (Φ ε - id) → s c₀ ψ` under either hypothesis of Lemma 3.5.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatrixChaos

/-- The random fields `F ε` on `K` tend to zero in `L^p(P; C^0(K))` as `ε ↓ 0`. -/
structure SmallField {Ω E V : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [NormedAddCommGroup V]
    (P : Measure Ω) (K : Set E) (p : ℝ) (F : ℝ → Ω → E → V) : Prop where
  field : ∀ᶠ ε in 𝓝[>] 0, IsRandomField K (F ε)
  small : LpSmall P (𝓝[>] 0) p fun ε ω => supNormOn K (F ε ω)

variable {Ω E V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Measure Ω} {K : Set E} {p : ℝ}

namespace SmallField

variable {F G : ℝ → Ω → E → V}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ V] in
theorem congr (hF : SmallField P K p F) (hp : 1 ≤ p)
    (h : ∀ᶠ ε in 𝓝[>] 0, ∀ ω, ∀ x ∈ K, G ε ω x = F ε ω x) : SmallField P K p G :=
  ⟨by filter_upwards [hF.field, h] with ε h1 h2 using h1.congr h2,
    hF.small.mono (by linarith) (h.mono fun ε h1 ω => (supNormOn_congr (h1 ω)).le)⟩

omit [NormedSpace ℝ V] in
theorem add (hF : SmallField P K p F) (hG : SmallField P K p G) (hp : 1 ≤ p) :
    SmallField P K p fun ε ω x => F ε ω x + G ε ω x :=
  ⟨by filter_upwards [hF.field, hG.field] with ε h1 h2 using h1.add h2,
    (hF.small.add hG.small hp (hF.field.mono fun _ h => h.measurable_supNormOn)
      (hG.field.mono fun _ h => h.measurable_supNormOn)).mono (by linarith)
      (Eventually.of_forall fun _ _ => supNormOn_add_le)⟩

theorem smul (hF : SmallField P K p F) (hp : 1 ≤ p) {c : ℝ → ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hc : ∀ᶠ ε in 𝓝[>] 0, ‖c ε‖ₑ ≤ C) : SmallField P K p fun ε ω x => c ε • F ε ω x :=
  ⟨hF.field.mono fun _ h => h.const_smul _,
    (hF.small.const_mul (by linarith) hC hc
      (hF.field.mono fun _ h => h.measurable_supNormOn)).mono (by linarith)
      (Eventually.of_forall fun _ _ => supNormOn_const_smul_le _)⟩

theorem const_smul (hF : SmallField P K p F) (hp : 1 ≤ p) (c : ℝ) :
    SmallField P K p fun ε ω x => c • F ε ω x :=
  hF.smul hp (enorm_ne_top (x := c)) (Eventually.of_forall fun _ => le_rfl)

theorem of_tendsto_zero {f : Ω → E → V} (hf : IsRandomField K f) (hp : 1 ≤ p)
    (hm : lpSize P p (fun ω => supNormOn K (f ω)) ≠ ∞) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) :
    SmallField P K p fun ε ω x => c ε • f ω x :=
  ⟨Eventually.of_forall fun _ => hf.const_smul _,
    ((LpBdd.of_const hm).small_const_mul (by linarith) (by simpa using hc.enorm)
      (Eventually.of_forall fun _ => hf.measurable_supNormOn)).mono (by linarith)
      (Eventually.of_forall fun _ _ => supNormOn_const_smul_le _)⟩

theorem zero (hp : 1 ≤ p) : SmallField P K p fun _ _ _ => (0 : V) := by
  have h : lpSize P p (fun _ : Ω => supNormOn K fun _ : E => (0 : V)) ≠ ∞ := by
    have hp0 : 0 < p := by linarith
    simp [lpSize, supNormOn, ENNReal.zero_rpow_of_pos hp0, hp0]
  simpa using of_tendsto_zero (P := P) (.of_deterministic continuousOn_const) hp h
    (tendsto_const_nhds (x := (0 : ℝ)))

theorem sum {ι : Type*} (t : Finset ι) {F : ι → ℝ → Ω → E → V} (hp : 1 ≤ p)
    (h : ∀ i ∈ t, SmallField P K p (F i)) : SmallField P K p fun ε ω x => ∑ i ∈ t, F i ε ω x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero hp
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hp

end SmallField

private theorem tendsto_id_zero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

variable {D : Set E}

omit [NormedSpace ℝ V] in
theorem HasLocalMoments.add [IsProbabilityMeasure P] {f g : Ω → E → V} (hf : HasLocalMoments P D f)
    (hg : HasLocalMoments P D g) (hfm : IsRandomField D f) (hgm : IsRandomField D g) :
    HasLocalMoments P D fun ω x => f ω x + g ω x := fun K hKD hK p hp =>
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf K hKD hK p hp, hg K hKD hK p hp⟩)
    ((lpSize_mono (by linarith) fun _ => supNormOn_add_le).trans (lpSize_add_le hp
      (hfm.mono hKD).measurable_supNormOn (hgm.mono hKD).measurable_supNormOn))

theorem HasLocalMoments.const_smul {f : Ω → E → V} (hf : HasLocalMoments P D f)
    (hfm : IsRandomField D f) (c : ℝ) : HasLocalMoments P D fun ω x => c • f ω x :=
  fun K hKD hK p hp => by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (enorm_ne_top (x := c)) (hf K hKD hK p hp)) ?_
  rw [← lpSize_const_mul (by linarith) _ (hfm.mono hKD).measurable_supNormOn]
  exact lpSize_mono (by linarith) fun _ => supNormOn_const_smul_le _

variable {ψ χ : Ω → E → E}

/-- The field `Dψ χ`, that is `(χ · ∇) ψ`, is a random continuous field. -/
theorem IsC1RandomField.field_fderiv_apply (hψ : IsC1RandomField P D ψ) (hD : IsOpen D)
    (hχ : IsRandomField D χ) : IsRandomField D fun ω x => fderiv ℝ (ψ ω) x (χ ω x) := by
  have h := hψ.field.fderiv_of_contDiffAt hD subset_rfl fun ω x hx => hψ.contDiffAt hD ω hx
  exact ⟨fun ω => (h.continuousOn ω).clm_apply (hχ.continuousOn ω), fun x hx =>
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((h.stronglyMeasurable x hx).prodMk (hχ.stronglyMeasurable x hx))⟩

theorem IsC1RandomField.moments_fderiv_apply (hψ : IsC1RandomField P D ψ) (hD : IsOpen D)
    (hχ : IsRandomField D χ) (hχm : HasLocalMoments P D χ) :
    HasLocalMoments P D fun ω x => fderiv ℝ (ψ ω) x (χ ω x) := by
  intro K hKD hK p hp
  have h := hψ.field.fderiv_of_contDiffAt hD hKD fun ω x hx => hψ.contDiffAt hD ω (hKD hx)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (hψ.moments_fderiv K hKD hK (2 * p) (by linarith)) (hχm K hKD hK (2 * p) (by linarith)))
    ((lpSize_mono (by linarith) fun ω => supNormOn_le fun x hx => ?_).trans
      (lpSize_mul_le (by linarith) h.measurable_supNormOn (hχ.mono hKD).measurable_supNormOn))
  exact ((fderiv ℝ (ψ ω) x).le_opENorm _).trans
    (mul_le_mul' (enorm_le_supNormOn hx) (enorm_le_supNormOn hx))

/-- Under (H1) or (H2), `ε⁻¹ (Φ ε - id) → s c₀ ψ` in `L^p(P; C^0(K))`. -/
theorem smallField_firstOrder {s c₀ : ℝ} {Φ : ℝ → Ω → E → E} (hD : IsOpen D) (hKD : K ⊆ D)
    (hK : IsCompact K) (hp : 1 ≤ p) (hψ : IsC1RandomField P D ψ)
    (hΦ : ∀ᶠ ε in 𝓝[>] 0, IsRandomSelfMap D (Φ ε))
    (hexp : FirstOrderExpansion P K p s c₀ ψ Φ ∨ SecondOrderExpansion P D K p s c₀ ψ Φ) :
    SmallField P K p fun ε ω x => ε⁻¹ • (Φ ε ω x - x) - (s * c₀) • ψ ω x := by
  obtain ⟨a, ρ, d, τ, H⟩ : ∃ a ρ d τ, IdExpansion P D K p (s * c₀) ψ Φ a ρ d τ := by
    rcases hexp with h | h
    · exact h.exists_idExpansion hD hKD hp hψ hΦ
    · exact h.exists_idExpansion hKD hp hψ hΦ
  have h1 : SmallField P K p fun ε ω x => (a ε - s * c₀) • ψ ω x :=
    .of_tendsto_zero (hψ.field.mono hKD) hp (hψ.moments K hKD hK p hp)
      (by simpa using H.tendsto.sub_const (s * c₀))
  have h2 : SmallField P K p fun ε ω x => ε • d ω x :=
    .of_tendsto_zero (H.field_d.mono hKD) hp H.moment_d tendsto_id_zero
  have h3 : SmallField P K p fun ε ω x => ε • τ ε ω x :=
    SmallField.smul ⟨H.field_τ, H.small_τ⟩ hp ENNReal.one_ne_top
      (((by simpa using tendsto_id_zero.enorm : Tendsto (fun ε : ℝ => ‖ε‖ₑ) (𝓝[>] 0) (𝓝 0))
        ).eventually_le_const zero_lt_one)
  refine (((h1.add ⟨H.field_ρ, H.small_ρ⟩ hp).add h2 hp).add h3 hp).congr hp ?_
  filter_upwards [self_mem_nhdsWithin, H.eq] with ε hε h ω x hx
  have hε' : ε ≠ 0 := (mem_Ioi.1 hε).ne'
  rw [h ω x hx, pow_two, mul_smul, ← smul_add, inv_smul_smul₀ hε']
  module

end MatrixChaos
