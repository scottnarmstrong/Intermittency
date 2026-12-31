module

public import MatrixChaos.Ext.Statements.RandomField
public import MatrixChaos.Ext.Statements.SmallLp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module

/-! # Random maps close to the identity

The two hypotheses (H1) and (H2) of Lemma 3.5, on a family of random maps `Φ ε` of an open set `D` into
itself, and the common form which both give: on a compact set, `Φ ε - id = ε (a(ε) ψ + ρ) + ε² (d + τ)`, where
`ρ` is small in `L^p(C^1)` and `τ` is small in `L^p(C^0)`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatrixChaos

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- A random continuous map of `D` into itself. -/
structure IsRandomSelfMap (D : Set E) (Φ : Ω → E → E) : Prop where
  field : IsRandomField D Φ
  mapsTo : ∀ ω, MapsTo (Φ ω) D D

/-- The uniform norms of the field on the compact subsets of `D` have moments of every order. -/
@[expose] def HasLocalMoments {V : Type*} [NormedAddCommGroup V] (P : Measure Ω) (D : Set E)
    (f : Ω → E → V) : Prop :=
  ∀ K ⊆ D, IsCompact K → ∀ p : ℝ, 1 ≤ p → lpSize P p (fun ω => supNormOn K (f ω)) ≠ ∞

variable [NormedSpace ℝ E]

/-- A random vector field of class `C^1` on `D` whose `C^1(K)` norms have moments of every order. -/
structure IsC1RandomField (P : Measure Ω) (D : Set E) (ψ : Ω → E → E) : Prop where
  contDiffOn : ∀ ω, ContDiffOn ℝ 1 (ψ ω) D
  stronglyMeasurable : ∀ x ∈ D, StronglyMeasurable fun ω => ψ ω x
  moments : HasLocalMoments P D ψ
  moments_fderiv : HasLocalMoments P D fun ω => fderiv ℝ (ψ ω)

/-- Hypothesis (H1) of Lemma 3.5, on one compact set and for one exponent: `ε⁻¹ (Φ ε - id) → s c₀ ψ` in
`L^p(P; C^1(K))` as `ε ↓ 0`. -/
@[expose] def FirstOrderExpansion (P : Measure Ω) (K : Set E) (p s c₀ : ℝ) (ψ : Ω → E → E)
    (Φ : ℝ → Ω → E → E) : Prop :=
  (∀ᶠ ε in 𝓝[>] 0, ∀ ω, ∀ x ∈ K, ContDiffAt ℝ 1 (Φ ε ω) x) ∧
    LpSmall P (𝓝[>] 0) p fun ε ω =>
      supNormOn K (fun x => ε⁻¹ • (Φ ε ω x - x) - (s * c₀) • ψ ω x) +
        supNormOn K (fderiv ℝ fun x => ε⁻¹ • (Φ ε ω x - x) - (s * c₀) • ψ ω x)

/-- Hypothesis (H2) of Lemma 3.5, on one compact set and for one exponent: for deterministic numbers
`c ε → c₀` and a random continuous field `d`, `ε⁻² (Φ ε - id - ε s c(ε) ψ - ε² d) → 0` in `L^p(P; C^0(K))` as
`ε ↓ 0`. -/
@[expose] def SecondOrderExpansion (P : Measure Ω) (D K : Set E) (p s c₀ : ℝ) (ψ : Ω → E → E)
    (Φ : ℝ → Ω → E → E) : Prop :=
  ∃ (c : ℝ → ℝ) (d : Ω → E → E), Tendsto c (𝓝[>] 0) (𝓝 c₀) ∧ IsRandomField D d ∧
    lpSize P p (fun ω => supNormOn K (d ω)) ≠ ∞ ∧
    LpSmall P (𝓝[>] 0) p fun ε ω => supNormOn K fun x =>
      (ε ^ 2)⁻¹ • (Φ ε ω x - x - (ε * s * c ε) • ψ ω x - ε ^ 2 • d ω x)

namespace IsC1RandomField

variable {P : Measure Ω} {D : Set E} {ψ : Ω → E → E}

theorem field (h : IsC1RandomField P D ψ) : IsRandomField D ψ :=
  ⟨fun ω => (h.contDiffOn ω).continuousOn, h.stronglyMeasurable⟩

theorem contDiffAt (h : IsC1RandomField P D ψ) (hD : IsOpen D) (ω : Ω) {x : E} (hx : x ∈ D) :
    ContDiffAt ℝ 1 (ψ ω) x := (h.contDiffOn ω).contDiffAt (hD.mem_nhds hx)

theorem differentiableAt (h : IsC1RandomField P D ψ) (hD : IsOpen D) (ω : Ω) {x : E} (hx : x ∈ D) :
    DifferentiableAt ℝ (ψ ω) x := (h.contDiffAt hD ω hx).differentiableAt one_ne_zero

end IsC1RandomField

/-- The derivative of a random field which is `C^1` at the points of `K` is a random field on `K`. -/
theorem IsRandomField.fderiv_of_contDiffAt [FiniteDimensional ℝ E] {D K : Set E} (hD : IsOpen D)
    (hKD : K ⊆ D) {F : Ω → E → E} (hF : IsRandomField D F)
    (h : ∀ ω, ∀ x ∈ K, ContDiffAt ℝ 1 (F ω) x) : IsRandomField K fun ω => fderiv ℝ (F ω) :=
  ⟨fun ω x hx => ((h ω x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt,
    fun x hx => hF.stronglyMeasurable_fderiv hD (hKD hx) fun ω =>
      (h ω x hx).differentiableAt one_ne_zero⟩

/-- The common form of (H1) and (H2) on the compact set `K`. -/
structure IdExpansion (P : Measure Ω) (D K : Set E) (p b : ℝ) (ψ : Ω → E → E) (Φ : ℝ → Ω → E → E)
    (a : ℝ → ℝ) (ρ : ℝ → Ω → E → E) (d : Ω → E → E) (τ : ℝ → Ω → E → E) : Prop where
  tendsto : Tendsto a (𝓝[>] 0) (𝓝 b)
  differentiableAt : ∀ᶠ ε in 𝓝[>] 0, ∀ ω, ∀ x ∈ K, DifferentiableAt ℝ (ρ ε ω) x
  field_ρ : ∀ᶠ ε in 𝓝[>] 0, IsRandomField K (ρ ε)
  field_fderiv : ∀ᶠ ε in 𝓝[>] 0, IsRandomField K fun ω => fderiv ℝ (ρ ε ω)
  small_ρ : LpSmall P (𝓝[>] 0) p fun ε ω => supNormOn K (ρ ε ω)
  small_fderiv : LpSmall P (𝓝[>] 0) p fun ε ω => supNormOn K (fderiv ℝ (ρ ε ω))
  field_d : IsRandomField D d
  moment_d : lpSize P p (fun ω => supNormOn K (d ω)) ≠ ∞
  field_τ : ∀ᶠ ε in 𝓝[>] 0, IsRandomField K (τ ε)
  small_τ : LpSmall P (𝓝[>] 0) p fun ε ω => supNormOn K (τ ε ω)
  eq : ∀ᶠ ε in 𝓝[>] 0, ∀ ω, ∀ x ∈ K,
    Φ ε ω x - x = ε • (a ε • ψ ω x + ρ ε ω x) + ε ^ 2 • (d ω x + τ ε ω x)

variable {P : Measure Ω} {D K : Set E} {p s c₀ : ℝ} {ψ : Ω → E → E} {Φ : ℝ → Ω → E → E}

private theorem lpSize_zero (hp : 0 < p) : lpSize P p (fun _ => 0) = 0 := by
  simp [lpSize, ENNReal.zero_rpow_of_pos hp, hp]

private theorem supNormOn_zero {V W : Type*} [NormedAddCommGroup V] {K : Set W} :
    supNormOn K (fun _ => (0 : V)) = 0 := by
  simp [supNormOn]

private theorem lpSmall_zero {V W : Type*} [NormedAddCommGroup V] {K : Set W} {ι : Type*}
    {l : Filter ι} (hp : 0 < p) :
    LpSmall P l p fun (_ : ι) (_ : Ω) => supNormOn K (fun _ : W => (0 : V)) := by
  simp only [LpSmall, supNormOn_zero, lpSize_zero hp]
  exact tendsto_const_nhds

theorem FirstOrderExpansion.exists_idExpansion [FiniteDimensional ℝ E] (hD : IsOpen D) (hKD : K ⊆ D)
    (hp : 1 ≤ p) (hψ : IsC1RandomField P D ψ) (hΦ : ∀ᶠ ε in 𝓝[>] 0, IsRandomSelfMap D (Φ ε))
    (h : FirstOrderExpansion P K p s c₀ ψ Φ) :
    ∃ a ρ d τ, IdExpansion P D K p (s * c₀) ψ Φ a ρ d τ := by
  have hp0 : 0 < p := by linarith
  let ρ : ℝ → Ω → E → E := fun ε ω x => ε⁻¹ • (Φ ε ω x - x) - (s * c₀) • ψ ω x
  have hρ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsRandomField D (ρ ε) := by
    filter_upwards [hΦ] with ε h1
    exact ((h1.field.sub (.of_deterministic continuousOn_id)).const_smul _).sub (hψ.field.const_smul _)
  have hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω, ∀ x ∈ K, ContDiffAt ℝ 1 (ρ ε ω) x := by
    filter_upwards [h.1] with ε h1 ω x hx
    exact (((h1 ω x hx).sub contDiffAt_id).const_smul ε⁻¹).sub
      ((hψ.contDiffAt hD ω (hKD hx)).const_smul (s * c₀))
  refine ⟨fun _ => s * c₀, ρ, fun _ _ => 0, fun _ _ _ => 0, ?_⟩
  constructor
  · exact tendsto_const_nhds
  · exact hc.mono fun ε h1 ω x hx => (h1 ω x hx).differentiableAt one_ne_zero
  · exact hρ.mono fun ε h1 => h1.mono hKD
  · filter_upwards [hρ, hc] with ε h1 h2 using h1.fderiv_of_contDiffAt hD hKD h2
  · exact h.2.mono hp0.le (Eventually.of_forall fun _ _ => le_add_right le_rfl)
  · exact h.2.mono hp0.le (Eventually.of_forall fun _ _ => le_add_left le_rfl)
  · exact .of_deterministic continuousOn_const
  · simp only [supNormOn_zero, lpSize_zero hp0]; exact ENNReal.zero_ne_top
  · exact Eventually.of_forall fun _ => .of_deterministic continuousOn_const
  · exact lpSmall_zero hp0
  · filter_upwards [self_mem_nhdsWithin] with ε hε ω x _
    have hε' : ε ≠ 0 := (mem_Ioi.1 hε).ne'
    simp only [ρ, add_sub_cancel, add_zero, smul_zero, smul_inv_smul₀ hε']

theorem SecondOrderExpansion.exists_idExpansion (hKD : K ⊆ D) (hp : 1 ≤ p)
    (hψ : IsC1RandomField P D ψ) (hΦ : ∀ᶠ ε in 𝓝[>] 0, IsRandomSelfMap D (Φ ε))
    (h : SecondOrderExpansion P D K p s c₀ ψ Φ) :
    ∃ a ρ d τ, IdExpansion P D K p (s * c₀) ψ Φ a ρ d τ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, d, hc, hd, hdp, hs⟩ := h
  have hz : fderiv ℝ (fun _ : E => (0 : E)) = fun _ => 0 := by ext x; simp
  refine ⟨fun ε => s * c ε, fun _ _ _ => 0, d, fun ε ω x =>
    (ε ^ 2)⁻¹ • (Φ ε ω x - x - (ε * s * c ε) • ψ ω x - ε ^ 2 • d ω x), ?_⟩
  constructor
  · exact hc.const_mul s
  · exact Eventually.of_forall fun _ _ _ _ => differentiableAt_const _
  · exact Eventually.of_forall fun _ => .of_deterministic continuousOn_const
  · refine Eventually.of_forall fun _ => ?_
    change IsRandomField K fun _ => fderiv ℝ fun _ : E => (0 : E)
    rw [hz]
    exact .of_deterministic continuousOn_const
  · exact lpSmall_zero hp0
  · change LpSmall P (𝓝[>] 0) p fun _ _ => supNormOn K (fderiv ℝ fun _ : E => (0 : E))
    rw [hz]
    exact lpSmall_zero hp0
  · exact hd
  · exact hdp
  · filter_upwards [hΦ] with ε h1
    exact ((((h1.field.sub (.of_deterministic continuousOn_id)).sub (hψ.field.const_smul _)).sub
      (hd.const_smul _)).const_smul _).mono hKD
  · exact hs
  · filter_upwards [self_mem_nhdsWithin] with ε hε ω x _
    have hε' : ε ^ 2 ≠ 0 := pow_ne_zero 2 (mem_Ioi.1 hε).ne'
    rw [smul_add (ε ^ 2), smul_inv_smul₀ hε']
    module

end MatrixChaos
