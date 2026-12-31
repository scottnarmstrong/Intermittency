module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Weighted.Defs.Window
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# Decompositions at a child and conditional sizes

AZ `sections/08-weighted.tex:476-480` (decompositions of a variable at a child, (e.wt.split) and
the selected profiles) and `:510-514` (the conditional sizes `Ξ_{w,v}` and `Ξ_w`).

The selectors `I_{b,z} ∈ {0,1}`, `∑_z I_{b,z} = 1`, of a branch are recorded by the index they
select: `index b ω = ι_b(z)` for the `z` with `I_{b,z}(ω) = 1`. The weights `Ψ`, `Φ`, `Φ̄` of
`:535-537` are `AnomalousScaling.Weighted.psiWeight`, `phiWeight` and `phiBarWeight`.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ} {Ω Atom : Type*} {m : MeasurableSpace Ω} {μ : @Measure Ω m}
  {selectors multipliers : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞}
  {error : Atom × ℕ → Ω → ℝ≥0∞} {D aStar : ℕ}

/-- A decomposition of `Y ≥ 0` at a child: finitely many branches `b`, indices of the child of
degree at most `D` and rate at most `a_*`, selected by `selectors`-measurable selectors, and
`multipliers`-measurable `U` and `M_b` with `Y ≤ U + ∑_b M_b ∑_z I_{b,z} Y_v^{ι_b(z)}` almost
surely. -/
structure ChildDecomposition {Ω Atom : Type*} {m : MeasurableSpace Ω} (μ : @Measure Ω m)
    (selectors multipliers : MeasurableSpace Ω) (countExp : Ω → ℝ≥0∞)
    (error : Atom × ℕ → Ω → ℝ≥0∞) (D aStar : ℕ) (Y : Ω → ℝ≥0∞) where
  /-- The number of branches. -/
  branches : ℕ
  /-- The free term `U`. -/
  free : Ω → ℝ≥0∞
  /-- The multipliers `M_b`. -/
  mult : Fin branches → Ω → ℝ≥0∞
  /-- The selected index `∑_z I_{b,z} ι_b(z)` of a branch. -/
  index : Fin branches → Ω → PureIndex Atom
  measurableSet_index : ∀ b i, MeasurableSet[selectors] {ω | index b ω = i}
  measurable_free : Measurable[multipliers] free
  measurable_mult : ∀ b, Measurable[multipliers] (mult b)
  degree_le : ∀ b ω, (index b ω).factors.length ≤ D
  rate_le : ∀ b ω, (index b ω).rate ≤ aStar
  /-- (e.wt.split). -/
  dominates : ∀ᵐ ω ∂μ, Y ω ≤ free ω + ∑ b, mult b ω * (index b ω).eval countExp error ω

namespace ChildDecomposition

variable {Y : Ω → ℝ≥0∞}

/-- The selected profile `t^sel_b = ∑_z I_{b,z} t(ι_b(z))`. -/
@[expose] noncomputable def selectedProfile
    (E : ChildDecomposition (m := m) μ selectors multipliers countExp error D aStar Y) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) (b : Fin E.branches) (ω : Ω) : ℝ≥0∞ :=
  (E.index b ω).profile CX radiusProfile

/-- Functions of the selected index are measurable for the selectors. -/
theorem measurable_comp_index [Countable Atom]
    (E : ChildDecomposition (m := m) μ selectors multipliers countExp error D aStar Y)
    (b : Fin E.branches) (f : PureIndex Atom → ℝ≥0∞) :
    Measurable[selectors] fun ω ↦ f (E.index b ω) := by
  have : Countable (PureIndex Atom) :=
    Function.Injective.countable (f := fun i : PureIndex Atom ↦ (i.rate, i.factors))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        subst h1 h2
        rfl
  intro s _
  have e : (fun ω ↦ f (E.index b ω)) ⁻¹' s = ⋃ i ∈ f ⁻¹' s, {ω | E.index b ω = i} := by
    ext ω
    simp
  rw [e]
  exact .biUnion (Set.to_countable _) fun i _ ↦ E.measurableSet_index b i

end ChildDecomposition

/-- The decompositions of §8: at the child `v = childWindow h w z`, with the cutoff `l_w`, of a
variable of the window `w` with the cutoff `c_w`. The selectors are `𝒰_w ∩ ℒ_w`-measurable, `U`
and `M_b` are `𝒰_v ∩ ℒ_w`-measurable. -/
abbrev RootDecomposition [NeZero d] (M : ABKModel d) (ν γ : ℝ) (σbar : ℤ → ℝ)
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (w : Window d) (cw : ℤ) (z : Fin d → ℤ)
    (s₀ rs : ℝ) (D aStar : ℕ) (Y : (ℤ → ShellField d) → ℝ≥0∞) :=
  ChildDecomposition (m := completedSigma M) (completedLaw M)
    (outsideSigma M w ⊓ localSigma M w cw)
    (outsideSigma M (childWindow h w z) ⊓ localSigma M w cw)
    (rootCountExp ν σbar CX δcnt ε₀ h T (childWindow h w z) w.scale)
    (rootError ν γ σbar (childWindow h w z) w.scale s₀ rs) D aStar Y

/-- `Ξ_{w,v}(ι)`: the maximum of `1` and, over `a ∈ {0,1,2}`, of
`(E[U^{4p} | 𝒰]^{1/(4p)} / (Q̄^{(a)} t(ι)))^p` and
`(∑_b t^sel_b E[M_b^{4p} | 𝒰]^{1/(4p)} / (ς Q̄^{(a)} t(ι)))^p`, formed with the decompositions
`E a` of `Y_w^ι Q^{(a)}_v`. Here `outside = 𝒰_w`, `t = t(ι)` and `Qbar = Q̄`. -/
@[expose] noncomputable def childSize (μ : @Measure Ω m) (outside : MeasurableSpace Ω)
    (p CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) (ς t : ℝ≥0∞) (Qbar : Fin 3 → ℝ≥0∞)
    {Y : Fin 3 → Ω → ℝ≥0∞}
    (E : ∀ a, ChildDecomposition (m := m) μ selectors multipliers countExp error D aStar (Y a))
    (ω : Ω) : ℝ≥0∞ :=
  max 1 (Finset.univ.sup fun a ↦ max
    ((condLExp outside μ (fun ω' ↦ (E a).free ω' ^ (4 * p)) ω ^ (4 * p)⁻¹ / (Qbar a * t)) ^ p)
    (((∑ b, (E a).selectedProfile CX radiusProfile b ω *
        condLExp outside μ (fun ω' ↦ (E a).mult b ω' ^ (4 * p)) ω ^ (4 * p)⁻¹) /
      (ς * Qbar a * t)) ^ p))

/-- `Ξ_w(ι)`: the maximum of `E[(Y_w^ι)^{2p} | 𝒰_w]^{1/2} / t(ι)^p` and of the average of
`Ξ_{w,v}(ι)` over the children `v ∈ S`. At a bottom window `S = ∅`, and only the first number
remains. -/
@[expose] noncomputable def windowSize {κ : Type*} (μ : @Measure Ω m)
    (outside : MeasurableSpace Ω) (p : ℝ) (t : ℝ≥0∞) (Y : Ω → ℝ≥0∞) (S : Finset κ)
    (Ξ : κ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  max (condLExp outside μ (fun ω' ↦ Y ω' ^ (2 * p)) ω ^ (1 / 2 : ℝ) / t ^ p)
    ((∑ v ∈ S, Ξ v ω) / S.card)

/-- `Ξ_{w,v}(ι)` is `𝒰_w`-measurable. -/
theorem measurable_childSize [Countable Atom] (μ : @Measure Ω m) {outside : MeasurableSpace Ω}
    (hsel : selectors ≤ outside) (p CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) (ς t : ℝ≥0∞)
    (Qbar : Fin 3 → ℝ≥0∞) {Y : Fin 3 → Ω → ℝ≥0∞}
    (E : ∀ a, ChildDecomposition (m := m) μ selectors multipliers countExp error D aStar (Y a)) :
    Measurable[outside] (childSize μ outside p CX radiusProfile ς t Qbar E) := by
  have hc : ∀ X : Ω → ℝ≥0∞, Measurable[outside] (condLExp outside μ X) := fun X ↦
    measurable_condLExp _ _ _
  have hs : ∀ a b, Measurable[outside] ((E a).selectedProfile CX radiusProfile b) := fun a b ↦
    ((E a).measurable_comp_index b fun i ↦ i.profile CX radiusProfile).mono hsel le_rfl
  let : MeasurableSpace Ω := outside
  have e : childSize μ outside p CX radiusProfile ς t Qbar E = fun ω ↦
      max 1 (⨆ a, max
        ((condLExp outside μ (fun ω' ↦ (E a).free ω' ^ (4 * p)) ω ^ (4 * p)⁻¹ / (Qbar a * t)) ^ p)
        (((∑ b, (E a).selectedProfile CX radiusProfile b ω *
            condLExp outside μ (fun ω' ↦ (E a).mult b ω' ^ (4 * p)) ω ^ (4 * p)⁻¹) /
          (ς * Qbar a * t)) ^ p)) :=
    funext fun ω ↦ by rw [childSize, Finset.sup_univ_eq_iSup]
  rw [e]
  refine measurable_const.max (.iSup fun a ↦ .max ?_ ?_)
  · exact (((hc _).pow_const _).div_const _).pow_const _
  · exact ((Finset.measurable_fun_sum _ fun b _ ↦
      (hs a b).mul ((hc _).pow_const _)).div_const _).pow_const _

/-- `Ξ_w(ι)` is `𝒰_w`-measurable. -/
theorem measurable_windowSize {κ : Type*} (μ : @Measure Ω m) (outside : MeasurableSpace Ω)
    (p : ℝ) (t : ℝ≥0∞) (Y : Ω → ℝ≥0∞) {S : Finset κ} {Ξ : κ → Ω → ℝ≥0∞}
    (hΞ : ∀ v ∈ S, Measurable[outside] (Ξ v)) :
    Measurable[outside] (windowSize μ outside p t Y S Ξ) := by
  have hc : Measurable[outside] (condLExp outside μ fun ω' ↦ Y ω' ^ (2 * p)) :=
    measurable_condLExp _ _ _
  let : MeasurableSpace Ω := outside
  exact ((hc.pow_const _).div_const _).max ((Finset.measurable_fun_sum _ hΞ).div_const _)

end AnomalousScaling.Weighted
