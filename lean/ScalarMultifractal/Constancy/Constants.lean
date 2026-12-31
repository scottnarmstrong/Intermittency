module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import ScalarMultifractal.Constancy.Dimensions
import QuenchedIntermittency.Ext.Flat.AllScales

/-! # Almost surely constant dimensions and positive masses (Section 10.3)

Source: `sections/10-typical.tex:104-122`. An extended real random variable whose level events
`X ≤ t`, `t` rational, have probability zero or one is almost surely constant, and two variables whose
level events have the same probabilities have the same constant. This is applied to the dimensions of
the random measures. The energy matrix of a nonempty open subset of the central cube is almost surely
positive definite. -/

public section

open MeasureTheory Filter Set Homogenization AnomalousScaling IntermittentField QuenchedIntermittency
open MatrixChaos QuenchedIntermittency.Flat
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem eq_of_le_iff {x y : EReal} (h : ∀ q : ℚ, x ≤ (q : ℝ) ↔ y ≤ (q : ℝ)) : x = y := by
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  all_goals obtain ⟨q, h₁, h₂⟩ := EReal.exists_rat_btwn_of_lt hlt
  · exact h₂.not_ge ((h q).2 h₁.le)
  · exact h₂.not_ge ((h q).1 h₁.le)

private theorem eq_of_ge_iff {x y : EReal} (h : ∀ q : ℚ, ((q : ℝ) : EReal) ≤ x ↔ (q : ℝ) ≤ y) : x = y := by
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  all_goals obtain ⟨q, h₁, h₂⟩ := EReal.exists_rat_btwn_of_lt hlt
  · exact h₁.not_ge ((h q).1 h₂.le)
  · exact h₁.not_ge ((h q).2 h₂.le)

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : ι → Ω → Measure (Vec d)} {s : ι} {T : ι → Prop} {K : Set (Vec d)}

/-- A dimension whose level sets are given by admissible classes has one almost sure value for all the
random measures `ρ σ`, `σ ∈ T`, if these classes are decided by the law and do not separate them. -/
private theorem exists_const_of_class {D : (τ : Measure (Vec d)) → [IsFiniteMeasure τ] → τ ≠ 0 → EReal}
    {Q : EReal → ℝ → Prop} (hQ : ∀ {x y}, (∀ q : ℚ, Q x q ↔ Q y q) → x = y)
    (hD : ∀ t : ℝ, ∃ I : Measure (Vec d) → Prop, IsAdmissible I ∧
      ∀ (τ : Measure (Vec d)) [IsFiniteMeasure τ] (hτ : τ ≠ 0) (K : Set (Vec d)), Bornology.IsBounded K →
        τ Kᶜ = 0 → (I τ ↔ Q (D τ hτ) t))
    (hK : Bornology.IsBounded K) (hρ : ∀ σ ω, IsFiniteMeasure (ρ σ ω)) (hρK : ∀ σ ω, ρ σ ω Kᶜ = 0)
    (hρ0 : ∀ σ, T σ → ∀ᵐ ω ∂P, ρ σ ω ≠ 0)
    (h01 : ∀ I, IsAdmissible I → ∀ σ, T σ → (∀ᵐ ω ∂P, I (ρ σ ω)) ∨ ∀ᵐ ω ∂P, ¬ I (ρ σ ω))
    (hs : ∀ I, IsAdmissible I → ∀ σ, T σ → ((∀ᵐ ω ∂P, I (ρ σ ω)) ↔ ∀ᵐ ω ∂P, I (ρ s ω))) :
    ∃ a : EReal, ∀ σ, T σ → ∀ᵐ ω ∂P, ∀ (τ : Measure (Vec d)) [IsFiniteMeasure τ] (hτ : τ ≠ 0),
      τ = ρ σ ω → D τ hτ = a := by
  choose I hI hID using fun q : ℚ ↦ hD q
  have hlevel (σ : ι) (hσ : T σ) : ∀ᵐ ω ∂P, ∃ h : ρ σ ω ≠ 0, ∀ q : ℚ,
      Q (D (ρ σ ω) h) q ↔ ∀ᵐ ω ∂P, I q (ρ s ω) := by
    have h : ∀ᵐ ω ∂P, ∀ q : ℚ, I q (ρ σ ω) ↔ ∀ᵐ ω ∂P, I q (ρ s ω) := by
      refine ae_all_iff.2 fun q ↦ ?_
      rcases h01 (I q) (hI q) σ hσ with h | h
      · filter_upwards [h] with ω hω
        exact iff_of_true hω ((hs _ (hI q) σ hσ).1 h)
      · have hn : ¬ ∀ᵐ ω ∂P, I q (ρ s ω) := fun h' ↦ by
          obtain ⟨ω, h₁, h₂⟩ := (((hs _ (hI q) σ hσ).2 h').and h).exists
          exact h₂ h₁
        filter_upwards [h] with ω hω
        exact iff_of_false hω hn
    filter_upwards [h, hρ0 σ hσ] with ω hω h0
    exact ⟨h0, fun q ↦ (hID q _ h0 K hK (hρK σ ω)).symm.trans (hω q)⟩
  by_cases hT : ∃ σ, T σ
  · obtain ⟨σ₀, hσ₀⟩ := hT
    obtain ⟨ω₀, h₀, hω₀⟩ := (hlevel σ₀ hσ₀).exists
    refine ⟨D (ρ σ₀ ω₀) h₀, fun σ hσ ↦ ?_⟩
    filter_upwards [hlevel σ hσ] with ω ⟨h, hω⟩ τ _ hτ hτρ
    subst hτρ
    exact hQ fun q ↦ (hω q).trans (hω₀ q).symm
  · exact ⟨0, fun σ hσ ↦ absurd ⟨σ, hσ⟩ hT⟩

/-- **The four dimensions are almost surely constant,** with the same constants for all the random
measures `ρ σ`, `σ ∈ T`. -/
theorem exists_dim_const (hK : Bornology.IsBounded K) (hρ : ∀ σ ω, IsFiniteMeasure (ρ σ ω))
    (hρK : ∀ σ ω, ρ σ ω Kᶜ = 0) (hρ0 : ∀ σ, T σ → ∀ᵐ ω ∂P, ρ σ ω ≠ 0)
    (h01 : ∀ I, IsAdmissible I → ∀ σ, T σ → (∀ᵐ ω ∂P, I (ρ σ ω)) ∨ ∀ᵐ ω ∂P, ¬ I (ρ σ ω))
    (hs : ∀ I, IsAdmissible I → ∀ σ, T σ → ((∀ᵐ ω ∂P, I (ρ σ ω)) ↔ ∀ᵐ ω ∂P, I (ρ s ω))) :
    ∃ a b c e : EReal, ∀ σ, T σ → ∀ᵐ ω ∂P, ∀ (τ : Measure (Vec d)) [IsFiniteMeasure τ] (hτ : τ ≠ 0),
      τ = ρ σ ω → lowerDimH τ hτ = a ∧ upperDimH τ hτ = b ∧ lowerDimP τ hτ = c ∧ upperDimP τ hτ = e := by
  obtain ⟨a, ha⟩ := exists_const_of_class (Q := fun x t ↦ (t : EReal) ≤ x) eq_of_ge_iff
    exists_class_lowerDimH hK hρ hρK hρ0 h01 hs
  obtain ⟨b, hb⟩ := exists_const_of_class (Q := fun x t ↦ x ≤ (t : EReal)) eq_of_le_iff
    exists_class_upperDimH hK hρ hρK hρ0 h01 hs
  obtain ⟨c, hc⟩ := exists_const_of_class (Q := fun x t ↦ (t : EReal) ≤ x) eq_of_ge_iff
    exists_class_lowerDimP hK hρ hρK hρ0 h01 hs
  obtain ⟨e, he⟩ := exists_const_of_class (Q := fun x t ↦ x ≤ (t : EReal)) eq_of_le_iff
    exists_class_upperDimP hK hρ hρK hρ0 h01 hs
  refine ⟨a, b, c, e, fun σ hσ ↦ ?_⟩
  filter_upwards [ha σ hσ, hb σ hσ, hc σ hσ, he σ hσ] with ω h₁ h₂ h₃ h₄ τ _ hτ h
  exact ⟨h₁ τ hτ h, h₂ τ hτ h, h₃ τ hτ h, h₄ τ hτ h⟩

/-- The energy matrices of the nonempty open subsets of the central cube are positive definite. -/
theorem exists_posDef (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ cG : ℝ, 0 < cG → HasGaussianComponent M γ cG →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), IsOpen V → V.Nonempty → V ⊆ cube 0 (-2) →
        (μ ω V).PosDef := by
  obtain ⟨γA, hγA, H⟩ := qinoflat_ae_all_scales_energy_support d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hγ' M hM hrot cG hcG hG μ hμ ↦ ?_⟩
  obtain ⟨hex, H⟩ := H γ hγ hγ' M hM hrot (.inr ⟨cG, hcG, hG⟩)
  choose ν hν using hex
  have hu (m : ℤ) : IsEnergyMeasure M m (Function.update ν 0 μ m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hm]
      exact hν m
  have h1 : (fun _ ↦ 1 : Vec d) ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩)
  filter_upwards [H _ hu] with ω hω V hV hne hsub
  have h := ((hω 0 _ h1).2 ⟨V, hV⟩ hne hsub).2.2.2
  rwa [Function.update_self] at h

end ScalarMultifractal.Constancy
