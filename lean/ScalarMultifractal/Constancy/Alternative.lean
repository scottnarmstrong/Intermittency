module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import ScalarMultifractal.Constancy.Dimensions
public import ScalarMultifractal.Constancy.Measures
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import AnomalousScaling.FirstOrder.Mean.Symmetry
import ScalarMultifractal.Constancy.Constants
import ScalarMultifractal.Constancy.Directions
import ScalarMultifractal.Frozen.energyMeasureOf_apply

/-! # From the zero-one law to the constants (Theorem 3.16 and Proposition 10.6(b))

Source: `sections/10-typical.tex`, Section 10.3. If every admissible class of measures contains the restriction of
the energy measure to `V` almost surely or almost never, the mass of `V` is positive with probability zero or one,
and in the second case the dimensions of the restriction are constant. The two results differ only in the
zero-one law (a Gaussian component, or (AN*)) and in the positivity of the mass. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency QuenchedIntermittency.Flat MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

/-- **The constants from the zero-one law.** Let `κ` be a measurable family of finite measures on the closed cube which
are almost surely the trace and the directional energy measures, and `V` a Borel set such that for every admissible
class `I` almost surely `κ_σ|_V ∈ I` or almost surely `κ_σ|_V ∉ I`. Then `ℙ[μ(V) > 0] ∈ {0, 1}`, and if the
probability is one, four numbers are almost surely the lower and upper Hausdorff and packing dimensions of `μ|_V`,
and also those of `τ|_V` if `V ∈ {D, A_*}`. -/
theorem dimensions_of_zero_or_one (M : ABKModel d) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    {κ : Option (Vec d) → (ℤ → ShellField d) → Measure (Vec d)} (hκ : ∀ σ ω, IsFiniteMeasure (κ σ ω))
    (hκm : ∀ σ, Measurable (κ σ)) (hκ0 : ∀ σ ω, κ σ ω (qiholder_Dbar d)ᶜ = 0)
    (hκA : ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ σ, κ σ ω = scalarMeasure σ (μ ω) hA) {V : Set (Vec d)} (hV : MeasurableSet V)
    (h01 : ∀ I, IsAdmissible I → ∀ σ, (∀ᵐ ω ∂M.P.toMeasure, I ((κ σ ω).restrict V)) ∨
      ∀ᵐ ω ∂M.P.toMeasure, ¬ I ((κ σ ω).restrict V))
    (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :
    (NullMeasurableSet {ω | 0 < energyCellMass s (μ ω) V} M.P.toMeasure ∧
      (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 0 ∨
        M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1)) ∧
    (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1 →
      ∃ a b c e : EReal, ∀ᵐ ω ∂M.P.toMeasure,
        ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            (t = s ∨ (t = none ∧ (V = cube 0 0 ∨ V = cube 0 (-2)))) →
            ∃ hne : (energyMeasureOf t (μ ω) hA).restrict V ≠ 0,
              lowerDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = a ∧
              upperDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = b ∧
              lowerDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = c ∧
              upperDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = e) := by
  let ρ (t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (ω : ℤ → ShellField d) : Measure (Vec d) :=
    (κ (t.map Subtype.val) ω).restrict V
  have hρ : ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ t, ρ t ω = (energyMeasureOf t (μ ω) hA).restrict V := by
    filter_upwards [hκA] with ω ⟨hA, h⟩
    refine ⟨hA, fun t ↦ ?_⟩
    simp only [ρ, h]
    cases t <;> rfl
  have hK : Bornology.IsBounded (qiholder_Dbar d) := Metric.isBounded_closedBall
  have hρK (t ω) : ρ t ω (qiholder_Dbar d)ᶜ = 0 := Measure.restrict_le_self.absolutelyContinuous (hκ0 _ ω)
  have hdec (I) (hI : IsAdmissible I) (t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :
      (∀ᵐ ω ∂M.P.toMeasure, I (ρ t ω)) ∨ ∀ᵐ ω ∂M.P.toMeasure, ¬ I (ρ t ω) := h01 I hI _
  have hmass : ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) V ↔ ρ s ω ≠ 0 := by
    filter_upwards [hρ] with ω ⟨hA, h⟩
    rw [h, ← energyMeasureOf_apply s hA hV, pos_iff_ne_zero, Ne, Ne, Measure.restrict_eq_zero]
  -- the alternative for the mass
  have hm01 : (∀ᵐ ω ∂M.P.toMeasure, ¬ 0 < energyCellMass s (μ ω) V) ∨
      ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) V :=
    (hdec _ isAdmissible_zero s).imp (fun h ↦ (hmass.and h).mono fun ω hω ↦ by simp [hω.1, hω.2])
      fun h ↦ (hmass.and h).mono fun ω hω ↦ hω.1.2 hω.2
  have hnull : NullMeasurableSet {ω | 0 < energyCellMass s (μ ω) V} M.P.toMeasure :=
    hm01.elim (fun h ↦ .of_null (measure_eq_zero_iff_ae_notMem.2 h))
      fun h ↦ (NullMeasurableSet.of_null (mem_ae_iff.1 h)).of_compl
  refine ⟨⟨hnull, hm01.imp measure_eq_zero_iff_ae_notMem.2 (mem_ae_iff_prob_eq_one₀ hnull).1⟩, fun h1 ↦ ?_⟩
  have hpos : ∀ᵐ ω ∂M.P.toMeasure, ρ s ω ≠ 0 :=
    (hmass.and ((mem_ae_iff_prob_eq_one₀ hnull).2 h1)).mono fun ω hω ↦ hω.1.1 hω.2
  let T (t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) : Prop :=
    t = s ∨ (t = none ∧ (V = cube 0 0 ∨ V = cube 0 (-2)))
  have hcmp (I) (hI : IsAdmissible I) (t) (ht : T t) :
      (∀ᵐ ω ∂M.P.toMeasure, I (ρ t ω)) ↔ ∀ᵐ ω ∂M.P.toMeasure, I (ρ s ω) := by
    obtain rfl | ⟨rfl, hVc⟩ := ht
    · exact Iff.rfl
    cases s with
    | none => exact Iff.rfl
    | some ξ =>
      refine (ae_class_iff M hrot hμ hκ hκm hκ0 hκA hI hV (fun R hR x ↦ ?_)
        (ne_of_apply_ne Book.Ch02.vecNorm (by rw [ξ.2]; simp [Book.Ch02.vecNorm]))).symm
      obtain ⟨_, _, h, _⟩ := FirstOrder.mean_signedPermutation_geometry hR
      obtain rfl | rfl := hVc
      · exact h 0 x
      · exact h (-2) x
  have hne (t) (ht : T t) : ∀ᵐ ω ∂M.P.toMeasure, ρ t ω ≠ 0 :=
    (hdec _ isAdmissible_zero t).resolve_left fun h ↦
      (((hcmp _ isAdmissible_zero t ht).1 h).and hpos).exists.elim fun _ h ↦ h.2 h.1
  obtain ⟨a, b, c, e, hdim⟩ := exists_dim_const hK (fun _ _ ↦ inferInstance) hρK hne
    (fun I hI t _ ↦ hdec I hI t) hcmp
  refine ⟨a, b, c, e, ?_⟩
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ t ∈ ({s, none} : Set (Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})),
      T t → ρ t ω ≠ 0 ∧ ∀ (τ : Measure (Vec d)) [IsFiniteMeasure τ] (hτ : τ ≠ 0), τ = ρ t ω →
        lowerDimH τ hτ = a ∧ upperDimH τ hτ = b ∧ lowerDimP τ hτ = c ∧ upperDimP τ hτ = e :=
    (ae_ball_iff (Set.toFinite _).countable).2 fun t _ ↦
      eventually_imp_distrib_left.2 fun ht ↦ (hne t ht).and (hdim t ht)
  filter_upwards [hρ, hall] with ω ⟨hA, hω⟩ h
  refine ⟨hA, fun t ht ↦ ?_⟩
  obtain ⟨h₀, h₁⟩ := h t (ht.imp id And.left) ht
  exact ⟨hω t ▸ h₀, h₁ _ _ (hω t).symm⟩

end ScalarMultifractal.Constancy
