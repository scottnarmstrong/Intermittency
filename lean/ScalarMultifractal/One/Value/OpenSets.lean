module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import AnomalousScaling.Model.Core.Facts
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Typical.Global

/-! # The energy measures on open sets (Section 14.1, Step 5)

Source: `sections/14b-one.tex:158`. The measures `τ` and `μ_ξ` are at most `τ`, so they and their restrictions have
the local dimensions of `τ` almost everywhere; the four dimensions are essential bounds of the local ones. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

/-- The deterministic fact of Step 5 of the proof of Theorem 3.22 (`14b-one.tex:158`). Let `A` be a finite matrix
measure carried by `D̄` with positive semidefinite values, `U ⊆ D` open, and `dim_loc(τ, x) = Dim_loc(τ, x) =
D₀` for `τ`-a.e. `x ∈ U` (`τ = tr A`). Then for `μ = τ` and every `μ = ξ·Aξ`, unit `ξ`, and every open `V ⊆ U` with
`μ(V) > 0`, `μ|_V` is exact dimensional of dimension `D₀` and its four dimensions equal `D₀`. -/
theorem matrixMeasure_exactDim_open (d : ℕ) (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hD : traceMeasure A hA (closure (cube 0 0))ᶜ = 0) (U : Set (Vec d)) (hU : IsOpen U)
    (hUD : U ⊆ cube 0 0) (D0 : ℝ)
    (hτ : ∀ᵐ x ∂traceMeasure A hA, x ∈ U →
      lowerLocalDim (traceMeasure A hA) x = D0 ∧ upperLocalDim (traceMeasure A hA) x = D0) :
    ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
    ∀ V : Set (Vec d), IsOpen V → V ⊆ U → 0 < energyMeasureOf s A hA V →
      IsExactDimensional ((energyMeasureOf s A hA).restrict V) D0 ∧
      ∃ hne : (energyMeasureOf s A hA).restrict V ≠ 0,
        lowerDimH ((energyMeasureOf s A hA).restrict V) hne = D0 ∧
        upperDimH ((energyMeasureOf s A hA).restrict V) hne = D0 ∧
        lowerDimP ((energyMeasureOf s A hA).restrict V) hne = D0 ∧
        upperDimP ((energyMeasureOf s A hA).restrict V) hne = D0 := by
  -- That `U` is open and lies in `D` is not needed.
  have := And.intro hU hUD
  intro s V hV hVU hpos
  have hle : (energyMeasureOf s A hA).restrict V ≤ traceMeasure A hA :=
    Measure.restrict_le_self.trans (Dimension.Measures.energyMeasureOf_le_traceMeasure s hA)
  have hac := Measure.absolutelyContinuous_of_le hle
  have hex : IsExactDimensional ((energyMeasureOf s A hA).restrict V) D0 := by
    filter_upwards [Dimension.Measures.ae_localDim_eq_of_le hle, hac.ae_le hτ, ae_restrict_mem hV.measurableSet]
      with x h1 h2 hx
    rw [h1.1, h1.2]
    exact h2 (hVU hx)
  have hne : (energyMeasureOf s A hA).restrict V ≠ 0 := fun h ↦ hpos.ne' (Measure.restrict_eq_zero.1 h)
  obtain ⟨-, -, h1, h2, h3, h4⟩ := localDim_globalDims d _ hne _ (cube_isDomain 0 0).2.1.closure (hac hD)
  have hl : lowerLocalDim ((energyMeasureOf s A hA).restrict V) =ᵐ[(energyMeasureOf s A hA).restrict V]
      fun _ ↦ (D0 : EReal) := hex.mono fun _ h ↦ h.1
  have hu : upperLocalDim ((energyMeasureOf s A hA).restrict V) =ᵐ[(energyMeasureOf s A hA).restrict V]
      fun _ ↦ (D0 : EReal) := hex.mono fun _ h ↦ h.2
  refine ⟨hex, hne, ?_, ?_, ?_, ?_⟩
  · rw [h1, essInf_congr_ae hl, essInf_const _ hne]
  · rw [h2, essSup_congr_ae hl, essSup_const _ hne]
  · rw [h3, essInf_congr_ae hu, essInf_const _ hne]
  · rw [h4, essSup_congr_ae hu, essSup_const _ hne]

end ScalarMultifractal
