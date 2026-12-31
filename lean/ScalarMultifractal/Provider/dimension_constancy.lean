module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import AnomalousScaling.Prelim.Compare.FaceGeometry
import ScalarMultifractal.Constancy.Alternative
import ScalarMultifractal.Constancy.Directions
import ScalarMultifractal.Constancy.Constants
import ScalarMultifractal.Constancy.ZeroOne
import ScalarMultifractal.Frozen.energyMeasureOf_apply

/-! # Constancy of the dimensions (Theorem 3.16)

Source: `sections/10-typical.tex`, Section 10.3. The clauses are proved in `Constancy/`: the zero-one law
for the classes of measures determined by the null sets, the comparison of the directions with the
trace on symmetric sets, and the passage from the classes to the dimensions. Here the thresholds in
`γ` are combined and the masses are identified with those of the measurable families. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal
open ScalarMultifractal.Constancy QuenchedIntermittency.Flat

namespace ScalarMultifractal.Provider

noncomputable section

private theorem vec_ne_zero {d : ℕ} (ξ : {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) : ξ.1 ≠ 0 := fun h0 ↦ by
  have h1 := ξ.2
  rw [h0] at h1
  simp [Book.Ch02.vecNorm] at h1

private theorem cellMass_pos {d : ℕ} [NeZero d] (t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} {V : Set (Vec d)} (h : (A V).PosDef) : 0 < energyCellMass t A V := by
  cases t with
  | none => exact ENNReal.ofReal_pos.2 h.trace_pos
  | some ξ => exact ENNReal.ofReal_pos.2 (h.dotProduct_mulVec_pos (vec_ne_zero ξ))

/-- Theorem 3.16 (constancy of the dimensions, `02-results.tex:212–219`). `γ_A` is an existential constant of
the data. Let `γ ≤ γ_A`, let the law have a Gaussian component of strength `c_G > 0`, let `V ⊆ D` be a
nonempty open set and `μ = τ` or `μ = μ_ξ` (`ξ` fixed). (a) `ℙ[μ(V) > 0] ∈ {0, 1}` (the event is
null-measurable), and `μ(V) > 0` almost surely if `V = D` or `V ⊆ A_*`. (b) If `ℙ[μ(V) > 0] = 1`, four numbers
are almost surely the lower and upper Hausdorff and packing dimensions of `μ|_V`, and (c) if `V ∈ {D, A_*}`
the same four numbers, on the same event, are those of `τ|_V` (one quadruple). -/
theorem dimension_constancy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ cG : ℝ, 0 < cG → HasGaussianComponent M γ cG →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ V : Set (Vec d), IsOpen V → V.Nonempty → V ⊆ cube 0 0 →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (NullMeasurableSet {ω | 0 < energyCellMass s (μ ω) V} M.P.toMeasure ∧
          (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 0 ∨
            M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1) ∧
          ((V = cube 0 0 ∨ V ⊆ cube 0 (-2)) →
            ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) V)) ∧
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
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_zero_or_one d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_posDef d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hγA M hM hrot cG hcG hG μ hμ V hVo hVn hVD s ↦ ?_⟩
  have h01 := H₁ γ hγ (hγA.trans (min_le_left _ _)) M hM hrot cG hcG hG μ hμ
  have hpos := H₂ γ hγ (hγA.trans (min_le_right _ _)) M hM hrot cG hcG hG μ hμ
  obtain ⟨κ, hκ, hκm, hκ0, hκA⟩ := exists_family M hμ
  have hV := hVo.measurableSet
  have h := dimensions_of_zero_or_one M hrot hμ hκ hκm hκ0 hκA hV (fun I hI σ ↦ by
    have hIm : MeasurableSet {ω | I ((κ σ ω).restrict V)} :=
      hI.meas (fun _ ↦ inferInstance) (measurable_restrict_family hV (hκm σ)) Metric.isBounded_closedBall
        fun ω ↦ Measure.restrict_le_self.absolutelyContinuous (hκ0 σ ω)
    rcases h01 σ (κ σ) (hκ σ) (hκ0 σ) (hκA.mono fun ω ⟨hA, h⟩ ↦ ⟨hA, h σ⟩) I hI.toIsNullClass V hV hIm with h | h
    · exact .inr (measure_eq_zero_iff_ae_notMem.1 h)
    · exact .inl ((prob_compl_eq_zero_iff hIm).2 h)) s
  refine ⟨⟨h.1.1, h.1.2, fun hVc ↦ ?_⟩, h.2⟩
  obtain ⟨W, hWo, hWn, hWV, hW⟩ : ∃ W : Set (Vec d), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ cube 0 (-2) := by
    rcases hVc with rfl | hVc
    · exact ⟨cube 0 (-2), (compare_cube_domain 0 (-2)).1.isOpen, (compare_cube_domain 0 (-2)).2.1,
        compare_cube_mono 0 (by norm_num), subset_rfl⟩
    · exact ⟨V, hVo, hVn, subset_rfl, hVc⟩
  filter_upwards [hpos, hκA] with ω hω ⟨hA, _⟩
  have h := cellMass_pos s (hω W hWo hWn hW)
  rw [← energyMeasureOf_apply s hA hWo.measurableSet] at h
  rw [← energyMeasureOf_apply s hA hV]
  exact h.trans_le (measure_mono hWV)

end

end ScalarMultifractal.Provider
