module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.Model.Core.Facts
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Spectra.ExactDimension.Restriction
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Thin.Envelope.LevelBounds

/-! # The right end of the band (Proposition 9.14)

Source: `sections/09-thin.tex:184-190`. The lower bounds are those of the exact level sets in `A_*`
(`exists_level_bounds`), which lie in all the sets. For the upper bounds in `D` and in `A_*`, Lemma 7.2 is used
at the order `max(q_t, 1/2 + δ)`, `q_t = (d + a - t)/(2a) ≥ 1/2`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal

/-- **Proposition 9.14 (the right end of the band, `09-thin.tex:184–190`).** For every `K_L ≥ 0` and `ε > 0`,
`γ₀` is an existential constant of the data, `K_L` and `ε`. For every `γ ≤ γ₀`, every law, every energy
measure and every fixed unit `ξ`, almost surely on `{μ_ξ(A_*) > 0}`, for each `V ∈ {D, A_*}`, each
`μ ∈ {μ_ξ, τ}` and every `t ∈ [d - a - K_L a, d]`, the Hausdorff dimension of `{x ∈ V : dim_loc(μ, x) ≤ t}`
and the packing dimension of `{x ∈ V : Dim_loc(μ, x) ≤ t}` are within `εγ` of `F₀(t)` (each as two
inequalities in `EReal`, which make the dimension finite). As in Theorem 3.11, `a = 2γ/(d + 2)` and
`F₀(t) = d - (d + a - t)²/(4a)`. -/
theorem cumulative_levels_right_end (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ KL : ℝ, 0 ≤ KL → ∀ ε : ℝ, 0 < ε →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let a : ℝ := 2 * γ / ((d : ℝ) + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      let near : EReal → ℝ → Prop := fun D x ↦
        ((x - ε * γ : ℝ) : EReal) ≤ D ∧ D ≤ ((x + ε * γ : ℝ) : EReal)
      let cum : Measure (Vec d) → Prop := fun ν ↦
        ∀ V : Set (Vec d), (V = cube 0 0 ∨ V = cube 0 (-2)) →
        ∀ t ∈ Set.Icc ((d : ℝ) - a - KL * a) d,
          near (hausdorffDim {x | x ∈ V ∧ lowerLocalDim ν x ≤ t}) (F0 t) ∧
          near (packingDim {x | x ∈ V ∧ upperLocalDim ν x ≤ t}) (F0 t)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
          cum (slopeEnergyMeasure ξ (μ ω)) ∧ cum (traceMeasure (μ ω) hA) := by
  have : NeZero d := ⟨by omega⟩
  intro KL hKL ε hε
  obtain ⟨γ₁, h₁, H₁⟩ := Thin.Envelope.exists_upper_right_end d hd cstar hcstar κ hκ hKL hε
  obtain ⟨γ₂, h₂, H₂⟩ := Thin.Envelope.exists_level_bounds d hd cstar hcstar κ hκ hKL hε
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle ↦ ?_⟩
  intro a F0 near cum M hM hrot μ hμ ξ hξ
  have ha : 0 < a := by positivity
  have hlow (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :=
    H₂ γ hγ (hle.trans (min_le_right _ _)) a rfl M hM hrot μ hμ s
  filter_upwards [H₁ γ hγ (hle.trans (min_le_left _ _)) a rfl M hM hrot μ hμ, hlow (some ⟨ξ, hξ⟩), hlow none]
    with ω hup ⟨hA, hξω⟩ ⟨_, hτω⟩
  have key (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
      (h : ∀ α ∈ Set.Icc ((d : ℝ) - (1 + KL) * a) (d + a), ((F0 α - ε * γ : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) α (cube 0 (-2)) (cube_isDomain 0 (-2)).1)) :
      cum (energyMeasureOf s (μ ω) hA) := by
    intro V hVc t ht
    have h0 := cube_sub_two_subset (0 : Vec d) 0
    obtain ⟨hV, hVD, hVA⟩ : IsOpen V ∧ V ⊆ cube 0 0 ∧ cube 0 (-2) ⊆ V := by
      rcases hVc with rfl | rfl
      · exact ⟨(cube_isDomain _ _).1, subset_rfl, h0⟩
      · exact ⟨(cube_isDomain _ _).1, h0, subset_rfl⟩
    have g := h t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨g1, g2⟩ := hup hA s V hV hVD t ht
    exact ⟨⟨g.trans (hausdorffDim_mono fun x hx ↦ ⟨hVA hx.1, hx.2.1.le⟩), g1⟩,
      ⟨(g.trans (hausdorffDim_le_packingDim _)).trans (packingDim_mono fun x hx ↦ ⟨hVA hx.1, hx.2.2.le⟩), g2⟩⟩
  exact ⟨hA, fun hpos ↦ ⟨key (some ⟨ξ, hξ⟩) fun α hα ↦ (hξω hpos α hα).1,
    key none fun α hα ↦ (hτω (hpos.trans_le
      (Dimension.Measures.slopeEnergyMeasure_le_traceMeasure hA hξ _)) α hα).1⟩⟩

end ScalarMultifractal
