module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Levels.Parent.Statement
import ScalarMultifractal.Levels.OneParent.Main
import ScalarMultifractal.Levels.Sets.Band

/-!
# Cumulative level sets in a band

Source: `sections/07-levels.tex:177-188` (Proposition 7.7). The almost sure assertion of Proposition 7.5 is put in the
form used by the trees of cells of `Band`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

/-- **The almost sure assertion of Proposition 7.5**: every eligible cell of small scale has children. -/
theorem Levels.Sets.eventually_hasChildren (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ConcaveOn ℝ (Set.Icc ((q0 + 1 / 2) / 2) ((2 * q1 + 1) / 2)) T ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ H : ℝ, (d : ℝ) + 2 + (⨆ b : Set.Ioo q0 q1, |derivWithin T (Set.Ioi (b : ℝ)) b - d|) < H →
        ∀ b ∈ Set.Ioo q0 q1, DifferentiableAt ℝ T b → ∀ η : ℝ, 0 < η →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ m : ℕ in atTop, ∀ z : Fin d → ℤ, latticePt (-(m : ℤ)) z ∈ K →
          ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            Levels.Parent.Eligible H (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) z) m →
              Levels.Parent.HasChildren (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) z) m
                (b * deriv T b - T b - η) (deriv T b) η (Levels.Parent.doublingConst d) := by
  have : NeZero d := ⟨by omega⟩
  intro q0 q1 h0 h01 h1
  obtain ⟨γ₀, hγ₀, H⟩ := one_parent d hd cstar hcstar κ hκ q0 q1 h0 h01 h1
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hξ, hT, H⟩ := H γ hγ hle M hM hrot
  refine ⟨ξe, hξ, hT, fun K hK hKD h hh b hb hdiff η hη μ hμ ↦ ?_⟩
  have hA : 0 < d * Real.log 3 + 1 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
  obtain ⟨CA, -, m0, H⟩ := H K hK hKD h hh b hb hdiff η hη _ hA
  filter_upwards [(H μ hμ).2 (lt_add_one _)] with ω hω
  filter_upwards [hω] with m hm z hz e he
  exact hm z hz e he.1 he.2

/-- Proposition 7.7 (cumulative level sets in a band, `07-levels.tex:177–188`). For `K_L ≥ 0`, `0 ≤ K_R < 1`, `γ₀` and
`C` are existential constants of the data, `K_L`, `K_R`; `w = γh^{−1/2}`. For every `γ ≤ γ₀`, every law and every
fixed unit `ξ`, almost surely on `{μ_ξ(A_*) > 0}`, for each `V ∈ {D, A_*}`, `μ ∈ {μ_ξ, τ}` and every
`t ∈ [d − a − K_L a, d − a + K_R a]`: `dim_H {x ∈ V : dim_loc(μ, x) ≤ t}` and `dim_P {x ∈ V : Dim_loc(μ, x) ≤ t}` are
within `Cw` of `F₀(t)`, and so are both dimensions of `{x ∈ V : t − Cw ≤ dim_loc(μ, x) ≤ Dim_loc(μ, x) ≤ t}`; for `τ`
alone the event is `{τ(A_*) > 0}`. -/
theorem cumulative_levels (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ KL KR : ℝ, 0 ≤ KL → 0 ≤ KR → KR < 1 →
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      let w : ℝ := γ * h ^ (-(1 / 2 : ℝ))
      let a : ℝ := 2 * γ / (d + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      let near : EReal → ℝ → Prop := fun D x ↦
        ((x - C * w : ℝ) : EReal) ≤ D ∧ D ≤ ((x + C * w : ℝ) : EReal)
      let cum : Measure (Vec d) → Prop := fun ν ↦
        ∀ V : Set (Vec d), (V = cube 0 0 ∨ V = cube 0 (-2)) →
        ∀ t ∈ Set.Icc ((d : ℝ) - a - KL * a) (d - a + KR * a),
          near (hausdorffDim {x | x ∈ V ∧ lowerLocalDim ν x ≤ t}) (F0 t) ∧
          near (packingDim {x | x ∈ V ∧ upperLocalDim ν x ≤ t}) (F0 t) ∧
          near (hausdorffDim {x | x ∈ V ∧ ((t - C * w : ℝ) : EReal) ≤ lowerLocalDim ν x ∧
            lowerLocalDim ν x ≤ upperLocalDim ν x ∧ upperLocalDim ν x ≤ t}) (F0 t) ∧
          near (packingDim {x | x ∈ V ∧ ((t - C * w : ℝ) : EReal) ≤ lowerLocalDim ν x ∧
            lowerLocalDim ν x ≤ upperLocalDim ν x ∧ upperLocalDim ν x ≤ t}) (F0 t)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
            cum (slopeEnergyMeasure ξ (μ ω)) ∧ cum (traceMeasure (μ ω) hA)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < traceMeasure (μ ω) hA (cube 0 (-2)) → cum (traceMeasure (μ ω) hA) := by
  exact Levels.Sets.cumulative_levels_of_oneParent d hd cstar hcstar κ hκ (Levels.Sets.eventually_hasChildren d hd cstar hcstar κ hκ)

end ScalarMultifractal
