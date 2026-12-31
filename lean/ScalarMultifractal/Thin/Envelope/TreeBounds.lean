module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.SigmaOne.Rate.Main
import ScalarMultifractal.Thin.Trees.TreeConsequences

/-! # The trees at exponents above `x_*` for `τ` and `μ_ξ` together (Section 9.4)

Source: `sections/09-thin.tex:148-152, 170, 180`. For a compact set of exponents in `[x_*, ∞)` the rates
`J` and `J_e` coincide, and the consequences of the trees hold for `μ = τ` and `μ = μ_ξ` in one form. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Thin.Envelope

/-- Lemma 9.11(a) and the first half of (b), for `X ⊆ [x_*, ∞)`. -/
theorem exists_tree_bounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {X : Set ℝ} (hX : IsCompact X)
    (hXs : X ⊆ Set.Ici (-(2 / ((d : ℝ) + 2)))) {v : ℝ} (hv : 0 < v) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ᵐ ω ∂M.P.toMeasure, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) → ∀ x ∈ X,
          (((d : ℝ) - γ * (((d : ℝ) + 2) / 8 * (x - -(2 / ((d : ℝ) + 2))) ^ 2 + v) : ℝ) : EReal) ≤
            hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) (d - γ * x) (cube 0 (-2))
              (cube_isDomain 0 (-2)).1) ∧
          ∀ q : ℝ, ∀ hq : q ≠ 0,
            limsup (fun N : ℕ ↦ partitionExponent (energyMeasureOf s (μ ω) hA) q
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop ≤
              ((q * (d - γ * x) - d + γ * (((d : ℝ) + 2) / 8 * (x - -(2 / ((d : ℝ) + 2))) ^ 2 + v) : ℝ) :
                EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ0, h0, H⟩ := tree_consequences d hd cstar hcstar κ hκ X hX (v / 2) (half_pos hv)
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
  obtain ⟨Hτ, Hξ⟩ := H γ hγ hle M hM hrot μ hμ
  have hv2 : 2 * (v / 2) = v := by ring
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 2 / ((d : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  cases s with
  | none =>
    filter_upwards [Hτ fun x hx ↦ (neg_lt_neg hs).trans_le (hXs hx)] with ω ⟨_, hω⟩ hA hpos x hx
    obtain ⟨-, h1, h2, -⟩ := hω hpos x hx
    rw [(sigmaOneRate_props d hd).2.2.2.2.2.1 x _ (hXs hx), hv2] at h1 h2
    exact ⟨h1, h2⟩
  | some ξ =>
    filter_upwards [Hξ ξ.1 ξ.2] with ω hω hA hpos x hx
    obtain ⟨-, h1, h2, -⟩ := hω hpos x hx
    rw [hv2] at h1 h2
    exact ⟨h1, h2⟩

end ScalarMultifractal.Thin.Envelope
