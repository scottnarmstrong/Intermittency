module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.lowerOscExponent
public import ScalarMultifractal.Frozen.Defs.upperOscExponent
import AnomalousScaling.Model.Core.Facts
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Spectra.ExactDimension.Restriction
import ScalarMultifractal.Frozen.pointwise_meanSquare_exponents
import ScalarMultifractal.Points.Exponents
import ScalarMultifractal.Thin.Envelope.LevelBounds

/-! # The parabola of exact levels (Theorem 3.11)

Source: `sections/02-results.tex:154-160`, proof `sections/09-thin.tex:174-182`. The pointwise exponents
(Theorem 3.9) are used only for the level sets of `H^±_ξ`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- The affine map `g` of (e.setting.T) is injective on `EReal`. -/
private theorem order_eq_iff (γ d α : ℝ) (t : EReal) :
    ((1 - γ / 2 - d / 2 : ℝ) : EReal) + ((1 / 2 : ℝ) : EReal) * t =
      ((1 - γ / 2 + (α - d) / 2 : ℝ) : EReal) ↔ t = α := by
  rw [show 1 - γ / 2 + (α - d) / 2 = 1 - γ / 2 - d / 2 + 1 / 2 * α by ring]
  exact Points.add_half_mul_eq_iff

/-- Theorem 3.11: the parabola of the level sets on the thin range. -/
theorem thin_levels_parabola (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ K : ℝ, 0 ≤ K → ∀ ε : ℝ, 0 < ε →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let a : ℝ := 2 * γ / ((d : ℝ) + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      let g : ℝ → ℝ := fun t ↦ 1 - γ / 2 + (t - d) / 2
      let near : EReal → ℝ → Prop := fun D x ↦
        ((x - ε * γ : ℝ) : EReal) ≤ D ∧ D ≤ ((x + ε * γ : ℝ) : EReal)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
            ∀ α ∈ Set.Icc ((d : ℝ) - (1 + K) * a) (d + a),
              near (hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) α (cube 0 (-2))
                (cube_isDomain 0 (-2)).1)) (F0 α) ∧
              near (packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) α (cube 0 (-2))
                (cube_isDomain 0 (-2)).1)) (F0 α)) ∧
        ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ ω ∂M.P.toMeasure,
          0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
          ∀ α ∈ Set.Icc ((d : ℝ) - (1 + K) * a) (d + a),
            near (hausdorffDim {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ cube (0 : Vec d) (-2) ∧
              lowerOscExponent ξ hξ ω x hx = (g α : EReal) ∧
              upperOscExponent ξ hξ ω x hx = (g α : EReal)}) (F0 α) ∧
            near (packingDim {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ cube (0 : Vec d) (-2) ∧
              lowerOscExponent ξ hξ ω x hx = (g α : EReal) ∧
              upperOscExponent ξ hξ ω x hx = (g α : EReal)}) (F0 α) ∧
            near (hausdorffDim {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ cube (0 : Vec d) (-2) ∧
              lowerOscExponent ξ hξ ω x hx = (g α : EReal)}) (F0 α) := by
  have : NeZero d := ⟨by omega⟩
  intro K hK ε hε
  obtain ⟨γ₁, h₁, H₁⟩ := Thin.Envelope.exists_level_bounds d hd cstar hcstar κ hκ hK hε
  obtain ⟨γ₂, h₂, H₂⟩ := pointwise_meanSquare_exponents d hd cstar hcstar κ hκ
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle ↦ ?_⟩
  intro a F0 g near M hM hrot μ hμ
  have H := H₁ γ hγ (hle.trans (min_le_left _ _)) a rfl M hM hrot μ hμ
  -- the two bounds for the exact level sets
  have hexact (ν : Measure (Vec d)) (α : ℝ)
      (h : ((F0 α - ε * γ : ℝ) : EReal) ≤ hausdorffDim (exactLevelSet ν α (cube 0 (-2))
          (cube_isDomain 0 (-2)).1) ∧
        hausdorffDim {x | x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim ν x ≤ α} ≤
          ((F0 α + ε * γ : ℝ) : EReal) ∧
        packingDim {x | x ∈ cube (0 : Vec d) (-2) ∧ upperLocalDim ν x ≤ α} ≤
          ((F0 α + ε * γ : ℝ) : EReal)) :
      near (hausdorffDim (exactLevelSet ν α (cube 0 (-2)) (cube_isDomain 0 (-2)).1)) (F0 α) ∧
        near (packingDim (exactLevelSet ν α (cube 0 (-2)) (cube_isDomain 0 (-2)).1)) (F0 α) := by
    obtain ⟨hl, -, hP⟩ := h
    have hP' := (packingDim_mono (show exactLevelSet ν α (cube 0 (-2)) (cube_isDomain 0 (-2)).1 ⊆
      {x | x ∈ cube (0 : Vec d) (-2) ∧ upperLocalDim ν x ≤ α} from fun x hx ↦ ⟨hx.1, hx.2.2.le⟩)).trans hP
    have hHP := hausdorffDim_le_packingDim (exactLevelSet ν α (cube 0 (-2)) (cube_isDomain 0 (-2)).1)
    exact ⟨⟨hl, hHP.trans hP'⟩, hl.trans hHP, hP'⟩
  refine ⟨fun s ↦ ?_, fun ξ hξ ↦ ?_⟩
  · filter_upwards [H s] with ω ⟨hA, hω⟩
    exact ⟨hA, fun hpos α hα ↦ hexact _ α (hω hpos α hα)⟩
  · filter_upwards [H (some ⟨ξ, hξ⟩), H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ]
      with ω ⟨hA, hω⟩ hosc hpos α hα
    have hb := hω hpos α hα
    have hsub : cube (0 : Vec d) (-2) ⊆ cube 0 0 := cube_sub_two_subset 0 0
    have hlow (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) :
        lowerOscExponent ξ hξ ω x hx = (g α : EReal) ↔ lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x = α := by
      obtain ⟨_, e₁, e₂, -⟩ := hosc ξ hξ x hx
      rw [e₁, e₂]
      exact order_eq_iff γ d α _
    have hup (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) :
        upperOscExponent ξ hξ ω x hx = (g α : EReal) ↔ upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x = α := by
      obtain ⟨_, -, -, e₁, e₂⟩ := hosc ξ hξ x hx
      rw [e₁, e₂]
      exact order_eq_iff γ d α _
    have hset : {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ cube (0 : Vec d) (-2) ∧
        lowerOscExponent ξ hξ ω x hx = (g α : EReal) ∧ upperOscExponent ξ hξ ω x hx = (g α : EReal)} =
        exactLevelSet (slopeEnergyMeasure ξ (μ ω)) α (cube 0 (-2)) (cube_isDomain 0 (-2)).1 := by
      ext x
      constructor
      · rintro ⟨hx, hx2, h1, h2⟩
        exact ⟨hx2, (hlow x hx).1 h1, (hup x hx).1 h2⟩
      · rintro ⟨hx2, h1, h2⟩
        exact ⟨hsub hx2, hx2, (hlow x _).2 h1, (hup x _).2 h2⟩
    have he := hexact _ α hb
    rw [hset]
    refine ⟨he.1, he.2, hb.1.trans (hausdorffDim_mono ?_), (hausdorffDim_mono ?_).trans hb.2.1⟩
    · rintro x ⟨hx2, h1, -⟩
      exact ⟨hsub hx2, hx2, (hlow x _).2 h1⟩
    · rintro x ⟨hx, hx2, h1⟩
      exact ⟨hx2, ((hlow x hx).1 h1).le⟩

end

end ScalarMultifractal.Provider
