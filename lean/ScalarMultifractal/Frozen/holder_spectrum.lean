module

import ScalarMultifractal.Provider.holder_spectrum
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.lowerOscExponent
public import ScalarMultifractal.Frozen.Defs.upperOscExponent

/-! # `holder_spectrum`

Source: *The multifractal structure*, `sections/02-results.tex:133-145`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.10 (the spectrum of the Hölder exponent, `02-results.tex:133–145`). For
`1/2 < q₀ < 1 < q₁`, `J = (q₀, q₁)`, `γ₀` is an existential constant of the data, `q₀`, `q₁` (it
stands for `min{γ₀, γ_pt}` of Theorems 3.7 and 3.9). For every `γ ≤ γ₀` and every law, with `ξ_p` on
`[2q₀, 2q₁]` (value and uniqueness), `T`, `F` as in Theorem 3.7, `ζ_p = p − ξ_p` and the real
`g(t) = 1 − γ/2 + (t − d)/2`: almost surely, for each `V ∈ {D, A_*}` and every unit `ξ` with
`μ_ξ(V) > 0`,
(a) for every `t ∈ ⋃_{b ∈ J} [T'_+(b), T'_-(b)]` and `z = g(t)`: `D_{ξ,V}(z)`,
`dim_H {x ∈ V : H^-_ξ(x) = H^+_ξ(x) = z}` and `dim_P` of that set all equal `F(t)`, and
`F(t) = inf_{2q₀ ≤ p ≤ 2q₁} (d + pz − ζ_p)`;
(b) for every `p ∈ [2q₀, 2q₁]`, `ζ_p = inf_{z ∈ ℝ} (d + pz − D_{ξ,V}(z))` (in `EReal`;
`D_{ξ,V}(z) = −∞` when the level set is empty). -/
theorem holder_spectrum (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (2 * q0) (2 * q1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        let F : ℝ → ℝ := fun t ↦ ⨅ b : Set.Icc q0 q1, ((b : ℝ) * t - T b)
        let ζ : ℝ → ℝ := fun p ↦ p - ξe p
        let g : ℝ → ℝ := fun t ↦ 1 - γ / 2 + (t - d) / 2
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), (V = cube 0 0 ∨ V = cube 0 (-2)) →
          ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
          0 < slopeEnergyMeasure ξ (μ ω) V →
          let Hlevel : ℝ → Set (Vec d) := fun z ↦
            {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ V ∧ lowerOscExponent ξ hξ ω x hx = z}
          let Hexact : ℝ → Set (Vec d) := fun z ↦
            {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ V ∧ lowerOscExponent ξ hξ ω x hx = z ∧
              upperOscExponent ξ hξ ω x hx = z}
          let Dspec : ℝ → EReal := fun z ↦ hausdorffDim (Hlevel z)
          (∀ b ∈ Set.Ioo q0 q1, ∀ t : ℝ, derivWithin T (Set.Ioi b) b ≤ t →
            t ≤ derivWithin T (Set.Iio b) b →
            Dspec (g t) = hausdorffDim (Hexact (g t)) ∧
            hausdorffDim (Hexact (g t)) = packingDim (Hexact (g t)) ∧
            packingDim (Hexact (g t)) = (F t : EReal) ∧
            F t = ⨅ p : Set.Icc (2 * q0) (2 * q1), ((d : ℝ) + p * g t - ζ p)) ∧
          ∀ p ∈ Set.Icc (2 * q0) (2 * q1),
            ((ζ p : ℝ) : EReal) = ⨅ z : ℝ, (((d : ℝ) + p * z : ℝ) : EReal) - Dspec z :=
  by exact ScalarMultifractal.Provider.holder_spectrum d hd cstar hcstar κ hκ

end

end ScalarMultifractal
