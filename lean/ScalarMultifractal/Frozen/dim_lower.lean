module

import ScalarMultifractal.Provider.dim_lower
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure

/-! # `dim_lower`

Source: *The multifractal structure*, `sections/02-results.tex:9-19`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.1 (lower bound, `02-results.tex:9–19`). `γ_B`, `c_rg` (so `p_* = c_rg (γh)^{−1/2}`) and `C` (the
constant of *The intermittent field*, Theorem 3.4) are existential constants of the data. (a) `q ↦ μ_q` is
defined on `[1, p_*/2]` (value and uniqueness), convex and nondecreasing there, `μ_1 = 0`, with the bound for
`1 < q ≤ 1 + h^{−1/2}/2`; the right derivative `μ'_+(1) = lim_{q↓1} μ_q/(q − 1)` exists, is the infimum of the
chord slopes over `(1, p_*/2]` and satisfies (e.dim.muprime). (b) Almost surely, `dim_loc(τ, x) ≥ d − μ'_+(1)`
`τ`-a.e., the same for `μ_tr`, and, for every unit `ξ` at once, for `μ_ξ`.
(c) Almost surely, every Borel `E ⊆ D̄` with `τ(E) > 0` has `dim_H E ≥ d − μ'_+(1)`; `τ ≠ 0` and its lower
Hausdorff dimension is at least `d − μ'_+(1)`, and so are those of `μ_tr` (when nonzero) and of every
nonzero `μ_ξ`; and `d − μ'_+(1) ≥ d − 2γ/(d + 2) − 2Cγh^{−1/2}`. -/
theorem dim_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ μe : ℝ → ℝ,
        (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (μe q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
        ConvexOn ℝ (Set.Icc 1 (pstar / 2)) μe ∧ MonotoneOn μe (Set.Icc 1 (pstar / 2)) ∧
        μe 1 = 0 ∧
        (∀ q : ℝ, 1 < q → q ≤ 1 + h ^ (-(1 / 2 : ℝ)) / 2 →
          μe q ≤ 2 * γ * q * (q - 1) / (d + 2) + 2 * C * γ * (q - 1) * h ^ (-(1 / 2 : ℝ))) ∧
        ∃ m : ℝ, Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
          IsGLB ((fun q ↦ μe q / (q - 1)) '' Set.Ioc 1 (pstar / 2)) m ∧
          0 ≤ m ∧ m ≤ 2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            ((∀ᵐ x ∂traceMeasure (μ ω) hA,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (traceMeasure (μ ω) hA) x) ∧
            (∀ᵐ x ∂centralTraceMeasure (μ ω) hA,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (centralTraceMeasure (μ ω) hA) x) ∧
            ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ (μ ω),
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x) ∧
            (∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
              0 < traceMeasure (μ ω) hA E → (((d : ℝ) - m : ℝ) : EReal) ≤ hausdorffDim E) ∧
            (∃ hτ : traceMeasure (μ ω) hA ≠ 0,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerDimH (traceMeasure (μ ω) hA) hτ) ∧
            (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerDimH (centralTraceMeasure (μ ω) hA) hne) ∧
            ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (hne : slopeEnergyMeasure ξ (μ ω) ≠ 0),
              (((d : ℝ) - m : ℝ) : EReal) ≤ lowerDimH (slopeEnergyMeasure ξ (μ ω)) hne :=
  by exact ScalarMultifractal.Provider.dim_lower d hd cstar hcstar κ hκ

end

end ScalarMultifractal
