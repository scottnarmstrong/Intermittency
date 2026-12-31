module

import ScalarMultifractal.Provider.typical_points
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty

/-! # `typical_points`

Source: *The multifractal structure*, `sections/02-results.tex:201-207`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.15 (typical points, `02-results.tex:201–207`). `γ_typ` and `C` are existential constants of the
data. For `γ ≤ γ_typ` and every law: `T` exists on `[3/4, 5/4]` (Theorem 3.6: `ξ_p` on `[3/2, 5/2]`, `μ_q` on
`[3/4, 5/4]`, `q ↦ μ_q` convex, `ξ_2 = γ`), `μ'_±(1) = m_±` and `T'_±(1) = d − m_±` exist and
`|T'_±(1) − d + 2γ/(d + 2)| ≤ Cγh^{−1/2}`. Almost surely (one event), for `μ = τ` and every `μ = μ_ξ`: `T` is
the pressure of `μ` on `[3/4, 5/4]` (on `A_*` and on every cell of `A_*` of positive mass);
`T'_+(1) ≤ dim_loc(μ, x) ≤ Dim_loc(μ, x) ≤ T'_−(1)` for `μ`-a.e. `x ∈ D̄`, and the same for `μ|_V`, `V ⊆ D`
open, at `μ|_V`-a.e. point of `V`; the four dimensions of every nonzero such measure, and of `μ_tr` on
`{μ_tr(A_*) > 0}`, lie in `[T'_+(1), T'_−(1)]`; if `μ'_−(1) = μ'_+(1)` these measures (`μ_tr` when
`μ_tr(A_*) > 0`) are exact dimensional of dimension `T'(1)`. -/
theorem typical_points (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let dimsIn : (ν : Measure (Vec d)) → [IsFiniteMeasure ν] → ν ≠ 0 → ℝ → ℝ → Prop :=
      fun ν _ hν a b ↦ ∀ D ∈ ({lowerDimH ν hν, upperDimH ν hν, lowerDimP ν hν, upperDimP ν hν} :
        Set EReal), (a : EReal) ≤ D ∧ D ≤ b
    let bracket : Measure (Vec d) → Vec d → ℝ → ℝ → Prop := fun ν x a b ↦
      (a : EReal) ≤ lowerLocalDim ν x ∧ lowerLocalDim ν x ≤ upperLocalDim ν x ∧
        upperLocalDim ν x ≤ b
    ∃ γtyp C : ℝ, 0 < γtyp ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γtyp →
      let h : ℝ := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        (∀ q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (ξe (2 * q) - γ * q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = ξe (2 * q) - γ * q) ∧
        ConvexOn ℝ (Set.Icc (3 / 4 : ℝ) (5 / 4)) (fun q ↦ ξe (2 * q) - γ * q) ∧
        let μe : ℝ → ℝ := fun q ↦ ξe (2 * q) - γ * q
        let T : ℝ → ℝ := fun q ↦ (d : ℝ) * (q - 1) - μe q
        ξe 2 = γ ∧
        ∃ mplus mminus : ℝ,
          HasDerivWithinAt μe mplus (Set.Ioi 1) 1 ∧
          HasDerivWithinAt μe mminus (Set.Iio 1) 1 ∧
          HasDerivWithinAt T ((d : ℝ) - mplus) (Set.Ioi 1) 1 ∧
          HasDerivWithinAt T ((d : ℝ) - mminus) (Set.Iio 1) 1 ∧
          |((d : ℝ) - mplus) - d + 2 * γ / (d + 2)| ≤ C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          |((d : ℝ) - mminus) - d + 2 * γ / (d + 2)| ≤ C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            (∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
              (let ρ := energyMeasureOf s (μ ω) hA
               (∀ (q : ℝ) (hq : q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)),
                  0 < ρ (cube 0 (-2)) →
                  Tendsto (fun k : ℕ ↦ MatrixChaos.partitionExponent ρ q
                    (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega)) (k + 2)
                    (by omega) (by linarith [hq.1])
                    (cubeCells_nonempty 0 (-2) _ (by omega))
                    (cubeCells_measurableSet 0 (-2) _ (by omega)))
                    atTop (𝓝 (T q : EReal))) ∧
               (∀ (j : ℕ) (z : Fin d → ℤ), ∀ hj : 2 ≤ j,
                  cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) ⊆ cube 0 (-2) →
                  0 < ρ (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
                  ∀ (q : ℝ) (hq : q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)),
                    Tendsto (fun k : ℕ ↦ MatrixChaos.partitionExponent ρ q
                      (cubeCells z (-(j : ℤ)) (-((j : ℤ) + k)) (by omega)) (j + k)
                      (by omega) (by linarith [hq.1])
                      (cubeCells_nonempty z (-(j : ℤ)) _ (by omega))
                      (cubeCells_measurableSet z (-(j : ℤ)) _ (by omega)))
                      atTop (𝓝 (T q : EReal)))) ∧
              (∀ᵐ x ∂energyMeasureOf s (μ ω) hA, x ∈ closure (cube 0 0) →
                bracket (energyMeasureOf s (μ ω) hA) x (d - mplus) (d - mminus)) ∧
              (∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 →
                ∀ᵐ x ∂(energyMeasureOf s (μ ω) hA).restrict V, x ∈ V →
                  bracket ((energyMeasureOf s (μ ω) hA).restrict V) x (d - mplus)
                    (d - mminus)) ∧
              (∀ hne : energyMeasureOf s (μ ω) hA ≠ 0,
                dimsIn (energyMeasureOf s (μ ω) hA) hne (d - mplus) (d - mminus)) ∧
              (∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 →
                ∀ hne : (energyMeasureOf s (μ ω) hA).restrict V ≠ 0,
                  dimsIn ((energyMeasureOf s (μ ω) hA).restrict V) hne (d - mplus)
                    (d - mminus)) ∧
              (mplus = mminus →
                IsExactDimensional (energyMeasureOf s (μ ω) hA) (d - mplus) ∧
                ∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 →
                  IsExactDimensional ((energyMeasureOf s (μ ω) hA).restrict V)
                    (d - mplus))) ∧
            (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
              0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
              dimsIn (centralTraceMeasure (μ ω) hA) hne (d - mplus) (d - mminus)) ∧
            (mplus = mminus → 0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
              IsExactDimensional (centralTraceMeasure (μ ω) hA) (d - mplus)) :=
  by exact ScalarMultifractal.Provider.typical_points d hd cstar hcstar κ hκ

end

end ScalarMultifractal
