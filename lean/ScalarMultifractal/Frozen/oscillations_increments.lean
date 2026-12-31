module

import ScalarMultifractal.Provider.oscillations_increments
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cubeCells

/-! # `oscillations_increments`

Source: *The multifractal structure*, `sections/06-pressure.tex:93-108`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Proposition 6.5 (oscillations and increments, `06-pressure.tex:93–108`); `γ₀` is an existential constant
of the data, `p₀`, `P` (as in Theorem 3.6). (a) For `γ ≤ γ₀` and compact `K ⊂ D` there are `C_K` and `N₀ ≥ 2`
(data, `p₀`, `P`, `γ`, `K`; before the law and the slopes) such that for every law, unit `ξ`, `p ∈ [p₀, P]`,
unit `e′` (in `𝒮⁰_p`) and `N ≥ N₀`: each `(3^N osc_I u_ξ)^p` is a.e. measurable, `𝒮⁰_p(N) < ∞` and
`∑_{I ∈ 𝒞_{−N}(D), I ∩ K ≠ ∅} |I| 𝔼 (3^N osc_I u_ξ)^p ≤ C_K (N + 3)^{C_K} 𝒮⁰_p(N)`.
(b) With `ξ_p` on `[p₀, P]` (value and uniqueness), almost surely, for every unit `ξ` with
`μ_ξ(A_*) > 0`: `u_ξ` is continuous on `D̄`, and for all `p ∈ [p₀, P]`,
`N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{−N}(A_*)} (3^N osc_Q u_ξ)^p → ξ_p` (in `[0, ∞]`) and
`log J̃_p(r; ξ)/log r → ζ_p = p − ξ_p` as `r ↓ 0` (radii `r ∈ (0, 3⁻⁴]`, `B_r` the open Euclidean
ball, the sample `inviscidIncrement` of *The intermittent field* in its displacement form). -/
theorem oscillations_increments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, ∀ hp0 : 1 < p0, p0 < 2 → 2 < P → ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      (∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∃ CK : ℝ, 0 < CK ∧ ∃ N0 : ℕ, ∃ _hN0 : 2 ≤ N0,
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p ∈ Set.Icc p0 P,
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ N : ℕ, ∀ hN : N0 ≤ N,
          let cells : Set (Fin d → ℤ) := {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧
            (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩ K).Nonempty}
          let oscI : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
            (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam
              (inviscidSolution 0 ξ ω '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p
          (∀ y ∈ cells, AEMeasurable (oscI y) M.P.toMeasure) ∧
          inviscidStructureFn M e' p N (by omega) < ⊤ ∧
          ∑ᶠ y ∈ cells, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
              ∫⁻ ω, oscI y ω ∂M.P.toMeasure ≤
            ENNReal.ofReal (CK * ((N : ℝ) + 3) ^ CK) *
              inviscidStructureFn M e' p N (by omega)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ _hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
        ContinuousOn (inviscidSolution 0 ξ ω) (closure (cube 0 0)) ∧
        ∀ p (hp : p ∈ Set.Icc p0 P),
        Tendsto (fun N : ℕ ↦ ENNReal.log
            ((∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega),
                (ENNReal.ofReal ((3 : ℝ) ^ (N + 2)) * Metric.ediam (inviscidSolution 0 ξ ω '' Q)) ^ p) /
              ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞)) *
            ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal)) ∧
        let R := Set.Ioc (0 : ℝ) ((3 : ℝ) ^ (-4 : ℤ))
        let rZero : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
        let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
          ⟨WithLp.toLp 2 ξ, by
            rw [Metric.mem_sphere, dist_zero_right]
            exact hξ⟩
        let J : R → ℝ≥0∞ := fun r ↦
          let Br := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r.1
          (volume Br)⁻¹ *
            ∫⁻ z : Br, ENNReal.ofReal
              (inviscidIncrement hd p ((zero_lt_one.trans hp0).trans_le hp.1)
                e ⟨z.1, Metric.mem_closedBall.mpr
                  ((Metric.mem_ball.mp z.2).le.trans r.2.2)⟩ ω)
              ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val)
        Tendsto (fun r : R ↦ ENNReal.log (J r) * (((Real.log r.1)⁻¹ : ℝ) : EReal))
          rZero (𝓝 ((p - ξe p : ℝ) : EReal)) :=
  by exact ScalarMultifractal.Provider.oscillations_increments d hd cstar hcstar κ hκ

end

end ScalarMultifractal
