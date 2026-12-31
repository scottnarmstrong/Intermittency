module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Dimension.Upper.DimUpper
import ScalarMultifractal.Dimension.Upper.Main
import ScalarMultifractal.Dimension.Upper.TwoSided

/-! # Proof of `dim_twoSided`

Source: *The multifractal structure*, `sections/02-results.tex:47-58`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Corollary 3.4 (two-sided bounds, `02-results.tex:47–58`), with `lo = d − 2γ/(d + 2) − 2Cγh^{−1/2}`,
`hi = d − 2γ/(d + 2) (1 − ε)`, and `q`, `α₁` as in Theorem 3.3. `γ_B`, `c_rg`, `C` are this statement's
existential constants (as in `dim_lower`), `γ₁(ε) ≤ γ_B` as in `dim_upper`.
(a) Almost surely the chain (e.dim.twosided) holds `τ`-a.e., `μ_tr`-a.e. and, for every unit `ξ` at
once, `μ_ξ`-a.e.; `τ ≠ 0`, and the four dimensions of `τ`, of `μ_tr` on `{μ_tr(A_*) > 0}` and of every
nonzero `μ_ξ` lie in `[lo, hi]`; the last conjunct is "as `γ → 0` they are `d − 2γ/(d + 2) + o(γ)`,
uniformly over the laws". (b) `2γ/(d + 2)(1 − ε) ≤ μ'_+(1) ≤ 2γ/(d + 2) + 2Cγh^{−1/2}`, the right
derivative of `ξ_p` at `2` is `γ/2 + μ'_+(1)/2`, `μ_q > 0` on `(1, p_*/2]` and `ξ_p > pγ/2` on `(2, p_*]`
(`ξ_p`, `μ_q` given on `[2, p_*]`, `[1, p_*/2]` with value and uniqueness). (c) For `p′ ∈ [2q, 2)`
and every unit `e′`, `limsup N⁻¹ log₃ 𝒮⁰_{p′}(N) ≤ p′γ/2 − α₁(1 − p′/2) < p′γ/2`. -/
theorem dim_twoSided (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let dimsIn : (ν : Measure (Vec d)) → [IsFiniteMeasure ν] → ν ≠ 0 → ℝ → ℝ → Prop :=
      fun ν _ hν a b ↦ ∀ D ∈ ({lowerDimH ν hν, upperDimH ν hν, lowerDimP ν hν, upperDimP ν hν} :
        Set EReal), (a : EReal) ≤ D ∧ D ≤ b
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ γ1 : ℝ, 0 < γ1 ∧ γ1 ≤ γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
        let h : ℝ := blockLength κ γ
        let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
        let q : ℝ := 1 - ε / (10 * (2 * d + 1))
        let α1 : ℝ := 2 * γ / (d + 2) * (1 - 2 * ε / 5)
        let lo : ℝ := d - 2 * γ / (d + 2) - 2 * C * γ * h ^ (-(1 / 2 : ℝ))
        let hi : ℝ := d - 2 * γ / (d + 2) * (1 - ε)
        4 ≤ pstar ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ ξe μe : ℝ → ℝ,
          (∀ p ∈ Set.Icc 2 pstar, IsInviscidExponent M p (ξe p) ∧
            ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
          (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (μe q) ∧
            ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
          ∃ m : ℝ, Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
          (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
            ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
              (∀ᵐ x ∂traceMeasure (μ ω) hA, lo ≤ (d : ℝ) - m ∧
                (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (traceMeasure (μ ω) hA) x ∧
                lowerLocalDim (traceMeasure (μ ω) hA) x ≤
                  upperLocalDim (traceMeasure (μ ω) hA) x ∧
                upperLocalDim (traceMeasure (μ ω) hA) x ≤ hi) ∧
              (∀ᵐ x ∂centralTraceMeasure (μ ω) hA, lo ≤ (d : ℝ) - m ∧
                (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (centralTraceMeasure (μ ω) hA) x ∧
                lowerLocalDim (centralTraceMeasure (μ ω) hA) x ≤
                  upperLocalDim (centralTraceMeasure (μ ω) hA) x ∧
                upperLocalDim (centralTraceMeasure (μ ω) hA) x ≤ hi) ∧
              (∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ (μ ω),
                lo ≤ (d : ℝ) - m ∧
                (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x ∧
                lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤
                  upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x ∧
                upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤ hi) ∧
              (∃ hτ : traceMeasure (μ ω) hA ≠ 0, dimsIn (traceMeasure (μ ω) hA) hτ lo hi) ∧
              (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
                0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
                dimsIn (centralTraceMeasure (μ ω) hA) hne lo hi) ∧
              ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (hne : slopeEnergyMeasure ξ (μ ω) ≠ 0),
                dimsIn (slopeEnergyMeasure ξ (μ ω)) hne lo hi) ∧
          2 * γ / (d + 2) * (1 - ε) ≤ m ∧
          m ≤ 2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          Tendsto (fun p ↦ (ξe p - ξe 2) / (p - 2)) (𝓝[>] 2) (𝓝 (γ / 2 + m / 2)) ∧
          (∀ q : ℝ, 1 < q → q ≤ pstar / 2 → 0 < μe q) ∧
          (∀ p : ℝ, 2 < p → p ≤ pstar → p * γ / 2 < ξe p) ∧
          ∀ p' : ℝ, 2 * q ≤ p' → p' < 2 → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
            upperLogRate (fun k : ℕ ↦ inviscidStructureFn M e' p' ((k : ℤ) + 2) (by omega)) ≤
              ((p' * γ / 2 - α1 * (1 - p' / 2) : ℝ) : EReal) ∧
            p' * γ / 2 - α1 * (1 - p' / 2) < p' * γ / 2) ∧
      ∀ η : ℝ, 0 < η → ∃ γ2 : ℝ, 0 < γ2 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ2 →
        let lo' : ℝ := d - 2 * γ / (d + 2) - η * γ
        let hi' : ℝ := d - 2 * γ / (d + 2) + η * γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∃ hτ : traceMeasure (μ ω) hA ≠ 0, dimsIn (traceMeasure (μ ω) hA) hτ lo' hi') ∧
          (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
            0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
            dimsIn (centralTraceMeasure (μ ω) hA) hne lo' hi') ∧
          ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (hne : slopeEnergyMeasure ξ (μ ω) ≠ 0),
            dimsIn (slopeEnergyMeasure ξ (μ ω)) hne lo' hi' := by
  refine Dimension.Upper.dim_twoSided_of_dim_upper d hd cstar hcstar κ hκ fun ε hε hε4 ↦ ?_
  obtain ⟨γ1, hγ1, H⟩ := Dimension.Upper.dim_upper_of_block_fractional_moment d hd cstar hcstar
    (Dimension.Upper.exists_lintegral_block_le d hd cstar hcstar κ hκ) ε hε hε4
  refine ⟨γ1, hγ1, fun γ hγ hle ↦ ⟨fun q' hq' hq hq1 ↦ ?_, fun M hM hR μ hμ ↦ ?_⟩⟩
  · have hI : closure (cube (latticePt (-2) (0 : Fin d → ℤ)) (-2)) ⊆ cube (0 : Vec d) 0 := by
      rw [show latticePt (-2) (0 : Fin d → ℤ) = 0 by ext; simp [latticePt],
        IntermittentField.Dimension.closure_cube_eq, IntermittentField.Dimension.cube_eq_ball]
      exact Metric.closedBall_subset_ball (by norm_num)
    obtain ⟨C1, -, HC⟩ := (H γ hγ hle).1 2 0 hI q' hq' hq hq1
    exact ⟨C1, fun M hM hR μ hμ k ↦ by simpa only [Int.cast_ofNat] using (HC M hM hR μ hμ k).2⟩
  · filter_upwards [((H γ hγ hle).2 M hM hR μ hμ).2] with ω ⟨hA, h, _⟩
    exact ⟨hA, h⟩

end

end ScalarMultifractal.Provider
