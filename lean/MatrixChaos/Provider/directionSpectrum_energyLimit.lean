module

public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import MatrixChaos.Frozen.Defs.openCube
public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.spectraK
public import MatrixChaos.Frozen.openCube_isOpen
public import MatrixChaos.Frozen.cubeCells_nonempty
public import MatrixChaos.Frozen.cubeCells_measurableSet
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
import MatrixChaos.Spectra.EndAnnuli.Main
import MatrixChaos.Spectra.Moments.Main
import MatrixChaos.Spectra.TiltAssembly.Main
import MatrixChaos.Spectra.DirectionSpectrum.Conditional

/-! Proof of `MatrixChaos.directionSpectrum_energyLimit` (Theorem 4.13): the conditional form applied to Lemmas 12.6,
12.9 and 12.10. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

universe u

variable {d : ℕ}

/-- Theorem 4.13 (`01-statements.tex:492-500`): for `0 < v < 2d`, `q_c := √(2d/v)`, `t₀ := max {-q_c, -(1 + 1/k)/2}`,
`A_e(t) := d + v/2 - v t`, `F_e(t) := d - (v/2) t²`, a fixed `ξ ∈ 𝕊^{d-1}`, `μ = ξ · 𝓜_∞ ξ` and a bounded open cube
`U`, almost surely: `T_N(q; μ, U) → d(q - 1) - (v/2) q (q - 1)` for every `q ∈ [t₀, q_c] \ {0}`, and `→ q A_e(q_c)`
for every `q ≥ q_c`; for every `t ∈ [t₀, q_c]`, `dim_H E_μ(A_e(t); U) = dim_P E_μ(A_e(t); U) = F_e(t)`; and if
`k(2q_c - 1) ≤ 1`, then `t₀ = -q_c`, `T_N(q; μ, U) → q A_e(-q_c)` for every `q ≤ -q_c`, and `E_μ(α; U) = ∅` for
`α ∉ A_e([-q_c, q_c])`. For `Ĉ` the switch holds on a dimension-only small positive intensity interval contained in
the subcritical interval. The event depends on `ξ` (and on `U`); countably many share one event (`ae_all_iff`). -/
theorem directionSpectrum_energyLimit (hd : 2 ≤ d) :
    (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
       {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
       {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}, SatisfiesK2 k₀ 1 φ →
       ∀ (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0),
       energyExponent d σS2 β < 2 * d →
       ∀ {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
         {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
       ∀ (hν : IsEnergyLimit hX β ν dens) {ξ : Fin d → ℝ}, ∀ (hξ : ξ ⬝ᵥ ξ = 1),
      ∀ (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r),
        let v := energyExponent d σS2 β
        have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
        let qc := Real.sqrt (2 * d / v)
        have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have hqc : 0 < qc := Real.sqrt_pos.2 (div_pos (by positivity) hv0)
        let μ := fun ω => energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ
        let t₀ := max (-qc) (-(1 + 1 / spectraK d hd v) / 2)
        let Ae : ℝ → ℝ := fun t => d + v / 2 - v * t
        let Fe : ℝ → ℝ := fun t => d - v / 2 * t ^ 2
        ∀ᵐ ω ∂P,
          (∀ q ∈ Icc t₀ qc, ∀ (hq : q ≠ 0),
            Tendsto (fun N => partitionExponent (μ ω) q (cubeCells a r hr (N + 1)) (N + 1)
              (Nat.succ_pos N) hq
              (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1)))
              atTop (𝓝 ((d * (q - 1) - v / 2 * q * (q - 1) : ℝ) : EReal))) ∧
          (∀ q (hqGe : qc ≤ q),
            Tendsto (fun N => partitionExponent (μ ω) q (cubeCells a r hr (N + 1)) (N + 1)
              (Nat.succ_pos N) (ne_of_gt (hqc.trans_le hqGe))
              (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1)))
              atTop (𝓝 ((q * Ae qc : ℝ) : EReal))) ∧
          (∀ t ∈ Icc t₀ qc,
            hausdorffDim (exactLevelSet (μ ω) (Ae t) (openCube a r hr) (openCube_isOpen a r hr)) =
                ((Fe t : ℝ) : EReal) ∧
            packingDim (exactLevelSet (μ ω) (Ae t) (openCube a r hr) (openCube_isOpen a r hr)) =
                ((Fe t : ℝ) : EReal)) ∧
          (spectraK d hd v * (2 * qc - 1) ≤ 1 →
            t₀ = -qc ∧
            (∀ q (hqLe : q ≤ -qc),
              Tendsto (fun N => partitionExponent (μ ω) q (cubeCells a r hr (N + 1)) (N + 1)
              (Nat.succ_pos N) (ne_of_lt (hqLe.trans_lt (neg_neg_of_pos hqc)))
              (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1)))
                atTop (𝓝 ((q * Ae (-qc) : ℝ) : EReal))) ∧
            ∀ α ∉ Ae '' Icc (-qc) qc,
              exactLevelSet (μ ω) α (openCube a r hr) (openCube_isOpen a r hr) = ∅)) ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < d * (d + 2) / 2 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ β : ℝ, β ^ 2 = γ →
        spectraK d hd (energyExponent d (1 / 2) β) *
          (2 * Real.sqrt (2 * d / energyExponent d (1 / 2) β) - 1) ≤ 1 :=
  directionSpectrum_energyLimit_of_approvedInputs energyLimit_moments
    hausdorffDim_exactLevelSet_tilt hausdorffDim_exactLevelSet_end hd

end MatrixChaos.Provider
