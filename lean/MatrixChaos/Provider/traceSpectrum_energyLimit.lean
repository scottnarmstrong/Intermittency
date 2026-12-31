module

public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import MatrixChaos.Frozen.Defs.openCube
public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Frozen.Defs.qrCone
public import MatrixChaos.Frozen.Defs.qrRate
public import MatrixChaos.Frozen.Defs.qrLevel
public import MatrixChaos.Frozen.Defs.traceSpectrum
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
import MatrixChaos.Spectra.TraceSpectrum.Conditional

/-! Proof of `MatrixChaos.traceSpectrum_energyLimit` (Theorem 4.12): the conditional form applied to Lemmas
12.6, 12.9 and 12.10. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.12 (`01-statements.tex:478-490`): for `0 < v < 2d`, `μ = tr 𝓜_∞` and a bounded open cube `U`,
`A(W ∩ {I ≤ d})` is a compact interval `[α₋, α₊]`, and almost surely: for every real `q ≠ 0`,
`T_N(q; μ, U) → T_tr(q)`; for every `α` in the interval,
`dim_H E_μ(α; U) = dim_P E_μ(α; U) = d - min {I(z) : z ∈ W, A(z) = α} = inf_q (q α - T_tr(q))`;
`E_μ(α; U) = ∅` for every other `α`; and `E_μ(α₋; V)`, `E_μ(α₊; V)` are not empty for every open cube `V`. -/
theorem traceSpectrum_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∃ αm αp : ℝ, αm ≤ αp ∧
      qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv0 z ≤ d} = Icc αm αp ∧
      (∀ α ∈ Icc αm αp,
        (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
            (qrRate d hd v hv0 z : EReal) =
          ⨅ q : ℝ, ((q * α : ℝ) : EReal) - traceSpectrum d hd v hv0 q) ∧
      ∀ᵐ ω ∂P,
        (∀ (q : ℝ) (hq : q ≠ 0),
          Tendsto (fun N => partitionExponent (ν ω) q (cubeCells a r hr (N + 1)) (N + 1)
            (Nat.succ_pos N) hq
            (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1))) atTop
            (𝓝 (traceSpectrum d hd v hv0 q))) ∧
        (∀ α ∈ Icc αm αp,
          hausdorffDim (exactLevelSet (ν ω) α (openCube a r hr) (openCube_isOpen a r hr)) =
              (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
                (qrRate d hd v hv0 z : EReal) ∧
          packingDim (exactLevelSet (ν ω) α (openCube a r hr) (openCube_isOpen a r hr)) =
              (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
                (qrRate d hd v hv0 z : EReal)) ∧
        (∀ α ∉ Icc αm αp, exactLevelSet (ν ω) α (openCube a r hr) (openCube_isOpen a r hr) = ∅) ∧
        ∀ α ∈ ({αm, αp} : Set ℝ), ∀ (a' : EuclideanSpace ℝ (Fin d)) (r' : ℝ), ∀ (hr' : 0 < r'),
          (exactLevelSet (ν ω) α (openCube a' r' hr') (openCube_isOpen a' r' hr')).Nonempty :=
  traceSpectrum_energyLimit_of_approvedInputs energyLimit_moments
    hausdorffDim_exactLevelSet_tilt hausdorffDim_exactLevelSet_end hd hS hΩ hk₀ hX hβ hv hν a hr

end MatrixChaos.Provider
