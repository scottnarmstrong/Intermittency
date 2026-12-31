module

public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField
import MatrixChaos.Comparisons.CRVExist.Field
import MatrixChaos.Comparisons.CRVExist.Kernel
import MatrixChaos.Frozen.exists_isSepNoise
import MatrixChaos.Frozen.exists_satisfiesK2
import MatrixChaos.Separable.ContVersion.Noise
import MatrixChaos.Separable.KernelEst.K2

/-! Proof of `MatrixChaos.exists_isCRVField`: non-vacuity of the [CRV13] setting: data as in `IsCRVData` with fields
`X^ε` as in `IsCRVField` exist on one probability space. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Non-vacuity of the [CRV13] setting: data as in `IsCRVData` with `θ = 1/(d - 1)` and, on one
probability space, fields `X^ε`, `0 < ε < L`, as in `IsCRVField`. -/
theorem exists_isCRVField (hd : 2 ≤ d) {gstar : ℝ} (hg : 0 < gstar) (_hg' : gstar < d) :
    ∃ (L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsCRVData (1 / ((d : ℝ) - 1)) gstar L K Keps ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsProbabilityMeasure P ∧
          ∀ ε ∈ Set.Ioo 0 L, IsCRVField P (X ε) (1 / ((d : ℝ) - 1)) (Keps ε) := by
  obtain ⟨k₀, φ, hk, hr⟩ := MatrixChaos.exists_satisfiesK2 hd one_pos
  obtain ⟨K, hK⟩ := Comparisons.exists_isCRVData_kernelK hd hk hr hg
  obtain ⟨Ω, mΩ, P, X, hP, hX⟩ := MatrixChaos.exists_isSepNoise hd
    (σS2 := gstar * (d + 2) / 2) (σΩ2 := 0) (by positivity) le_rfl hk
  obtain ⟨X', hX', -, -, hXX'⟩ := Separable.exists_jointMeasurable_noise_version hX
    (Separable.contDiff_of_satisfiesK2 hk).continuous
  choose Y hY using fun ε : ℝ =>
    Comparisons.exists_isCRVField_kernelK hd hX hX' hXX' (-Real.log ε).toNNReal
  exact ⟨_, K, _, hK, Ω, mΩ, P, Y, hP, fun ε _ => hY ε⟩

end MatrixChaos.Provider
