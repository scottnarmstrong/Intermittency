module

public import IntermittentField.Signed.Conv.Meas
public import IntermittentField.Signed.Rep.Ae
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
import MatrixChaos.Common.RandDist.Test

/-!
# Measurability of `ω ↦ ‖L^ν − L⁰‖_{H^{-s}}`

`sections/07-inviscid.tex:170-172`. A countable family of tests computes the dual norm of every continuous
functional (`exists_countable_sobolev_tests`); `L^ν − L⁰` is continuous for every `ω`
(`sgconv_continuous_visc`, `sgconv_continuous_limit`); `ω ↦ L^ν ω Φ` is measurable and `ω ↦ L⁰ ω Φ` is its
almost sure limit along `μ_j = 1/(j+1)` (`sgrep_ae_tendsto`).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- **Measurability of the norm of the error** (07:170-172): if almost surely `L^μ Φ → L⁰ Φ` for all `Φ`,
then `ω ↦ ‖L^ν − L⁰‖_{H^{-s}}` is a.e.-measurable, for every `s` and `ν > 0`. -/
theorem sgconv_aemeasurable_of_tendsto [NeZero d] {P : Measure (ℤ → ShellField d)}
    (hrep : ∀ᵐ ω ∂P, ∀ Φ : Fin d → Fin d → TestFunction
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        Tendsto (fun μ : {v : ℝ // 0 < v} ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x)))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (signedGradientPairing ω (MatrixChaos.testMatrix Φ))))
    (s : ℝ) (ν : {v : ℝ // 0 < v}) :
    AEMeasurable (fun ω ↦ MatrixChaos.sobolevNegNorm s (fun Φ ↦
      MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
        (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
      signedGradientPairing ω (MatrixChaos.testMatrix Φ))) P := by
  obtain ⟨B, hB, -, hnorm⟩ := MatrixChaos.RandDist.exists_countable_sobolev_tests (d := d) s
  let μs : ℕ → {v : ℝ // 0 < v} := fun j ↦ ⟨1 / ((j : ℝ) + 1), by positivity⟩
  have hμt : Tendsto μs atTop (comap Subtype.val (𝓝[>] 0)) := by
    rw [tendsto_comap_iff]
    exact tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j ↦ (μs j).2⟩
  have hm (Φ) : AEMeasurable (fun ω ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ)) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun j ↦ (sgconv_measurable_visc (μs j).2 Φ).aemeasurable)
      (hrep.mono fun ω hω ↦ (hω Φ).comp hμt)
  have e : ∀ ω, MatrixChaos.sobolevNegNorm s (fun Φ ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
        (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        signedGradientPairing ω (MatrixChaos.testMatrix Φ)) = ⨆ Φ : B, ‖MatrixChaos.funPairing
          (MatrixChaos.testMatrix Φ.1) (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω)
            (WithLp.ofLp x)) - signedGradientPairing ω (MatrixChaos.testMatrix Φ.1)‖ₑ := fun ω ↦
    hnorm _ ((sgconv_continuous_visc ν.2 ω).sub (sgconv_continuous_limit ω))
  simp only [e]
  have := hB.to_subtype
  exact AEMeasurable.iSup fun Φ : B ↦ ((sgconv_measurable_visc ν.2 Φ.1).aemeasurable.sub (hm Φ.1)).enorm


end IntermittentField
