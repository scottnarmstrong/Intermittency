module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Brownian.Cont.Version
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Process.Exist.Drivers
import Mathlib.Topology.Instances.Matrix

/-! Proof of `MatrixChaos.exists_isContinuousVersion_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `𝐅` has a version with continuous paths (the solution of (e.bm) is continuous). -/
theorem exists_isContinuousVersion_brownianSL (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsContinuousVersion P Y (brownianSL hG) := by
  have hF (t : ℝ≥0) : TendstoInL2 P (fun n : ℕ =>
      eulerProd (fun s ω => (G s ω)ᵀ) (uniformPartition t (2 ^ n))) atTop
      (fun ω => (brownianSL hG t ω)ᵀ) := by
    have h := (brownianSL_spec hG t).1
    have ht : TendstoInL2 P (fun n ω => eulerProduct (fun s ω => (G s ω)ᵀ) 1 t (2 ^ n) ω)
        atTop (fun ω => (brownianSL hG t ω)ᵀ) := by
      refine ⟨fun i j => h.1 j i, fun i j => ?_⟩
      simpa only [← transpose_eulerProductRight, transpose_apply] using h.2 j i
    simpa only [eulerProduct_eq_eulerProd, one_smul] using ht
  obtain ⟨Y, hYm, hYc, hYF⟩ := Brownian.exists_continuousVersion_of_dyadicLimit
    (B := fun s ω => (G s ω)ᵀ) (fun s Λ => by
      simpa only [one_smul, transpose_sub] using ((hG.shift s).isEulerDriver 1 Λ).transpose) hF
  refine ⟨fun t ω => (Y t ω)ᵀ, fun t => ?_, fun ω => (hYc ω).matrix_transpose, fun t => ?_⟩
  · exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (hYm t).eval_matrix (i := j) (j := i)
  · filter_upwards [hYF t] with ω hω
    rw [hω, transpose_transpose]

end MatrixChaos.Provider
