module

public import AnomalousScaling.Exports.ABKCellP3
public import AnomalousScaling.Frozen.Defs.PointRangeDependence

/-! # `Separation.qicm_shellShift`

Source: *Quenched intermittency*, `sections/08-separation.tex:59-60, sections/08-separation.tex:66`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The shifts `F_k = c 3^{γk} f(3^{-k}·)` for `k ∈ J`, and `0` for `k ∉ J`. -/
@[expose] noncomputable def qicm_shellShift (γ : ℝ) (f : ShellField d) (c : ℝ) (J : Finset ℤ) :
    ℤ → ShellField d :=
  fun k ↦ if k ∈ J then ShellField.scale c (ShellField.triadicScale γ k f) else ShellField.zero d

end QuenchedIntermittency.Separation
