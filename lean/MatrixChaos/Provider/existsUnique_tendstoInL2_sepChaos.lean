module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.IsSepNoise
import MatrixChaos.Process.Exist.Drivers
import MatrixChaos.Process.Exist.Limit

/-! Proof of `MatrixChaos.existsUnique_tendstoInL2_sepChaos`: for each `x` and `t`, the dyadic Euler
products of `β X_·(x)` have a unique `L²` limit (`01-statements.tex:337–341`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem existsUnique_tendstoInL2_sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct (fun s ω => X s ω x) β t (2 ^ n)) atTop L := by
  have _ : IsProbabilityMeasure P := inferInstance -- binder of the statement
  obtain ⟨C₀, h⟩ := hX.isEulerDriver_apply β x t
  obtain ⟨L, hL⟩ := h.exists_tendstoInL2_eulerProduct
  exact hL.existsUnique_aeeqFun

end MatrixChaos.Provider
