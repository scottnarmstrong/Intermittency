module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.eulerProduct
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Process.Exist.Limit

/-! Proof of `MatrixChaos.existsUnique_tendstoInL2_eulerProduct`: the dyadic Euler products of `β G`
have a unique `L²` limit (`01-statements.tex:96–100`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem existsUnique_tendstoInL2_eulerProduct (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L := by
  have _ : IsProbabilityMeasure P := inferInstance -- binder of the statement
  obtain ⟨L, hL⟩ := (hG.isEulerDriver β T).exists_tendstoInL2_eulerProduct
  exact hL.existsUnique_aeeqFun

end MatrixChaos.Provider
