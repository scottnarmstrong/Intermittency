module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.eulerProductRight
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Process.Exist.Drivers
import MatrixChaos.Process.Exist.Limit

/-! Proof of `MatrixChaos.existsUnique_tendstoInL2_eulerProductRight`: the dyadic Euler products of
`G` in the opposite order have a unique `L²` limit (`01-statements.tex:101`). They are the
transposes of the Euler products of `Gᵀ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem existsUnique_tendstoInL2_eulerProductRight (hG : IsSlBrownian P G σS2 σΩ2)
    (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProductRight G T (2 ^ n)) atTop L := by
  have _ : IsProbabilityMeasure P := inferInstance -- binder of the statement
  obtain ⟨L, hL⟩ := IsEulerDriver.exists_tendstoInL2_eulerProduct (β := 1)
    (G := fun t ω => (G t ω)ᵀ) (hG.isEulerDriver 1 T).transpose
  have e : ∀ n ω i j, eulerProductRight G T n ω i j =
      eulerProduct (fun t ω => (G t ω)ᵀ) 1 T n ω j i := fun n ω i j => by
    rw [← transpose_eulerProductRight, transpose_apply]
  have hR : TendstoInL2 P (fun n : ℕ => eulerProductRight G T (2 ^ n)) atTop
      (fun ω => (L ω)ᵀ) :=
    ⟨fun i j => hL.1 j i, fun i j => by simpa only [e, transpose_apply] using hL.2 j i⟩
  exact hR.existsUnique_aeeqFun

end MatrixChaos.Provider
