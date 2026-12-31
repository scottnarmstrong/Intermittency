module

public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
import MatrixChaos.Frozen.existsUnique_tendstoInL2_sepChaos

/-! Proof of the theorem `MatrixChaos.sepChaos_spec`: the characterization of the definition by choice
`MatrixChaos.sepChaos`, from `∃!` theorem `MatrixChaos.existsUnique_tendstoInL2_sepChaos`
(`Classical.choose_spec` and its uniqueness). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem sepChaos_spec (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    TendstoInL2 P (fun n : ℕ => eulerProduct (fun s ω => X s ω x) β t (2 ^ n)) atTop
        (sepChaos hX β t x) ∧
      ∀ L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProduct (fun s ω => X s ω x) β t (2 ^ n)) atTop L →
          L = sepChaos hX β t x :=
  ⟨(existsUnique_tendstoInL2_sepChaos hX β t x).exists.choose_spec, fun _ hL =>
    (existsUnique_tendstoInL2_sepChaos hX β t x).unique hL
      (existsUnique_tendstoInL2_sepChaos hX β t x).exists.choose_spec⟩

end MatrixChaos.Provider
