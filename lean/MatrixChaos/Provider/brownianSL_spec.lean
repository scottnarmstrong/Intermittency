module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProductRight
import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProductRight

/-! Proof of the theorem `MatrixChaos.brownianSL_spec`: the characterization of the definition by choice
`MatrixChaos.brownianSL`, from `∃!` theorem `MatrixChaos.existsUnique_tendstoInL2_eulerProductRight`
(`Classical.choose_spec` and its uniqueness). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem brownianSL_spec (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => eulerProductRight G T (2 ^ n)) atTop (brownianSL hG T) ∧
      ∀ L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProductRight G T (2 ^ n)) atTop L →
          L = brownianSL hG T :=
  ⟨(existsUnique_tendstoInL2_eulerProductRight hG T).exists.choose_spec, fun _ hL =>
    (existsUnique_tendstoInL2_eulerProductRight hG T).unique hL
      (existsUnique_tendstoInL2_eulerProductRight hG T).exists.choose_spec⟩

end MatrixChaos.Provider
