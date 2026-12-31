module

public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProduct

/-! Proof of the theorem `MatrixChaos.leftBrownian_spec`: the characterization of the definition by choice
`MatrixChaos.leftBrownian`, from `∃!` theorem `MatrixChaos.existsUnique_tendstoInL2_eulerProduct`
(`Classical.choose_spec` and its uniqueness). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem leftBrownian_spec (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop (leftBrownian hG β T) ∧
      ∀ L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L →
          L = leftBrownian hG β T :=
  ⟨(existsUnique_tendstoInL2_eulerProduct hG β T).exists.choose_spec, fun _ hL =>
    (existsUnique_tendstoInL2_eulerProduct hG β T).unique hL
      (existsUnique_tendstoInL2_eulerProduct hG β T).exists.choose_spec⟩

end MatrixChaos.Provider
