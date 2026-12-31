module

import MatrixChaos.Provider.tendstoInL2_eulerProduct_leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.expProduct
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.meshMean

/-! # `tendstoInL2_eulerProduct_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:96-100`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(iv) for `𝐇`: for `T > 0`, `m_δ ≠ 0` for `N` large, and as `N → ∞`, in
`L²(P)`, `(Id + β Δ_{N-1}) ⋯ (Id + β Δ_0) → 𝐇_T` and
`m_δ^{-N} e^{β Δ_{N-1}} ⋯ e^{β Δ_0} → 𝐇_T` (e.bm.mesh), over all `N` (not only dyadic `N`). -/
theorem tendstoInL2_eulerProduct_leftBrownian (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    (∀ᶠ N in atTop, meshMean P G β T N ≠ 0) ∧
      TendstoInL2 P (fun N => eulerProduct G β T N) atTop (leftBrownian hG β T) ∧
      TendstoInL2 P (fun N ω => meshMean P G β T N ^ (-(N : ℤ)) • expProduct G β T N ω) atTop
        (leftBrownian hG β T) :=
  by exact MatrixChaos.Provider.tendstoInL2_eulerProduct_leftBrownian hd hS hΩ hne hG β hT

end MatrixChaos
