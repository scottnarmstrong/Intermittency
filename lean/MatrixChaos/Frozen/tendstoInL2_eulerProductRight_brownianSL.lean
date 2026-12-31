module

import MatrixChaos.Provider.tendstoInL2_eulerProductRight_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.eulerProductRight
public import MatrixChaos.Frozen.Defs.expProductRight
public import MatrixChaos.Frozen.Defs.meshMean

/-! # `tendstoInL2_eulerProductRight_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:101`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(iv), last sentence: the same for `𝐅_T`, with `β = 1`, the increments of the
Brownian motion in the equation for `𝐅` and the factors in the opposite order. -/
theorem tendstoInL2_eulerProductRight_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {T : ℝ≥0} (hT : 0 < T) :
    (∀ᶠ N in atTop, meshMean P G 1 T N ≠ 0) ∧
      TendstoInL2 P (fun N => eulerProductRight G T N) atTop (brownianSL hG T) ∧
      TendstoInL2 P (fun N ω => meshMean P G 1 T N ^ (-(N : ℤ)) • expProductRight G T N ω) atTop
        (brownianSL hG T) :=
  by exact MatrixChaos.Provider.tendstoInL2_eulerProductRight_brownianSL hd hG hT

end MatrixChaos
