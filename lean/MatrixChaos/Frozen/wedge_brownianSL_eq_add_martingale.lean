module

import MatrixChaos.Provider.wedge_brownianSL_eq_add_martingale
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.bK
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.wedgeNorm

/-! # `wedge_brownianSL_eq_add_martingale`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:112-117`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.6(ii), (e.bm.wedge): for `1 ≤ k ≤ d` and orthonormal `e_1, …, e_k`, almost
surely, for every `t ≥ 0`, `log |𝐅_tᵗ e_1 ∧ ⋯ ∧ 𝐅_tᵗ e_k| = a_k t + N_t`, where `N` is a
continuous martingale with `⟨N⟩_t = b_k t`. The bracket is rendered by its characterization:
`N` and `N² - b_k t` are martingales (for the filtration of `𝐆`, augmented by the null sets).
Stated for every continuous version `Y` of `𝐅`. -/
theorem wedge_brownianSL_eq_add_martingale (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    ∃ N : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t => N t ω) ∧
      Martingale N (augmentedFiltration P G hG.measurable) P ∧
      Martingale (fun t ω => N t ω ^ 2 - bK d k * t) (augmentedFiltration P G hG.measurable) P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Real.log (wedgeNorm fun a => (Y t ω)ᵀ *ᵥ e a) = aK d k * t + N t ω :=
  by exact MatrixChaos.Provider.wedge_brownianSL_eq_add_martingale hd hG hY hk hkd he

end MatrixChaos
