module

import MatrixChaos.Provider.integral_prod_norm_rpow_leftBrownian_tree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorAExp
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_prod_norm_rpow_leftBrownian_tree`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:155-160`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {σS2 σΩ2 : ℝ}

open Classical in
/-- Proposition 2.8(ii), (e.cascade.p) and (e.cascade.q): for all real `p_i`, `q_i`, with
`p(E) := ∑_{i : E ≺ v_i} p_i`, `q(E) := ∑_{i : E ≺ v_i} q_i` and sums over the edges,
`E[∏ |𝐇^𝒯(v_i) e|^{p_i}] = exp(β² ∑_E |E| A_𝖢(p(E)))` and
`E[∏ (e^{-c(𝖢) β² λ_i} |𝐇^𝒯(v_i) e|²)^{q_i}] = exp(2 b(𝖢) β² ∑_E |E| (q(E)² - q(E)))`. -/
theorem integral_prod_norm_rpow_leftBrownian_tree (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ) {m : ℕ}
    (T : RootedMetricTree m) {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ β)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    (∀ p : Fin m → ℝ,
      Integrable (fun ω => ∏ i, euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e)
        ^ p i) P ∧
      ∫ ω, ∏ i, euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ p i ∂P =
        Real.exp (β ^ 2 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          tensorAExp d σS2 σΩ2 (∑ i, if T.Prec E (T.mark i) then p i else 0))) ∧
    ∀ q : Fin m → ℝ,
      Integrable (fun ω => ∏ i, (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * T.height i)) *
        euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2) ^ q i) P ∧
      ∫ ω, ∏ i, (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * T.height i)) *
        euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2) ^ q i ∂P =
        Real.exp (2 * tensorB d σS2 * β ^ 2 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ i, if T.Prec E (T.mark i) then q i else 0) ^ 2 -
            ∑ i, if T.Prec E (T.mark i) then q i else 0)) :=
  by exact MatrixChaos.Provider.integral_prod_norm_rpow_leftBrownian_tree hd hS hΩ hne hG₀ β T hΞ he

end MatrixChaos
