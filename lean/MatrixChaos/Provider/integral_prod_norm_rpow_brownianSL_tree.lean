module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Tree.Cascade2.Moments
import MatrixChaos.Tree.Cascade2.Specialization

/-! Proof of `MatrixChaos.integral_prod_norm_rpow_brownianSL_tree`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- Proposition 2.8(iii) for (ii), the moment formulas with `A_d` and `c(Ĉ) = 1`:
`E[∏ |𝐅^𝒯(v_i) e|^{p_i}] = exp(∑_E |E| A_d(p(E)))` and
`E[∏ (e^{-λ_i} |𝐅^𝒯(v_i) e|²)^{q_i}] = exp(2 b ∑_E |E| (q(E)² - q(E)))`. -/
theorem integral_prod_norm_rpow_brownianSL_tree (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (T : RootedMetricTree m)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    (∀ p : Fin m → ℝ,
      Integrable (fun ω => ∏ i, euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e)
        ^ p i) P ∧
      ∫ ω, ∏ i, euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ p i ∂P =
        Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          chatAExp d (∑ i, if T.Prec E (T.mark i) then p i else 0))) ∧
    ∀ q : Fin m → ℝ,
      Integrable (fun ω => ∏ i, (Real.exp (-T.height i) *
        euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2) ^ q i) P ∧
      ∫ ω, ∏ i, (Real.exp (-T.height i) *
        euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2) ^ q i ∂P =
        Real.exp (2 * bHat d * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ i, if T.Prec E (T.mark i) then q i else 0) ^ 2 -
            ∑ i, if T.Prec E (T.mark i) then q i else 0)) :=
  by
    have hc : tensorC (1 / 2) (1 / 2) = 1 := by norm_num [tensorC]
    have h := Cascade2.leftCascade_moments T hd (by norm_num) (by norm_num)
      (by norm_num) hG₀ 1 (Cascade2.slEdgeFamily_left hd hG₀ hΞ) he
    simpa only [one_pow, one_mul, mul_one, hc, bHat, chatAExp] using h

end MatrixChaos.Provider
