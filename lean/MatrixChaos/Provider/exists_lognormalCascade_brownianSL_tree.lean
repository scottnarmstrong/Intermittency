module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.euclidNorm
import MatrixChaos.Tree.Cascade2.Increments
import MatrixChaos.Tree.Cascade2.Specialization
import MatrixChaos.Frozen.bHat_eq
import MatrixChaos.Frozen.Defs.aHat
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Proof of `MatrixChaos.exists_lognormalCascade_brownianSL_tree`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- Proposition 2.8(iii), last sentence: `(e^{-λ_i} |𝐅^𝒯(v_i) e|²)_i` is a scalar lognormal
cascade on `𝒯`: there are independent `N_E ≐ 𝒩(0, |E|)` such that, almost surely, for every
`i`, `e^{-λ_i} |𝐅^𝒯(v_i) e|² = ∏_{E ≺ v_i} exp(2 b^{1/2} N_E - 2 b |E|)`. -/
theorem exists_lognormalCascade_brownianSL_tree (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (T : RootedMetricTree m)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ N : Sym2 T.V → Ω → ℝ, iIndepFun (fun E : T.G.edgeSet => N E) P ∧
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P) ∧
      ∀ᵐ ω ∂P, ∀ i, Real.exp (-T.height i) *
          euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2 =
        ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
          Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E) :=
  by
    obtain ⟨ξ, hi, hl, hpath⟩ := Cascade2.leftCascade T hd (by norm_num) (by norm_num)
      (by norm_num) hG₀ 1 (Cascade2.slEdgeFamily_left hd hG₀ hΞ) he
    have hξ (E : Sym2 T.V) (hE : E ∈ T.G.edgeSet) :
        HasLaw (ξ E) (gaussianReal (aHat d * T.len E) (Real.toNNReal (bHat d * T.len E))) P := by
      simpa only [one_pow, one_mul, aHat, bHat] using hl E hE
    have hb : 0 < bHat d := by rw [bHat_eq hd]; positivity
    have hs : 0 < Real.sqrt (bHat d) := Real.sqrt_pos.2 hb
    let N (E : Sym2 T.V) (ω : Ω) := (ξ E ω - aHat d * T.len E) / Real.sqrt (bHat d)
    refine ⟨N, hi.comp (fun E x => (x - aHat d * T.len E) / Real.sqrt (bHat d))
      (fun _ => by fun_prop), ?_, ?_⟩
    · intro E hE
      have hN := gaussianReal_div_const (gaussianReal_sub_const (hξ E hE) (aHat d * T.len E))
        (Real.sqrt (bHat d))
      have hvar : Real.toNNReal (bHat d * T.len E) /
          NNReal.mk (Real.sqrt (bHat d) ^ 2) (sq_nonneg _) = (T.len E).toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_div, Real.coe_toNNReal _ (mul_nonneg hb.le (T.len_nonneg E hE)),
          NNReal.coe_mk, Real.sq_sqrt hb.le, Real.coe_toNNReal _ (T.len_nonneg E hE)]
        exact mul_div_cancel_left₀ _ hb.ne'
      simpa only [N, sub_self, zero_div, hvar] using hN
    · have := T.finite
      have hA : 2 * aHat d + 2 * bHat d = 1 := by
        have hc : tensorC (1 / 2) (1 / 2) = 1 := by norm_num [tensorC]
        unfold aHat bHat tensorA
        rw [hc]
        ring
      filter_upwards [ae_all_iff.2 hpath] with ω hω i
      obtain ⟨hpos, hlog⟩ := hω (T.mark i)
      rw [← Real.exp_sum, ← Real.exp_log (mul_pos (Real.exp_pos _) (sq_pos_of_pos hpos)),
        Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hpos.ne'), Real.log_exp,
        Real.log_pow, hlog, RootedMetricTree.height, ← Finset.sum_neg_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro E _
      dsimp [N]
      rw [show 2 * Real.sqrt (bHat d) *
          ((ξ E ω - aHat d * T.len E) / Real.sqrt (bHat d)) =
          2 * (ξ E ω - aHat d * T.len E) by field_simp]
      linear_combination (T.len E) * hA

end MatrixChaos.Provider
