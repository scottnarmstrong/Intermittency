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
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.exists_lognormalCascade_brownianSL_tree
import MatrixChaos.Frozen.identDistrib_edgeProduct_brownianSL
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The lognormal cascade as a function of the tree products

For `e ∈ S^{d-1}`, the vector `(e^{-λ_i} |𝐅^𝒯(v_i) e|²)_i` has the law of the products along the paths
of independent factors `exp(2 b^{1/2} N_E - 2 b |E|)`, `N_E ≐ 𝒩(0, |E|)`, whatever the probability
space carrying the `N_E`: the joint law of independent variables is fixed by the marginals
(`sections/07-pf-composition.tex:71`, Proposition 2.8(iii)).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d m : ℕ}

/-- The map `M ↦ (e^{-λ_i} |M_i e|²)_i` from tuples of matrices to cascades. -/
@[expose] noncomputable def cascadeMap (lam : Fin m → ℝ) (e : Fin d → ℝ)
    (M : Fin m → Matrix (Fin d) (Fin d) ℝ) (i : Fin m) : ℝ :=
  Real.exp (-lam i) * euclidNorm (M i *ᵥ e) ^ 2

theorem continuous_cascadeMap (lam : Fin m → ℝ) (e : Fin d → ℝ) :
    Continuous (cascadeMap lam e) := by
  refine continuous_pi fun i => continuous_const.mul ?_
  have hentry (a b : Fin d) : Continuous fun M : Fin m → Matrix (Fin d) (Fin d) ℝ => M i a b :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply i))
  simp only [euclidNorm, Matrix.mulVec, dotProduct]
  have : ∀ M : Fin m → Matrix (Fin d) (Fin d) ℝ, 0 ≤ ∑ a, (∑ b, M i a b * e b) * ∑ b, M i a b * e b :=
    fun M => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [Real.sq_sqrt (this _)]
  fun_prop

/-- `|A e| ≤ |A|_F` for a unit vector `e`. -/
theorem euclidNorm_mulVec_le_frobNorm {A : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ}
    (he : e ⬝ᵥ e = 1) : euclidNorm (A *ᵥ e) ≤ frobNorm A := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (frobNorm_nonneg _) ?_
  have hnn : 0 ≤ (A *ᵥ e) ⬝ᵥ (A *ᵥ e) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [euclidNorm, Real.sq_sqrt hnn, frobNorm_sq_eq_sum_entries]
  simp only [dotProduct, ← sq, Matrix.mulVec] at he ⊢
  exact Finset.sum_le_sum fun i _ => by
    simpa only [he, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) e

open Classical in
/-- The cascade `(e^{-λ_i} |𝐅^𝒯(v_i) e|²)_i` has the law of the path products of independent
lognormal factors, on every probability space carrying the `N_E`. -/
theorem identDistrib_cascade (hd : 2 ≤ d) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (T : RootedMetricTree m) {lam : Fin m → ℝ}
    (hTh : T.height = lam) {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (N : Sym2 T.V → Ω₂ → ℝ) (hind : iIndepFun (fun E : T.G.edgeSet => N E) P₂)
    (hlaw : ∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) :
    IdentDistrib (fun ω => cascadeMap lam e (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)))
      (fun ω i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
        Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) P₁ P₂ := by
  obtain ⟨N₁, hi₁, hl₁, hae⟩ := exists_lognormalCascade_brownianSL_tree hd hG₀ T hΞ he
  let : Finite T.V := T.finite
  let Cas (n : Sym2 T.V → ℝ) (i : Fin m) : ℝ := ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
    Real.exp (2 * Real.sqrt (bHat d) * n E - 2 * bHat d * T.len E)
  let ext (z : T.G.edgeSet → ℝ) (E : Sym2 T.V) : ℝ := if h : E ∈ T.G.edgeSet then z ⟨E, h⟩ else 0
  have hmeas : Measurable fun z => Cas (ext z) := by
    refine Measurable.of_eval fun i => Finset.measurable_prod _ fun E _ => ?_
    refine Real.measurable_exp.comp ((measurable_const.mul ?_).sub measurable_const)
    by_cases h : E ∈ T.G.edgeSet
    · simpa only [ext, h, ↓reduceDIte] using measurable_pi_apply (⟨E, h⟩ : T.G.edgeSet)
    · simp only [ext, h, ↓reduceDIte]
      exact measurable_const
  have hcas (n : Sym2 T.V → ℝ) (i : Fin m) : Cas (ext fun E => n E) i = Cas n i :=
    Finset.prod_congr rfl fun E hE => by
      have : E ∈ T.G.edgeSet := (T.path (T.mark i)).edges_subset_edgeSet
        (List.mem_toFinset.1 hE)
      simp only [ext, this, ↓reduceDIte]
  have hpi := (IdentDistrib.pi (fun E : T.G.edgeSet => (hl₁ E E.2).identDistrib (hlaw E E.2)) hi₁
    hind).comp hmeas
  have hZ := (identDistrib_edgeProduct_brownianSL hd hG₀ (T := T) (T' := T) rfl rfl hΞ hΞ
    ).aemeasurable_fst
  have hm1 : AEMeasurable (fun ω => cascadeMap lam e
      (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ :=
    (show Continuous fun A : Fin m → Fin d → Fin d → ℝ => cascadeMap lam e
      (fun i => Matrix.of (A i)) from continuous_cascadeMap lam e).measurable.comp_aemeasurable
      (show AEMeasurable (fun ω i => Matrix.of.symm (T.edgeProduct (fun E => Ξ E ω) (T.mark i)))
        P₁ from hZ)
  refine (IdentDistrib.of_ae_eq hm1 (g := fun ω i => Cas (N₁ · ω) i) ?_).trans ?_
  · filter_upwards [hae] with ω h
    funext i
    simp only [cascadeMap, ← hTh]
    exact h i
  · have e₁ : (fun ω => Cas (ext fun E : T.G.edgeSet => N₁ E ω)) =
        fun ω => Cas (fun E => N₁ E ω) := funext fun ω => funext fun i => hcas (fun E => N₁ E ω) i
    have e₂ : (fun ω => Cas (ext fun E : T.G.edgeSet => N E ω)) =
        fun ω => Cas (fun E => N E ω) := funext fun ω => funext fun i => hcas (fun E => N E ω) i
    simp only [Function.comp_def, e₁, e₂] at hpi
    exact hpi

/-- The moments of the cascade are continuous functions of polynomial growth of the tuple of
matrices. -/
theorem cascadeMap_prod_rpow_bound {lam : Fin m → ℝ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) :
    Continuous (fun M => ∏ i, cascadeMap lam e M i ^ q i) ∧
      ∃ (C : ℝ) (k : ℕ), ∀ M : Fin m → Matrix (Fin d) (Fin d) ℝ,
        |∏ i, cascadeMap lam e M i ^ q i| ≤ C * (1 + ∑ i, frobNorm (M i)) ^ k := by
  have hnn (M : Fin m → Matrix (Fin d) (Fin d) ℝ) (i : Fin m) : 0 ≤ cascadeMap lam e M i :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine ⟨continuous_finsetProd _ fun i _ => ((Real.continuous_rpow_const (hq i)).comp
    ((continuous_apply i).comp (continuous_cascadeMap lam e))), ∏ i, Real.exp (-lam i) ^ q i,
    ⌈∑ i, 2 * q i⌉₊, fun M => ?_⟩
  set w : ℝ := 1 + ∑ i, frobNorm (M i) with hw
  have hw1 : 1 ≤ w := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _)
  have hcm (i : Fin m) : cascadeMap lam e M i ≤ Real.exp (-lam i) * w ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 : euclidNorm (M i *ᵥ e) ≤ w :=
      (euclidNorm_mulVec_le_frobNorm he).trans
        ((Finset.single_le_sum (f := fun i => frobNorm (M i)) (fun _ _ => frobNorm_nonneg _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    have h0 : 0 ≤ euclidNorm (M i *ᵥ e) := Real.sqrt_nonneg _
    exact pow_le_pow_left₀ h0 h1 2
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hnn M i) _)]
  calc ∏ i, cascadeMap lam e M i ^ q i ≤ ∏ i, (Real.exp (-lam i) ^ q i * w ^ (2 * q i)) := by
        refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hnn M i) (q i)) (fun i _ => ?_)
        calc cascadeMap lam e M i ^ q i ≤ (Real.exp (-lam i) * w ^ 2) ^ q i :=
              Real.rpow_le_rpow (hnn M i) (hcm i) (hq i)
          _ = _ := by
            rw [Real.mul_rpow (Real.exp_pos _).le (sq_nonneg _), ← Real.rpow_natCast,
              ← Real.rpow_mul (by linarith)]
            norm_num [mul_comm]
    _ = (∏ i, Real.exp (-lam i) ^ q i) * w ^ (∑ i, 2 * q i) := by
        rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos (by linarith)]
    _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1 (Nat.le_ceil _))
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (Real.exp_pos _).le _)

end MatrixChaos
