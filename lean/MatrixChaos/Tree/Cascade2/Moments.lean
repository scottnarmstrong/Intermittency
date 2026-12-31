module

public import MatrixChaos.Tree.Cascade2.Increments
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
public import MatrixChaos.Frozen.Defs.tensorAExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Joint moments of the length cascade -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Cascade2

variable {d m : ℕ} (T : RootedMetricTree m)

private theorem sum_path_eq_sum_edges [Fintype T.G.edgeSet] (v : T.V)
    (f : Sym2 T.V → ℝ) :
    open Classical in
    ∑ E ∈ (T.path v).edges.toFinset, f E =
      ∑ E : T.G.edgeSet, if T.Prec E v then f E else 0 := by
  classical
  let s := (Finset.univ : Finset T.G.edgeSet).image Subtype.val
  have hs (E : Sym2 T.V) : E ∈ s ↔ E ∈ T.G.edgeSet := by simp [s]
  have heq : (T.path v).edges.toFinset = s.filter (fun E => T.Prec E v) := by
    apply Finset.ext
    intro E
    rw [Finset.mem_filter, hs, List.mem_toFinset]
    exact ⟨fun h => ⟨(T.path v).edges_subset_edgeSet h, h⟩, And.right⟩
  rw [heq, Finset.sum_filter, Finset.sum_subtype s hs]

private theorem sum_weighted_paths [Fintype T.G.edgeSet] (p : Fin m → ℝ)
    (f : Sym2 T.V → ℝ) :
    open Classical in
    ∑ i, (∑ E ∈ (T.path (T.mark i)).edges.toFinset, f E) * p i =
      ∑ E : T.G.edgeSet, (∑ i, if T.Prec E (T.mark i) then p i else 0) * f E := by
  classical
  simp_rw [sum_path_eq_sum_edges T, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_comm]

private theorem integrable_prod_indep {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : iIndepFun X P) (hInt : ∀ i, Integrable (X i) P) (s : Finset ι) :
    Integrable (fun ω => ∏ i ∈ s, X i ω) P := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.prod_empty] using (integrable_const (1 : ℝ))
  | cons i s hi ih =>
    have hs : (∏ j ∈ s, X j) = fun ω => ∏ j ∈ s, X j ω :=
      funext fun ω => by rw [Finset.prod_apply]
    have hp : Integrable (∏ j ∈ s, X j) P := hs.symm ▸ ih
    have hm := (hX.indepFun_finsetProd_of_notMem₀ (fun j => (hInt j).aemeasurable) hi).symm.integrable_mul
      (hInt i) hp
    apply hm.congr
    exact Filter.Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, hs, Finset.prod_cons]

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σS2 σΩ2 : ℝ}

open Classical in
/-- The length moment with an arbitrary deterministic exponential tilt in the height. -/
private theorem leftCascade_moment (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ β)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (r : ℝ) (p : Fin m → ℝ) :
    Integrable (fun ω => ∏ i, (Real.exp (-r * T.height i) *
      euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e)) ^ p i) P ∧
    ∫ ω, ∏ i, (Real.exp (-r * T.height i) *
      euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e)) ^ p i ∂P =
      Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
        (β ^ 2 * tensorAExp d σS2 σΩ2 (∑ i, if T.Prec E (T.mark i) then p i else 0) -
          r * (∑ i, if T.Prec E (T.mark i) then p i else 0))) := by
  classical
  have := T.finite
  let : Fintype T.G.edgeSet := Fintype.ofFinite _
  obtain ⟨ξ, hind, hlaw, hpaths⟩ := leftCascade T hd hS hΩ hne hG₀ β hΞ he
  let weight (E : Sym2 T.V) := ∑ i, if T.Prec E (T.mark i) then p i else 0
  let X (E : T.G.edgeSet) (ω : Ω) := ξ E ω - r * T.len E
  let Z (E : T.G.edgeSet) (ω : Ω) := Real.exp (weight E * X E ω)
  have hX (E : T.G.edgeSet) : HasLaw (X E)
      (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * T.len E - r * T.len E)
        (Real.toNNReal (β ^ 2 * tensorB d σS2 * T.len E))) P :=
    gaussianReal_sub_const (hlaw E E.property) _
  have hZ (E : T.G.edgeSet) : Integrable (Z E) P :=
    (hX E).integrable_comp (integrable_exp_mul_gaussianReal _)
  have hZi : iIndepFun Z P :=
    hind.comp (fun E x => Real.exp (weight E * (x - r * T.len E))) (fun _ => by fun_prop)
  have hEq : (fun ω => ∏ i, (Real.exp (-r * T.height i) *
      euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e)) ^ p i) =ᵐ[P]
      fun ω => ∏ E, Z E ω := by
    filter_upwards [ae_all_iff.2 hpaths] with ω hω
    let f (E : Sym2 T.V) := ξ E ω - r * T.len E
    have hlog (i : Fin m) :
        (Real.exp (-r * T.height i) *
          euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e)) ^ p i =
        Real.exp ((∑ E ∈ (T.path (T.mark i)).edges.toFinset, f E) * p i) := by
      obtain ⟨hpos, heq⟩ := hω (T.mark i)
      rw [Real.rpow_def_of_pos (mul_pos (Real.exp_pos _) hpos),
        Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp, heq,
        RootedMetricTree.height, Finset.mul_sum]
      congr 2
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro E _
      dsimp [f]
      ring
    simp_rw [hlog]
    rw [← Real.exp_sum, sum_weighted_paths T p f, Real.exp_sum]
  refine ⟨(integrable_prod_indep hZi hZ Finset.univ).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq,
    hZi.integral_fun_prod_eq_prod_integral (fun E => (hZ E).aestronglyMeasurable)]
  have hB : 0 ≤ tensorB d σS2 := by unfold tensorB; positivity
  have hm (E : T.G.edgeSet) :
      ∫ ω, Z E ω ∂P = Real.exp (T.len E *
        (β ^ 2 * tensorAExp d σS2 σΩ2 (weight E) - r * weight E)) := by
    change mgf (X E) P (weight E) = _
    rw [mgf_gaussianReal (hX E), Real.coe_toNNReal _
      (mul_nonneg (mul_nonneg (sq_nonneg β) hB) (T.len_nonneg E E.property))]
    congr 1
    unfold tensorAExp
    ring
  simp_rw [hm, ← Real.exp_sum]
  congr 1
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

open Classical in
/-- Proposition 2.8(ii), (e.cascade.p) and (e.cascade.q): for all real `p_i`, `q_i`, with
`p(E) := ∑_{i : E ≺ v_i} p_i`, `q(E) := ∑_{i : E ≺ v_i} q_i` and sums over the edges,
`E[∏ |𝐇^𝒯(v_i) e|^{p_i}] = exp(β² ∑_E |E| A_𝖢(p(E)))` and
`E[∏ (e^{-c(𝖢) β² λ_i} |𝐇^𝒯(v_i) e|²)^{q_i}] = exp(2 b(𝖢) β² ∑_E |E| (q(E)² - q(E)))`. -/
theorem leftCascade_moments (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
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
  by
    have := T.finite
    have hf : T.G.edgeSet.Finite := Set.toFinite _
    constructor
    · intro p
      have h := leftCascade_moment T hd hS hΩ hne hG₀ β hΞ he 0 p
      rw [mul_finsum_mem' _ _ hf]
      simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, sub_zero, mul_left_comm] using h
    · intro q
      let c := tensorC σS2 σΩ2 * β ^ 2
      have h := leftCascade_moment T hd hS hΩ hne hG₀ β hΞ he (c / 2) (fun i => 2 * q i)
      have hpow (x : ℝ) (hx : 0 ≤ x) (t z : ℝ) :
          (Real.exp (-(c / 2) * t) * x) ^ (2 * z) =
            (Real.exp (-(c * t)) * x ^ 2) ^ z := by
        rw [Real.rpow_mul (mul_nonneg (Real.exp_pos _).le hx),
          Real.rpow_two, mul_pow, ← Real.exp_nat_mul]
        congr 3
        ring
      have hEq (ω : Ω) :
          (∏ i, (Real.exp (-(c / 2) * T.height i) *
            euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e)) ^ (2 * q i)) =
          ∏ i, (Real.exp (-(c * T.height i)) *
            euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2) ^ q i := by
        apply Finset.prod_congr rfl
        intro i _
        exact hpow _ (Real.sqrt_nonneg _) _ _
      simp_rw [hEq] at h
      refine ⟨h.1, h.2.trans ?_⟩
      rw [mul_finsum_mem' _ _ hf]
      congr 1
      apply congrArg finsum
      funext E
      apply congrArg finsum
      funext _
      have hsum : (∑ i, if T.Prec E (T.mark i) then 2 * q i else 0) =
          2 * ∑ i, if T.Prec E (T.mark i) then q i else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp
      rw [hsum]
      unfold tensorAExp tensorA c
      ring

end MatrixChaos.Cascade2
