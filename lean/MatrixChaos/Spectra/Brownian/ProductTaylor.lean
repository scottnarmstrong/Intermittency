module

public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-! # Quadratic Taylor expansion of a finite product

The expansion of a product of functions with quadratic expansions at the origin. The mixed
quadratic terms are the products of the linear terms of different factors. -/

public section

open Asymptotics Filter Topology

namespace MatrixChaos

private theorem prod_quadratic_isBigO {α ι : Type*} {l : Filter α} {r : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) {f L Q : ι → α → ℝ} (hL : ∀ i, L i =O[l] r)
    (hQ : ∀ i, Q i =O[l] fun x => r x ^ 2)
    (hf : ∀ i, (fun x => f i x - 1 - L i x - Q i x) =O[l] fun x => r x ^ 3) (s : Finset ι) :
    (fun x => ∏ i ∈ s, f i x - 1 - ∑ i ∈ s, L i x -
      (∑ i ∈ s, Q i x + ((∑ i ∈ s, L i x) ^ 2 - ∑ i ∈ s, L i x ^ 2) / 2)) =O[l]
      fun x => r x ^ 3 := by
  classical
  have h₁ : r =O[l] fun _ => (1 : ℝ) := hr.isBigO_one ℝ
  have hp (n : ℕ) : (fun x => r x ^ n) =O[l] fun _ => (1 : ℝ) := by
    simpa only [one_pow] using h₁.pow n
  induction s using Finset.induction_on with
  | empty =>
    refine (isBigO_zero (fun x => r x ^ 3) l).congr_left fun x => ?_
    simp
  | insert a s ha ih =>
    let M := fun x => ∑ i ∈ s, L i x
    let q := fun x => ∑ i ∈ s, Q i x + (M x ^ 2 - ∑ i ∈ s, L i x ^ 2) / 2
    let e := fun x => ∏ i ∈ s, f i x - 1 - M x - q x
    have hM : M =O[l] r := IsBigO.fun_sum fun i _ => hL i
    have hq : q =O[l] fun x => r x ^ 2 := by
      have hsq := (hM.pow 2).sub (IsBigO.fun_sum fun i (_ : i ∈ s) => (hL i).pow 2)
      refine ((IsBigO.fun_sum fun i (_ : i ∈ s) => hQ i).add
        (hsq.const_mul_left (1 / 2))).congr_left fun x => ?_
      dsimp only [q]
      ring
    have he : e =O[l] fun x => r x ^ 3 := ih
    have hone : (fun _ : α => (1 : ℝ)) =O[l] fun _ => (1 : ℝ) := isBigO_refl _ _
    have hP : (fun x => 1 + M x + q x + e x) =O[l] fun _ => (1 : ℝ) :=
      ((hone.add (hM.trans h₁)).add (hq.trans (hp 2))).add (he.trans (hp 3))
    have hA : (fun x => 1 + L a x + Q a x) =O[l] fun _ => (1 : ℝ) :=
      (hone.add ((hL a).trans h₁)).add ((hQ a).trans (hp 2))
    have t₁ := ((hf a).mul hP).congr_right (g₂ := fun x => r x ^ 3) fun x => mul_one _
    have t₂ := (hA.mul he).congr_right (g₂ := fun x => r x ^ 3) fun x => one_mul _
    have t₃ := ((hL a).mul hq).congr_right (g₂ := fun x => r x ^ 3) fun x => by ring
    have t₄ := ((hQ a).mul hM).congr_right (g₂ := fun x => r x ^ 3) fun x => by ring
    have t₅ := (((hQ a).mul hq).congr_right (g₂ := fun x => r x ^ 3 * r x) fun x => by ring).trans
      (((isBigO_refl (fun x => r x ^ 3) l).mul h₁).congr_right fun x => mul_one _)
    refine ((((t₁.add t₂).add t₃).add t₄).add t₅).congr_left fun x => ?_
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    dsimp only [e, q, M]
    ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The quadratic part of a product of functions with linear parts `L i` and quadratic parts
`B i`: the sum of the `B i` and of the mixed products `L i ⊗ L j`, `i ≠ j`, with weight `1/2`. -/
noncomputable def prodQuadratic {ι : Type*} [Fintype ι] (L : ι → V →L[ℝ] ℝ)
    (B : ι → V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i, B i + (1 / 2 : ℝ) • ((∑ i, L i).smulRight (∑ i, L i) - ∑ i, (L i).smulRight (L i))

theorem prodQuadratic_apply_diag {ι : Type*} [Fintype ι] (L : ι → V →L[ℝ] ℝ)
    (B : ι → V →L[ℝ] V →L[ℝ] ℝ) (x : V) :
    prodQuadratic L B x x = ∑ i, B i x x + ((∑ i, L i x) ^ 2 - ∑ i, L i x ^ 2) / 2 := by
  simp only [prodQuadratic, add_apply, sub_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, pow_two]
  ring

/-- Local cubic bounds for the factors give a local cubic bound for the product. -/
theorem exists_prod_cubic {ι : Type*} [Fintype ι] {ρ : V → ℝ} (hρ : ∀ x, ‖x‖ ≤ ρ x)
    {f : ι → V → ℝ} {L : ι → V →L[ℝ] ℝ} {B : ι → V →L[ℝ] V →L[ℝ] ℝ}
    (h : ∀ i, ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ x, ρ x < ε →
      |f i x - 1 - L i x - B i x x| ≤ K * ρ x ^ 3) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ x, ρ x < ε →
      |∏ i, f i x - 1 - (∑ i, L i) x - prodQuadratic L B x x| ≤ K * ρ x ^ 3 := by
  let l := comap ρ (𝓝 0)
  have hρ₀ (x : V) : 0 ≤ ρ x := (norm_nonneg x).trans (hρ x)
  have hn (x : V) (n : ℕ) : ‖ρ x ^ n‖ = ρ x ^ n := Real.norm_of_nonneg (pow_nonneg (hρ₀ x) n)
  have hev {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in l, ρ x < ε := tendsto_comap.eventually (gt_mem_nhds hε)
  have hL (i : ι) : (fun x => L i x) =O[l] ρ :=
    IsBigO.of_bound ‖L i‖ (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hρ₀ x)]
      exact (L i).le_opNorm_of_le (hρ x))
  have hB (i : ι) : (fun x => B i x x) =O[l] fun x => ρ x ^ 2 :=
    IsBigO.of_bound ‖B i‖ (Eventually.of_forall fun x => by
      rw [hn, pow_two, ← mul_assoc]
      exact (B i x).le_of_opNorm_le_of_le ((B i).le_opNorm_of_le (hρ x)) (hρ x))
  have hf (i : ι) : (fun x => f i x - 1 - L i x - B i x x) =O[l] fun x => ρ x ^ 3 := by
    obtain ⟨ε, K, hε, -, H⟩ := h i
    exact IsBigO.of_bound K ((hev hε).mono fun x hx => by rw [hn]; exact H x hx)
  obtain ⟨K, hK, H⟩ := (prod_quadratic_isBigO tendsto_comap hL hB hf Finset.univ).exists_nonneg
  obtain ⟨u, hu, hs⟩ := mem_comap.mp H.bound
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ε, K, hε, hK, fun x hx => ?_⟩
  have hxu : ρ x ∈ u := hb (by rwa [mem_ball_zero_iff, Real.norm_of_nonneg (hρ₀ x)])
  have := hs hxu
  rw [Set.mem_ofPred_eq, hn] at this
  rwa [prodQuadratic_apply_diag, sum_apply]

end MatrixChaos
