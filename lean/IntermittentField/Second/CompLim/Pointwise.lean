module

public import IntermittentField.Second.Expand.Delta
public import AnomalousScaling.Frozen.Defs.cube
import IntermittentField.Second.Frac.Energy
import AnomalousScaling.Model.Basic.Domains

/-! # The pathwise estimate behind (e.second.comp)

Source: *The intermittent field*, `sections/10-second.tex:79-87`. For maps `F j s` of `D` into
itself with `γ^{-1/2}(F j ± − id)` close to `± c ψ j` in `C¹(K)`, the sign difference `δ` of the
composite, divided by `γ`, is close to `c² Dψ_a ψ_b` (`a` the later and `b` the earlier of the two
marked maps). On the good event `√γ z ≤ δ` this is the second-order expansion `sbexp_delta_comp`; on
the bad event it is the crude bound `|δU| ≤ diam D`, absorbed into powers of `√γ z / δ`.
-/

public section

open Metric Set Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

private lemma sbcomp_foldl_mapsTo {E : Type*} {s : Set E} (l : List (E → E))
    (h : ∀ g ∈ l, MapsTo g s s) :
    MapsTo (l.foldl (fun G g ↦ g ∘ G) id) s s := by
  suffices ∀ G : E → E, MapsTo G s s → MapsTo (l.foldl (fun G g ↦ g ∘ G) G) s s from
    this id (mapsTo_id s)
  induction l with
  | nil => exact fun _ hG ↦ hG
  | cons g l ih =>
    exact fun G hG ↦ ih (fun g' hg' ↦ h g' (List.mem_cons_of_mem g hg')) (g ∘ G)
      ((h g List.mem_cons_self).comp hG)

/-- **The pathwise estimate** (10:79-87). Let the maps `F j s` of `D` into itself be `C¹` on `D`,
`F j true`, `F j false` the two signs of the `j`-th map, applied in the order of `j`; the marked maps
`j₀`, `j₁` carry the signs `s₀`, `s₁` and every other map the sign `+`. On `K ⊆ D ∩ closedBall`,
let `‖ψ j‖_{C¹} ≤ p j`, `‖γ^{-1/2}(F j ± − id) ∓ c ψ j‖_{C¹} ≤ e j`, and let `w j` bound the modulus
of `Dψ j` at distance `δ` from `x`. With `a` the later and `b` the earlier marked map,
`γ⁻¹ δU(x) − c² Dψ_a(x) ψ_b(x)` is bounded by the displayed polynomial, `z = ∑ (e j + 2 c p j)`. -/
theorem sbcomp_point {n : ℕ} (F : Fin n → Bool → Vec d → Vec d) (ψ : Fin n → Vec d → Vec d)
    {j₀ j₁ a b : Fin n} (hj : j₀ ≠ j₁)
    (hab : if j₁ < j₀ then a = j₀ ∧ b = j₁ else a = j₁ ∧ b = j₀)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c)
    (hF : ∀ j s, MapsTo (F j s) (cube (0 : Vec d) 0) (cube (0 : Vec d) 0))
    (hF1 : ∀ j s, ContDiffOn ℝ 1 (F j s) (cube (0 : Vec d) 0))
    (hψ : ∀ j, ContDiffOn ℝ 1 (ψ j) (cube (0 : Vec d) 0))
    {K : Set (Vec d)} (hKD : K ⊆ cube (0 : Vec d) 0) {x : Vec d} {δ : ℝ} (hδ : 0 < δ)
    (hx : closedBall x δ ⊆ K) {p e w : Fin n → ℝ}
    (hp : ∀ j, ∀ y ∈ K, ‖ψ j y‖ ≤ p j ∧ ‖fderiv ℝ (ψ j) y‖ ≤ p j)
    (he : ∀ j s, ∀ y ∈ K,
      ‖γ ^ (-(1 / 2 : ℝ)) • (F j s y - y) - (if s then c else -c) • ψ j y‖ ≤ e j ∧
      ‖fderiv ℝ (fun y ↦ γ ^ (-(1 / 2 : ℝ)) • (F j s y - y) - (if s then c else -c) • ψ j y) y‖ ≤
        e j)
    (hw : ∀ j, ∀ y ∈ K, dist y x ≤ δ → ‖fderiv ℝ (ψ j) y - fderiv ℝ (ψ j) x‖ ≤ w j) :
    ‖γ⁻¹ • sbexpDelta (fun s₀ s₁ ↦ (List.ofFn fun j ↦
          F j (if j = j₀ then s₀ else if j = j₁ then s₁ else true)).foldl (fun G g ↦ g ∘ G) id x) -
        c ^ 2 • fderiv ℝ (ψ a) x (ψ b x)‖ ≤
      c * p a * e b + c * e a * p b + e a * e b +
        (∑ j, (c * w j + 2 * e j)) * (∑ j, (e j + 2 * c * p j)) +
        √γ * (∑ j, (e j + 2 * c * p j)) ^ 3 + γ / δ ^ 4 * (∑ j, (e j + 2 * c * p j)) ^ 4 +
        √γ / δ * (∑ j, (e j + 2 * c * p j)) * (c ^ 2 * p a * p b) := by
  have hD : IsOpen (cube (0 : Vec d) 0) := (AnomalousScaling.Model.cube_isDomain _ _).1
  have hxK : x ∈ K := hx (mem_closedBall_self hδ.le)
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ (norm_nonneg _).trans (hp j x hxK).1
  have he0 : ∀ j, 0 ≤ e j := fun j ↦ (norm_nonneg _).trans (he j true x hxK).1
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ (norm_nonneg _).trans (hw j x hxK (by simpa using hδ.le))
  set z := ∑ j, (e j + 2 * c * p j) with hz
  have hz0 : 0 ≤ z := Finset.sum_nonneg fun j _ ↦
    add_nonneg (he0 j) (mul_nonneg (mul_nonneg zero_le_two hc) (hp0 j))
  set r := √γ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hγ
  have hrγ : γ = r ^ 2 := (Real.sq_sqrt hγ.le).symm
  have hr' : γ ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow]
  have hwsum : 0 ≤ ∑ j, (c * w j + 2 * e j) := Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_nonneg hc (hw0 j)) (mul_nonneg zero_le_two (he0 j))
  have h1 : 0 ≤ c * p a * e b + c * e a * p b + e a * e b := by
    have := hp0 a; have := hp0 b; have := he0 a; have := he0 b; positivity
  have h2 : 0 ≤ (∑ j, (c * w j + 2 * e j)) * z + r * z ^ 3 := by positivity
  have h3 : 0 ≤ γ / δ ^ 4 * z ^ 4 := by positivity
  have h4 : 0 ≤ r / δ * z * (c ^ 2 * p a * p b) := by
    have := hp0 a; have := hp0 b; positivity
  set sg : Fin n → Bool → Bool → Bool :=
    fun j s₀ s₁ ↦ if j = j₀ then s₀ else if j = j₁ then s₁ else true with hsg
  have hv : ‖c ^ 2 • fderiv ℝ (ψ a) x (ψ b x)‖ ≤ c ^ 2 * p a * p b := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg c), mul_assoc]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ (ψ a) x).le_opNorm _).trans
      (mul_le_mul (hp a x hxK).2 (hp b x hxK).1 (norm_nonneg _) (hp0 a))) (sq_nonneg c)
  rcases le_or_gt (r * z) δ with hgood | hbad
  swap
  · have hU : ∀ s₀ s₁, (List.ofFn fun j ↦ F j (sg j s₀ s₁)).foldl (fun G g ↦ g ∘ G) id x ∈
        cube (0 : Vec d) 0 := fun s₀ s₁ ↦
      sbcomp_foldl_mapsTo _ (fun g hg ↦ by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
        exact hF _ _) (hKD hxK)
    have hdiam : ∀ y ∈ cube (0 : Vec d) 0, ∀ y' ∈ cube (0 : Vec d) 0, ‖y - y'‖ ≤ 1 := by
      intro y hy y' hy'
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      have h := abs_lt.1 (sofrac_mem_cube.1 hy i)
      have h' := abs_lt.1 (sofrac_mem_cube.1 hy' i)
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h.1, h.2, h'.1, h'.2]
    have hδU : ‖sbexpDelta (fun s₀ s₁ ↦
        (List.ofFn fun j ↦ F j (sg j s₀ s₁)).foldl (fun G g ↦ g ∘ G) id x)‖ ≤ 1 := by
      have : ∀ u v u' v' : Vec d, u - v - u' + v' = (u - v) - (u' - v') := fun _ _ _ _ ↦ by abel
      rw [sbexpDelta, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), this]
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
        (hdiam _ (hU _ _) _ (hU _ _)) (hdiam _ (hU _ _) _ (hU _ _)))) (by norm_num)).trans
        (by norm_num)
    have hq : 1 ≤ r * z / δ := (one_le_div hδ).2 hbad.le
    have hg : γ⁻¹ ≤ γ / δ ^ 4 * z ^ 4 := by
      have e1 : γ / δ ^ 4 * z ^ 4 = γ⁻¹ * (r * z / δ) ^ 4 := by
        rw [hrγ]; field_simp
      rw [e1]
      exact le_mul_of_one_le_right (inv_nonneg.2 hγ.le) (one_le_pow₀ hq)
    have hc2 : c ^ 2 * p a * p b ≤ r / δ * z * (c ^ 2 * p a * p b) := by
      rw [div_mul_eq_mul_div]
      exact le_mul_of_one_le_left (by have := hp0 a; have := hp0 b; positivity) hq
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
    have := (mul_le_of_le_one_right (inv_nonneg.2 hγ.le) hδU).trans hg
    linarith [hv.trans hc2]
  set σ : Bool → ℝ := fun s ↦ if s then c else -c with hσ
  have hσc : ∀ s, ‖σ s‖ = c := fun s ↦ by cases s <;> simp [hσ, abs_of_nonneg hc]
  set E : Fin n → Bool → Vec d → Vec d :=
    fun j s y ↦ γ ^ (-(1 / 2 : ℝ)) • (F j s y - y) - σ s • ψ j y with hE
  have hXE : ∀ j s y, F j s y - y = r • (E j s y + σ s • ψ j y) := fun j s y ↦ by
    rw [hE, sub_add_cancel, hr', smul_inv_smul₀ hr0.ne']
  have hdX : ∀ j s, ∀ y ∈ K, HasFDerivAt (fun y ↦ F j s y - y)
      (r • (fderiv ℝ (E j s) y + σ s • fderiv ℝ (ψ j) y)) y := by
    intro j s y hy
    have hFd := ((hF1 j s).contDiffAt (hD.mem_nhds (hKD hy))).differentiableAt one_ne_zero
    have hψd := ((hψ j).contDiffAt (hD.mem_nhds (hKD hy))).differentiableAt one_ne_zero
    have hEd : DifferentiableAt ℝ (E j s) y :=
      ((hFd.sub differentiableAt_id).fun_const_smul _).sub (hψd.fun_const_smul _)
    rw [show (fun y ↦ F j s y - y) = fun y ↦ r • (E j s y + σ s • ψ j y) from funext (hXE j s)]
    exact (hEd.hasFDerivAt.add (hψd.hasFDerivAt.const_smul (σ s))).const_smul r
  have hX : ∀ j s, ∀ y ∈ K, ‖F j s y - y‖ ≤ r * (e j + 2 * c * p j) := by
    intro j s y hy
    rw [hXE, norm_smul, Real.norm_of_nonneg hr0.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (he j s y hy).1 ?_)) hr0.le
    rw [norm_smul, hσc]
    nlinarith [(hp j y hy).1, mul_nonneg hc (hp0 j)]
  have hDX : ∀ j s, ∀ y ∈ K, ‖fderiv ℝ (fun y ↦ F j s y - y) y‖ ≤ r * (e j + 2 * c * p j) := by
    intro j s y hy
    rw [(hdX j s y hy).fderiv, norm_smul, Real.norm_of_nonneg hr0.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (he j s y hy).2 ?_)) hr0.le
    rw [norm_smul, hσc]
    nlinarith [(hp j y hy).2, mul_nonneg hc (hp0 j)]
  have hosc : ∀ j s, ∀ y ∈ closedBall x δ,
      ‖fderiv ℝ (fun y ↦ F j s y - y) y - fderiv ℝ (fun y ↦ F j s y - y) x‖ ≤
        r * (c * w j + 2 * e j) := by
    intro j s y hy
    have hsm : ∀ A B : Vec d →L[ℝ] Vec d, r • A - r • B = r • (A - B) := fun A B ↦
      (smul_sub r A B).symm
    rw [(hdX j s y (hx hy)).fderiv, (hdX j s x hxK).fderiv, hsm, norm_smul,
      Real.norm_of_nonneg hr0.le]
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    rw [add_sub_add_comm, show σ s • fderiv ℝ (ψ j) y - σ s • fderiv ℝ (ψ j) x =
      σ s • (fderiv ℝ (ψ j) y - fderiv ℝ (ψ j) x) from (smul_sub _ _ _).symm]
    refine (norm_add_le _ _).trans ?_
    have h5 := (norm_sub_le (fderiv ℝ (E j s) y) (fderiv ℝ (E j s) x)).trans
      (add_le_add (he j s y (hx hy)).2 (he j s x hxK).2)
    have h6 : ‖σ s • (fderiv ℝ (ψ j) y - fderiv ℝ (ψ j) x)‖ ≤ c * w j := by
      rw [norm_smul, hσc]
      exact mul_le_mul_of_nonneg_left (hw j y (hx hy) hy) hc
    linarith
  have hS : ∑ j, r * (e j + 2 * c * p j) = r * z := by rw [← Finset.mul_sum]
  have hexp := sbexp_delta_comp (E := Vec d)
    (Φ := fun s₀ s₁ j ↦ F j (sg j s₀ s₁)) (X := fun s₀ s₁ j y ↦ F j (sg j s₀ s₁) y - y)
    (j₀ := j₀) (j₁ := j₁) (x := x) (η := δ) (M := fun j ↦ r * (e j + 2 * c * p j))
    (A := fun j ↦ r * (e j + 2 * c * p j)) (ε := fun j ↦ r * (c * w j + 2 * e j)) hj
    (fun j hj0 s₀ s₀' s₁ ↦ by simp [hsg, hj0])
    (fun j hj1 s₀ s₁ s₁' ↦ by simp [hsg, hj1])
    (fun _ _ _ _ ↦ (add_sub_cancel _ _).symm) hδ.le
    (fun _ _ j y hy ↦ (hdX j _ y (hx hy)).differentiableAt) (fun _ _ j y hy ↦ hX j _ y (hx hy))
    (fun _ _ j y hy ↦ hDX j _ y (hx hy)) (hS ▸ hgood)
    (fun _ _ j y hy ↦ hosc j _ y (closedBall_subset_closedBall (hS ▸ hgood) hy))
  rw [hS, ← Finset.mul_sum] at hexp
  set U := sbexpDelta (fun s₀ s₁ ↦
    (List.ofFn fun j ↦ F j (sg j s₀ s₁)).foldl (fun G g ↦ g ∘ G) id x)
  set P := sbexpDelta (fun s₀ s₁ ↦ if j₁ < j₀
    then fderiv ℝ (fun y ↦ F j₀ (sg j₀ s₀ s₁) y - y) x (F j₁ (sg j₁ s₀ s₁) x - x)
    else fderiv ℝ (fun y ↦ F j₁ (sg j₁ s₀ s₁) y - y) x (F j₀ (sg j₀ s₀ s₁) x - x))
  have hrem : ‖γ⁻¹ • (U - P)‖ ≤ (∑ j, (c * w j + 2 * e j)) * z + r * z ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
    refine (mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hγ.le)).trans_eq ?_
    rw [hrγ]; field_simp
  -- `δ` of the marked pair term factors into the half-differences of the two marked maps
  have hfac : P = ((1 / 2 : ℝ) • (fderiv ℝ (fun y ↦ F a true y - y) x -
        fderiv ℝ (fun y ↦ F a false y - y) x))
      ((1 / 2 : ℝ) • ((F b true x - x) - (F b false x - x))) := by
    have : P = sbexpDelta (fun s₀ s₁ ↦
        fderiv ℝ (fun y ↦ F a (sg a s₀ s₁) y - y) x (F b (sg b s₀ s₁) x - x)) := by
      refine congrArg sbexpDelta ?_
      funext s₀ s₁
      split_ifs at hab ⊢ <;> rw [hab.1, hab.2]
    rw [this]
    split_ifs at hab <;> obtain ⟨rfl, rfl⟩ := hab <;>
    · simp only [sbexpDelta, hsg, hj.symm, ↓reduceIte, smul_apply, sub_apply, map_smul, map_sub]
      module
  set A := (1 / 2 : ℝ) • (fderiv ℝ (E a true) x - fderiv ℝ (E a false) x) with hA
  set β := (1 / 2 : ℝ) • (E b true x - E b false x) with hβ
  have hAe : ‖A‖ ≤ e a := by
    rw [hA, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [(norm_sub_le (fderiv ℝ (E a true) x) (fderiv ℝ (E a false) x)).trans
      (add_le_add (he a true x hxK).2 (he a false x hxK).2)]
  have hβe : ‖β‖ ≤ e b := by
    rw [hβ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [(norm_sub_le (E b true x) (E b false x)).trans
      (add_le_add (he b true x hxK).1 (he b false x hxK).1)]
  have hpair : ‖γ⁻¹ • P - c ^ 2 • fderiv ℝ (ψ a) x (ψ b x)‖ ≤
      c * p a * e b + c * e a * p b + e a * e b := by
    have hDa : (1 / 2 : ℝ) • (fderiv ℝ (fun y ↦ F a true y - y) x -
        fderiv ℝ (fun y ↦ F a false y - y) x) = r • (A + c • fderiv ℝ (ψ a) x) := by
      rw [(hdX a true x hxK).fderiv, (hdX a false x hxK).fderiv, hA]
      simp only [hσ, Bool.false_eq_true, ↓reduceIte]
      module
    have hXb : (1 / 2 : ℝ) • ((F b true x - x) - (F b false x - x)) = r • (β + c • ψ b x) := by
      rw [hXE b true x, hXE b false x, hβ]
      simp only [hσ, Bool.false_eq_true, ↓reduceIte]
      module
    have hid : γ⁻¹ • P - c ^ 2 • fderiv ℝ (ψ a) x (ψ b x) =
        A β + c • A (ψ b x) + c • fderiv ℝ (ψ a) x β := by
      have hγr : γ⁻¹ * r * r = 1 := by rw [hrγ]; field_simp
      rw [hfac, hDa, hXb, map_smul, smul_apply, smul_smul, smul_smul, hγr, one_smul]
      simp only [add_apply, smul_apply, map_add, map_smul]
      module
    rw [hid]
    refine norm_add₃_le.trans ?_
    have t1 : ‖A β‖ ≤ e a * e b :=
      (A.le_opNorm _).trans (mul_le_mul hAe hβe (norm_nonneg _) (he0 a))
    have t2 : ‖c • A (ψ b x)‖ ≤ c * (e a * p b) := by
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
        (mul_le_mul hAe (hp b x hxK).1 (norm_nonneg _) (he0 a))) hc
    have t3 : ‖c • fderiv ℝ (ψ a) x β‖ ≤ c * (p a * e b) := by
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ (ψ a) x).le_opNorm _).trans
        (mul_le_mul (hp a x hxK).2 hβe (norm_nonneg _) (hp0 a))) hc
    linarith
  have hfinal : ‖γ⁻¹ • U - c ^ 2 • fderiv ℝ (ψ a) x (ψ b x)‖ ≤
      (c * p a * e b + c * e a * p b + e a * e b) +
        ((∑ j, (c * w j + 2 * e j)) * z + r * z ^ 3) := by
    have : γ⁻¹ • U - c ^ 2 • fderiv ℝ (ψ a) x (ψ b x) =
        (γ⁻¹ • P - c ^ 2 • fderiv ℝ (ψ a) x (ψ b x)) + γ⁻¹ • (U - P) := by
      rw [smul_sub]; abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add hpair hrem)
  change ‖γ⁻¹ • U - c ^ 2 • fderiv ℝ (ψ a) x (ψ b x)‖ ≤ _
  linarith

end IntermittentField
