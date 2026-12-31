module

public import IntermittentField.Propagation.Semigroup.Norm
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import IntermittentField.Propagation.Semigroup.Regularity
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # (e.prop.taylor): Taylor's formula for the multiplicative increment `V ↦ V·(Id + E)`

`04:105`–`04:115`: for `g` of class `C^q` with `|V|^l |D^l g(V)| ≤ B` (`l ≤ q`),
`|g(V·(Id+E)) − ∑_{l<q} (l!)⁻¹ D^l g(V)[V·E]^l| ≤ C_q B |E|^q`.

**Taylor's formula along a segment.** Lagrange's form of Taylor's formula for a real function of class `C^q` on a normed space, in the
form `g (v + H) = ∑_{l<q} (l!)⁻¹ D^l g(v)[H]^l + (q!)⁻¹ D^q g(v + θH)[H]^q`.

**Directional derivatives of a test function.** For `f ∈ C⁴` with `‖f‖* < ∞` and a fixed direction `H₀`, the function `V ↦ Df(V)[H₀]` satisfies the
weighted bounds of (e.prop.taylor) with the constant `‖f‖* |H₀|` (`04:114`: `[∇f]_2 ≤ ‖f‖*`).
-/

public section

open Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

instance pgstepSecondCountableMat (d : ℕ) : SecondCountableTopology (Mat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

instance pgstepBorelMat (d : ℕ) : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))

instance pgstepMeasurableSub₂Mat (d : ℕ) : MeasurableSub₂ (Mat d) :=
  inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))

section
open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `k`th derivative of `t ↦ g (v + t H)` is `D^k g (v + t H)[H]^k`. -/
private theorem pgstep_iteratedDeriv_line {g : V → ℝ} {q : ℕ} (hg : ContDiff ℝ q g) (v H : V)
    {k : ℕ} (hk : k ≤ q) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ g (v + s • H)) t =
      iteratedFDeriv ℝ k g (v + t • H) (fun _ ↦ H) := by
  let c : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) H
  have hg' : ContDiff ℝ q (fun x ↦ g (v + x)) := hg.comp (contDiff_const.add contDiff_id)
  have h1 : iteratedFDeriv ℝ k (fun x ↦ g (v + x)) (t • H) = iteratedFDeriv ℝ k g (v + t • H) := by
    simpa [Function.comp_def] using iteratedFDeriv_comp_add_left (f := g) (n := k) v (t • H)
  have h2 := c.iteratedFDeriv_comp_right (hg' ) (x := t) (i := k) (by exact_mod_cast hk)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have e : (fun s : ℝ ↦ g (v + s • H)) = (fun x ↦ g (v + x)) ∘ c := by
    funext s; simp [c]
  rw [e, h2]
  have hct : c t = t • H := by simp [c]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hct, h1]
  congr 1
  funext i
  simp [c]

/-- Lagrange's form of Taylor's formula along the segment from `v` to `v + H`. -/
theorem pgstep_taylor_line {g : V → ℝ} {q : ℕ} (hq : 1 ≤ q) (hg : ContDiff ℝ q g) (v H : V) :
    ∃ θ ∈ Icc (0 : ℝ) 1, g (v + H) - ∑ l ∈ Finset.range q,
        ((l.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ l g v (fun _ ↦ H)) =
      (q.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ q g (v + θ • H) (fun _ ↦ H) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  let φ : ℝ → ℝ := fun s ↦ g (v + s • H)
  have hφ : ContDiff ℝ (n + 1) φ := hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hU : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact uniqueDiffOn_Icc zero_lt_one
  have hw (k : ℕ) (hk : k ≤ n + 1) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      iteratedDerivWithin k φ (uIcc 0 1) t = iteratedFDeriv ℝ k g (v + t • H) (fun _ ↦ H) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU
      ((hφ.of_le (by exact_mod_cast hk)).contDiffAt) ht]
    exact pgstep_iteratedDeriv_line hg v H hk t
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin n φ (uIcc 0 1)) (uIoo 0 1) := by
    have := (hφ.contDiffOn (s := uIcc (0 : ℝ) 1)).differentiableOn_iteratedDerivWithin
      (m := n) (by exact_mod_cast Nat.lt_succ_self n) hU
    exact this.mono (by rw [uIoo_of_le zero_le_one, uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self)
  obtain ⟨θ, hθ, h⟩ := taylor_mean_remainder_lagrange (f := φ) (x₀ := 0) (x := 1) (n := n)
    zero_ne_one (hφ.contDiffOn.of_le (by exact_mod_cast Nat.le_succ n)) hdiff
  have hθ' : θ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIoo_of_le zero_le_one] at hθ; rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hθ
  refine ⟨θ, by simpa [uIcc_of_le zero_le_one] using hθ', ?_⟩
  rw [taylor_within_apply] at h
  rw [hw (n + 1) le_rfl θ hθ'] at h
  have hsum : ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (1 - 0) ^ k) •
      iteratedDerivWithin k φ (uIcc 0 1) 0 =
      ∑ l ∈ Finset.range (n + 1), ((l.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ l g v (fun _ ↦ H)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hw k (by simp at hk; omega) 0 (by simp)]
    simp
  rw [hsum] at h
  have e1 : φ 1 = g (v + H) := by simp [φ]
  rw [e1] at h
  rw [h]
  simp [div_eq_mul_inv, mul_comm]

end

variable {d N r : ℕ}

/-- Minkowski's inequality for the Euclidean length of a finite family. -/
private theorem pgstep_sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ k, (a k + b k) ^ 2) ≤ Real.sqrt (∑ k, a k ^ 2) + Real.sqrt (∑ k, b k ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℝ ι) (WithLp.toLp 2 b)
  simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using h

/-- The triangle inequality for the Frobenius length of a tuple of matrix tuples. -/
theorem pgstep_frob_add_le (V W : Fin N → Fin r → Mat d) :
    pgsemiFrob (V + W) ≤ pgsemiFrob V + pgsemiFrob W := by
  unfold pgsemiFrob
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ MatrixChaos.frobNorm ((V + W) i j) ^ 2),
    ← Fintype.sum_prod_type' (f := fun i j ↦ MatrixChaos.frobNorm (V i j) ^ 2),
    ← Fintype.sum_prod_type' (f := fun i j ↦ MatrixChaos.frobNorm (W i j) ^ 2)]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_))
    (pgstep_sqrt_sum_sq_add_le (fun k : Fin N × Fin r ↦ MatrixChaos.frobNorm (V k.1 k.2))
      (fun k ↦ MatrixChaos.frobNorm (W k.1 k.2)))
  exact pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _) (MatrixChaos.frobNorm_add_le _ _) 2

/-- The reverse triangle inequality. -/
theorem pgstep_frob_sub_le (V H : Fin N → Fin r → Mat d) :
    pgsemiFrob V - pgsemiFrob H ≤ pgsemiFrob (V + H) := by
  have h := pgstep_frob_add_le (V + H) (-H)
  have e : pgsemiFrob (-H) = pgsemiFrob H := by
    have := pgsemi_frob_sq (-H)
    refine (sq_eq_sq₀ (pgsemi_frob_nonneg _) (pgsemi_frob_nonneg _)).1 ?_
    rw [this, pgsemi_frob_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have := MatrixChaos.frobNorm_smul_eq (-1 : ℝ) (H i j)
    simp only [neg_smul, one_smul, abs_neg, abs_one, one_mul] at this
    simp [this]
  rw [add_neg_cancel_right, e] at h
  linarith

/-- (e.prop.taylor): Taylor's formula for `V ↦ V·(Id + E)` with the weights `|V|_F^l`. -/
theorem pgstep_taylor {q : ℕ} (hq : 1 ≤ q) {g : (Fin N → Fin r → Mat d) → ℝ}
    (hg : ContDiff ℝ q g) {B : ℝ}
    (hB : ∀ l ≤ q, ∀ (V : Fin N → Fin r → Mat d) (H : Fin l → Fin N → Fin r → Mat d),
      pgsemiFrob V ^ l * |iteratedFDeriv ℝ l g V H| ≤ B * ∏ i, pgsemiFrob (H i))
    (V : Fin N → Fin r → Mat d) (E : Fin N → Mat d) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ i, MatrixChaos.frobNorm (E i) ≤ ε) :
    |g (fun i j ↦ V i j * (1 + E i)) - ∑ l ∈ Finset.range q,
        ((l.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ l g V (fun _ ↦ fun i j ↦ V i j * E i))| ≤
      (q + 1) * 2 ^ q * B * ε ^ q := by
  set H : Fin N → Fin r → Mat d := fun i j ↦ V i j * E i with hH
  have hVH : (fun i j ↦ V i j * (1 + E i)) = V + H := by
    funext i j; simp [hH, mul_add]
  have hHn : pgsemiFrob H ≤ pgsemiFrob V * ε := pgsemi_frob_mul_right_le V E hε hE
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _) 0 (fun i ↦ Fin.elim0 i)
    simp only [pow_zero, one_mul, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty,
      mul_one] at this
    exact (abs_nonneg _).trans this
  have hV0 := pgsemi_frob_nonneg V
  have hH0 (h0 : pgsemiFrob V = 0) : H = 0 := by
    funext i j
    simp [hH, pgsemi_frob_eq_zero h0]
  have hterm (l : ℕ) (hl : l ≤ q) : |iteratedFDeriv ℝ l g V (fun _ ↦ H)| ≤ B * ε ^ l := by
    rcases hV0.eq_or_lt with h0 | hpos
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · have := hB 0 (Nat.zero_le _) V (fun i ↦ Fin.elim0 i)
        simpa using this
      · have hz : (fun _ : Fin l ↦ H) = fun _ ↦ 0 := by rw [hH0 h0.symm]
        have e : iteratedFDeriv ℝ l g V (fun _ ↦ H) = 0 := by
          rw [hz]
          exact (iteratedFDeriv ℝ l g V).map_coord_zero ⟨0, hl0⟩ rfl
        rw [e, abs_zero]
        positivity
    · have := hB l hl V (fun _ ↦ H)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      have h2 : pgsemiFrob H ^ l ≤ (pgsemiFrob V * ε) ^ l :=
        pow_le_pow_left₀ (pgsemi_frob_nonneg _) hHn l
      calc |iteratedFDeriv ℝ l g V (fun _ ↦ H)|
          = (pgsemiFrob V ^ l)⁻¹ * (pgsemiFrob V ^ l * |iteratedFDeriv ℝ l g V (fun _ ↦ H)|) := by
            field_simp
        _ ≤ (pgsemiFrob V ^ l)⁻¹ * (B * (pgsemiFrob V * ε) ^ l) :=
            mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left h2 hB0))
              (inv_nonneg.2 (pow_nonneg hV0 _))
        _ = B * ε ^ l := by rw [mul_pow]; field_simp
  rw [hVH]
  by_cases hε2 : ε ≤ 1 / 2
  · obtain ⟨θ, hθ, h⟩ := pgstep_taylor_line hq hg V H
    rw [h]
    have hrem : |iteratedFDeriv ℝ q g (V + θ • H) (fun _ ↦ H)| ≤ B * (2 * ε) ^ q := by
      rcases hV0.eq_or_lt with h0 | hpos
      · have hz : (fun _ : Fin q ↦ H) = fun _ ↦ 0 := by rw [hH0 h0.symm]
        have e : iteratedFDeriv ℝ q g (V + θ • H) (fun _ ↦ H) = 0 := by
          rw [hz]
          exact (iteratedFDeriv ℝ q g _).map_coord_zero ⟨0, hq⟩ rfl
        rw [e, abs_zero]
        positivity
      · have hsm : pgsemiFrob V / 2 ≤ pgsemiFrob (V + θ • H) := by
          have h1 := pgstep_frob_sub_le V (θ • H)
          have h2 : pgsemiFrob (θ • H) ≤ pgsemiFrob V / 2 := by
            have h3 : pgsemiFrob (θ • H) ≤ pgsemiFrob H := by
              unfold pgsemiFrob
              refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
              rw [Pi.smul_apply, Pi.smul_apply, MatrixChaos.frobNorm_smul_eq, mul_pow, sq_abs]
              have : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
              nlinarith [sq_nonneg (MatrixChaos.frobNorm (H i j))]
            nlinarith [hHn, hV0]
          linarith
        have hpos' : 0 < pgsemiFrob (V + θ • H) := lt_of_lt_of_le (half_pos hpos) hsm
        have := hB q le_rfl (V + θ • H) (fun _ ↦ H)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
        have h2 : pgsemiFrob H ^ q ≤ (pgsemiFrob V * ε) ^ q :=
          pow_le_pow_left₀ (pgsemi_frob_nonneg _) hHn q
        have h3 : (pgsemiFrob V / 2) ^ q ≤ pgsemiFrob (V + θ • H) ^ q :=
          pow_le_pow_left₀ (by positivity) hsm q
        have h4 : (pgsemiFrob V / 2) ^ q * |iteratedFDeriv ℝ q g (V + θ • H) (fun _ ↦ H)| ≤
            B * (pgsemiFrob V * ε) ^ q :=
          (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans
            (this.trans (mul_le_mul_of_nonneg_left h2 hB0))
        have h5 : 0 < (pgsemiFrob V / 2) ^ q := by positivity
        rw [← mul_le_mul_iff_of_pos_left h5]
        calc (pgsemiFrob V / 2) ^ q * |iteratedFDeriv ℝ q g (V + θ • H) (fun _ ↦ H)|
            ≤ B * (pgsemiFrob V * ε) ^ q := h4
          _ = (pgsemiFrob V / 2) ^ q * (B * (2 * ε) ^ q) := by
            rw [div_pow, mul_pow, mul_pow]; field_simp
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q.factorial : ℝ)⁻¹)]
    have hf1 : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_pos q
    calc (q.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ q g (V + θ • H) (fun _ ↦ H)|
        ≤ 1 * (B * (2 * ε) ^ q) := by
          refine mul_le_mul (inv_le_one_of_one_le₀ hf1) hrem (abs_nonneg _) zero_le_one
      _ ≤ (q + 1) * 2 ^ q * B * ε ^ q := by
          rw [mul_pow, one_mul]
          have : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
          have hp : 0 ≤ 2 ^ q * B * ε ^ q := by positivity
          nlinarith [hp]
  · rw [not_le] at hε2
    have h2e : (1 : ℝ) ≤ 2 * ε := by linarith
    have hl (l : ℕ) (hl : l ≤ q) : B * ε ^ l ≤ B * (2 * ε) ^ q := by
      refine mul_le_mul_of_nonneg_left ?_ hB0
      calc ε ^ l ≤ (2 * ε) ^ l := pow_le_pow_left₀ hε (by linarith) l
        _ ≤ (2 * ε) ^ q := pow_le_pow_right₀ h2e hl
    have hg0 : |g (V + H)| ≤ B * (2 * ε) ^ q := by
      have := hB 0 (Nat.zero_le _) (V + H) (fun i ↦ Fin.elim0 i)
      simp only [pow_zero, one_mul, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty,
        mul_one, iteratedFDeriv_zero_apply] at this
      exact this.trans (by simpa using hl 0 (Nat.zero_le _))
    have hsum : |∑ l ∈ Finset.range q, ((l.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ l g V (fun _ ↦ H))| ≤ q * (B * (2 * ε) ^ q) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ Finset.range q, |(l.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ l g V (fun _ ↦ H)|
          ≤ ∑ _l ∈ Finset.range q, B * (2 * ε) ^ q := by
            refine Finset.sum_le_sum fun l hlq ↦ ?_
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l.factorial : ℝ)⁻¹)]
            have hf1 : (1 : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_pos l
            have hlq' : l ≤ q := (Finset.mem_range.1 hlq).le
            calc (l.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ l g V (fun _ ↦ H)|
                ≤ 1 * (B * ε ^ l) :=
                  mul_le_mul (inv_le_one_of_one_le₀ hf1) (hterm l hlq') (abs_nonneg _) zero_le_one
              _ ≤ _ := by rw [one_mul]; exact hl l hlq'
        _ = q * (B * (2 * ε) ^ q) := by simp
    calc _ ≤ |g (V + H)| + |∑ l ∈ Finset.range q, ((l.factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ l g V (fun _ ↦ H))| := abs_sub _ _
      _ ≤ B * (2 * ε) ^ q + q * (B * (2 * ε) ^ q) := add_le_add hg0 hsum
      _ = (q + 1) * 2 ^ q * B * ε ^ q := by rw [mul_pow]; ring

/-- The weighted norm gives the hypothesis of `pgstep_taylor` with `B = ‖f‖*`. -/
theorem pgstep_weighted_le {f : (Fin N → Fin r → Mat d) → ℝ} (hf : pgsemiNorm f ≠ ⊤) :
    ∀ l ≤ 4, ∀ (V : Fin N → Fin r → Mat d) (H : Fin l → Fin N → Fin r → Mat d),
      pgsemiFrob V ^ l * |iteratedFDeriv ℝ l f V H| ≤ (pgsemiNorm f).toReal * ∏ i, pgsemiFrob (H i) :=
  fun l hl V H ↦ le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pgsemi_frob_nonneg V)
      (by linarith [pgsemi_frob_nonneg V] : pgsemiFrob V ≤ 1 + pgsemiFrob V) l) (abs_nonneg _))
    (pgsemi_weighted_eval_le hf hl V H)

/-- The `l`th derivative on the direction `V·E` is bounded by `‖f‖* ε^l`. -/
theorem pgstep_deriv_mul_le {f : (Fin N → Fin r → Mat d) → ℝ} (hf : pgsemiNorm f ≠ ⊤)
    {l : ℕ} (hl : l ≤ 4) (V : Fin N → Fin r → Mat d) (E : Fin N → Mat d) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ i, MatrixChaos.frobNorm (E i) ≤ ε) :
    |iteratedFDeriv ℝ l f V (fun _ ↦ fun i j ↦ V i j * E i)| ≤ (pgsemiNorm f).toReal * ε ^ l := by
  have h := pgsemi_weighted_eval_le hf hl V (fun _ ↦ fun i j ↦ V i j * E i)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have h2 : pgsemiFrob (fun i j ↦ V i j * E i) ^ l ≤ ((1 + pgsemiFrob V) * ε) ^ l :=
    pow_le_pow_left₀ (pgsemi_frob_nonneg _)
      ((pgsemi_frob_mul_right_le V E hε hE).trans
        (mul_le_mul_of_nonneg_right (by linarith [pgsemi_frob_nonneg V]) hε)) l
  have hpos : 0 < (1 + pgsemiFrob V) ^ l := pow_pos (by linarith [pgsemi_frob_nonneg V]) l
  have hB0 : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  rw [← mul_le_mul_iff_of_pos_left hpos]
  calc _ ≤ _ := h
    _ ≤ (pgsemiNorm f).toReal * ((1 + pgsemiFrob V) * ε) ^ l := mul_le_mul_of_nonneg_left h2 hB0
    _ = _ := by rw [mul_pow]; ring


/-- `[∇f]_2 ≤ ‖f‖*`: the weighted derivative bounds of `V ↦ Df(V)[H₀]`, `l ≤ 2`. -/
theorem pgstep_dirderiv_le {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) (H₀ : Fin N → Fin r → Mat d) {l : ℕ} (hl : l ≤ 2)
    (V : Fin N → Fin r → Mat d) (H : Fin l → Fin N → Fin r → Mat d) :
    pgsemiFrob V ^ l * |iteratedFDeriv ℝ l (fun V ↦ fderiv ℝ f V H₀) V H| ≤
      (pgsemiNorm f).toReal * pgsemiFrob H₀ * ∏ i, pgsemiFrob (H i) := by
  have hc := hf.fderiv_right (m := 3) (by norm_num)
  have h0 := iteratedFDeriv_clm_apply_const_apply hc (i := l) (x := V) (u := H₀) (m := H)
    (by exact_mod_cast (by omega : l ≤ 3))
  have h1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := V) (n := l) (Fin.snoc H H₀)
  simp only [Fin.init_snoc, Fin.snoc_last] at h1
  have e : iteratedFDeriv ℝ l (fun V ↦ fderiv ℝ f V H₀) V H =
      iteratedFDeriv ℝ (l + 1) f V (Fin.snoc H H₀) := h0.trans h1.symm
  rw [e]
  have h2 := pgsemi_weighted_eval_le hfn (by omega : l + 1 ≤ 4) V (Fin.snoc H H₀)
  rw [Fin.prod_univ_castSucc] at h2
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h2
  have hV := pgsemi_frob_nonneg V
  have hx : 0 ≤ |iteratedFDeriv ℝ (l + 1) f V (Fin.snoc H H₀)| := abs_nonneg _
  have h3 : pgsemiFrob V ^ l ≤ (1 + pgsemiFrob V) ^ (l + 1) :=
    (pow_le_pow_left₀ hV (by linarith) l).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ l))
  calc _ ≤ (1 + pgsemiFrob V) ^ (l + 1) * |iteratedFDeriv ℝ (l + 1) f V (Fin.snoc H H₀)| :=
        mul_le_mul_of_nonneg_right h3 hx
    _ ≤ _ := h2
    _ = _ := by ring


/-- `|Df(V)[H]| ≤ ‖f‖* |H|_F`. -/
theorem pgstep_fderiv_le {f : (Fin N → Fin r → Mat d) → ℝ} (hfn : pgsemiNorm f ≠ ⊤)
    (V H : Fin N → Fin r → Mat d) : |fderiv ℝ f V H| ≤ (pgsemiNorm f).toReal * pgsemiFrob H := by
  have h := pgsemi_weighted_eval_le hfn (by omega : 1 ≤ 4) V (fun _ ↦ H)
  simp only [iteratedFDeriv_one_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    pow_one] at h
  have hV := pgsemi_frob_nonneg V
  refine le_trans ?_ h
  have hx := abs_nonneg (fderiv ℝ f V H)
  calc |fderiv ℝ f V H| = 1 * |fderiv ℝ f V H| := (one_mul _).symm
    _ ≤ (1 + pgsemiFrob V) * |fderiv ℝ f V H| :=
      mul_le_mul_of_nonneg_right (by linarith) hx

end IntermittentField
