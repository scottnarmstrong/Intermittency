module

public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Propagation.Semigroup.Regularity
import IntermittentField.Propagation.Semigroup.SmallTime
import Mathlib.Analysis.Calculus.MeanValue

/-!
# First-order Taylor expansion of the generator

`sections/04-propagation.tex`, proof of Lemma 7.5 (`l.prop.semigroup`). For `f ∈ C⁴` with
`‖f‖_* < ∞` the function `𝓛f` is only of class `C²`; along right multiplications it satisfies
`|𝓛f(V + VA) - 𝓛f(V) - Λ(VA)| ≤ C ‖f‖_* K²` for a linear function `Λ = Λ_V` and `|A_i| ≤ K`
(`generator_taylor`). This replaces the bound of `𝓛²f` in the source.
-/

public section

open MeasureTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField.Statements

variable {d N r : ℕ}

/-- The derivative of `s ↦ D^n f(V + sH)[m]` for fixed directions `m`. -/
private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 4 f) {n : ℕ} (hn : n + 1 ≤ 4) (V H : E) (m : Fin n → E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ n f (V + s • H) m)
      (iteratedFDeriv ℝ (n + 1) f (V + s • H) (Fin.cons H m)) s := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) (V + s • H) :=
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast hn)) _
  have h2 : HasDerivAt (fun s : ℝ ↦ V + s • H) H s := by
    simpa using ((hasDerivAt_id s).smul_const H).const_add V
  have h3 := h1.hasFDerivAt.comp_hasDerivAt s h2
  have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℝ m).hasFDerivAt.comp_hasDerivAt s h3
  rw [iteratedFDeriv_succ_apply_left]
  exact h4

/-- Mean value inequality on `[0, 1]`. -/
private theorem sub_le_of_deriv {φ φ' : ℝ → ℝ} {B : ℝ} (h : ∀ s, HasDerivAt φ (φ' s) s)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ' s| ≤ B) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |φ s - φ 0| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s hs)
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (h x).hasDerivWithinAt) hB ⟨le_rfl, zero_le_one⟩ hs
  rw [sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hs.1] at h1
  exact h1.trans (mul_le_of_le_one_right hB0 hs.2)

/-- First-order Taylor bound on `[0, 1]` for a function with two derivatives. -/
private theorem taylor_one {φ φ' φ'' : ℝ → ℝ} {B : ℝ} (h : ∀ s, HasDerivAt φ (φ' s) s)
    (h' : ∀ s, HasDerivAt φ' (φ'' s) s) (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ'' s| ≤ B) :
    |φ 1 - φ 0 - φ' 0| ≤ B := by
  have h1 (s : ℝ) : HasDerivAt (fun s ↦ φ s - s * φ' 0) (φ' s - φ' 0) s := by
    have h2 := (h s).sub ((hasDerivAt_id s).mul_const (φ' 0))
    rw [one_mul] at h2
    exact h2
  have h2 := sub_le_of_deriv h1 (fun s hs ↦ sub_le_of_deriv h' hB hs) (s := 1) ⟨zero_le_one, le_rfl⟩
  have e : φ 1 - φ 0 - φ' 0 = φ 1 - 1 * φ' 0 - (φ 0 - 0 * φ' 0) := by ring
  rwa [e]

/-- Right multiplication of the `i`-th copy by a coordinate matrix, as a linear map. -/
private noncomputable def coord (i : Fin N) (p : Fin d × Fin d) :
    (Fin N → Fin r → Mat d) →ₗ[ℝ] (Fin N → Fin r → Mat d) where
  toFun X := fun k j ↦ if k = i then X k j * Matrix.single p.1 p.2 1 else 0
  map_add' X Y := by
    funext k j
    change (if k = i then (X k j + Y k j) * _ else 0) = _
    by_cases h : k = i
    · simp only [h, ite_true, Pi.add_apply, add_mul]
    · simp only [h, ite_false, Pi.add_apply, add_zero]
  map_smul' c X := by
    funext k j
    change (if k = i then (c • X k j) * _ else 0) = _
    by_cases h : k = i
    · simp only [h, ite_true, Pi.smul_apply, RingHom.id_apply, smul_mul_assoc]
    · simp only [h, ite_false, Pi.smul_apply, RingHom.id_apply, smul_zero]

private theorem coord_le (i : Fin N) (p : Fin d × Fin d) (X : Fin N → Fin r → Mat d) :
    pgsemiFrob (coord i p X) ≤ pgsemiFrob X :=
  pgsemi_frob_mul_single_le X i p.1 p.2

/-- The Taylor bound for one coefficient `D²f(V)[V E_p, V E_q]` of the generator. -/
private theorem coord_taylor {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hn : pgsemiNorm f ≠ ∞) (V : Fin N → Fin r → Mat d) (i : Fin N) (p q : Fin d × Fin d) :
    ∃ Λ : (Fin N → Fin r → Mat d) →L[ℝ] ℝ, ∀ (A : Fin N → Mat d) (K : ℝ), 0 ≤ K →
      (∀ i, MatrixChaos.frobNorm (A i) ≤ K) →
      |iteratedFDeriv ℝ 2 f (V + fun i j ↦ V i j * A i)
          ![coord i p (V + fun i j ↦ V i j * A i), coord i q (V + fun i j ↦ V i j * A i)] -
        iteratedFDeriv ℝ 2 f V ![coord i p V, coord i q V] - Λ (fun i j ↦ V i j * A i)| ≤
        36 * (pgsemiNorm f).toReal * K ^ 2 := by
  let S := (coord (d := d) (r := r) i p).toContinuousLinearMap
  let T := (coord (d := d) (r := r) i q).toContinuousLinearMap
  let D2 := fderiv ℝ (fderiv ℝ f) V
  let Λ : (Fin N → Fin r → Mat d) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Fin N → Fin r → Mat d) ℝ ![S V, T V]).comp
        (fderiv ℝ (iteratedFDeriv ℝ 2 f) V) +
      (D2.flip (T V)).comp S + (D2 (S V)).comp T
  refine ⟨Λ, fun A K hK hA ↦ ?_⟩
  set H : Fin N → Fin r → Mat d := fun i j ↦ V i j * A i with hH
  set b := (pgsemiNorm f).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hHK : pgsemiFrob H ≤ pgsemiFrob V * K := pgsemi_frob_mul_right_le V A hK hA
  have hV0 := pgsemi_frob_nonneg V
  have hΛ : Λ H = iteratedFDeriv ℝ 3 f V ![H, S V, T V] +
      iteratedFDeriv ℝ 2 f V ![S H, T V] + iteratedFDeriv ℝ 2 f V ![S V, T H] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_succ_apply_left]
    rfl
  -- the bilinear expansion at an endpoint
  have hexp (W : Fin N → Fin r → Mat d) :
      iteratedFDeriv ℝ 2 f W ![S (V + H), T (V + H)] =
        iteratedFDeriv ℝ 2 f W ![S V, T V] + iteratedFDeriv ℝ 2 f W ![S H, T V] +
          iteratedFDeriv ℝ 2 f W ![S V, T H] + iteratedFDeriv ℝ 2 f W ![S H, T H] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, add_apply]
    ring
  change |iteratedFDeriv ℝ 2 f (V + H) ![S (V + H), T (V + H)] -
    iteratedFDeriv ℝ 2 f V ![S V, T V] - Λ H| ≤ _
  by_cases hk : K ≤ 1 / 2
  · -- all directions are small relative to the points of the segment
    have hW (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : pgsemiFrob V / 2 ≤ pgsemiFrob (V + s • H) :=
      pgsemi_line_frob_le V A hA hk hs
    have bV (X : (Fin N → Fin r → Mat d)) (hX : pgsemiFrob X ≤ pgsemiFrob V) (s : ℝ)
        (hs : s ∈ Set.Icc (0 : ℝ) 1) : pgsemiFrob X ≤ (1 + pgsemiFrob (V + s • H)) * 2 := by
      linarith [hW s hs]
    have bH (X : (Fin N → Fin r → Mat d)) (hX : pgsemiFrob X ≤ pgsemiFrob H) (s : ℝ)
        (hs : s ∈ Set.Icc (0 : ℝ) 1) : pgsemiFrob X ≤ (1 + pgsemiFrob (V + s • H)) * (2 * K) := by
      refine (hX.trans hHK).trans ?_
      nlinarith [hW s hs]
    have d2 (a c : Fin N → Fin r → Mat d) (s : ℝ) :=
      hasDerivAt_line hf (n := 2) (by norm_num) V H ![a, c] s
    have d3 (a c : Fin N → Fin r → Mat d) (s : ℝ) :=
      hasDerivAt_line hf (n := 3) (by norm_num) V H (Fin.cons H ![a, c]) s
    have h1 := taylor_one (d2 (S V) (T V)) (d3 (S V) (T V)) (B := b * (16 * K ^ 2)) fun s hs ↦ by
      refine (pgsemi_eval_relative hn (l := 4) le_rfl (V + s • H) _ ![2 * K, 2 * K, 2, 2]
        fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bH H le_rfl s hs
        · exact bH H le_rfl s hs
        · exact bV _ (coord_le i p V) s hs
        · exact bV _ (coord_le i q V) s hs
      · simp [Fin.prod_univ_succ]; ring
    have h2 := sub_le_of_deriv (d2 (S H) (T V)) (B := b * (8 * K ^ 2)) (s := 1) (fun s hs ↦ by
      refine (pgsemi_eval_relative hn (l := 3) (by norm_num) (V + s • H) _ ![2 * K, 2 * K, 2]
        fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bH H le_rfl s hs
        · exact bH _ (coord_le i p H) s hs
        · exact bV _ (coord_le i q V) s hs
      · simp [Fin.prod_univ_succ]; ring) ⟨zero_le_one, le_rfl⟩
    have h3 := sub_le_of_deriv (d2 (S V) (T H)) (B := b * (8 * K ^ 2)) (s := 1) (fun s hs ↦ by
      refine (pgsemi_eval_relative hn (l := 3) (by norm_num) (V + s • H) _ ![2 * K, 2, 2 * K]
        fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bH H le_rfl s hs
        · exact bV _ (coord_le i p V) s hs
        · exact bH _ (coord_le i q H) s hs
      · simp [Fin.prod_univ_succ]; ring) ⟨zero_le_one, le_rfl⟩
    have h4 : |iteratedFDeriv ℝ 2 f (V + (1 : ℝ) • H) ![S H, T H]| ≤ b * (4 * K ^ 2) := by
      refine (pgsemi_eval_relative hn (l := 2) (by norm_num) (V + (1 : ℝ) • H) _ ![2 * K, 2 * K]
        fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bH _ (coord_le i p H) 1 ⟨zero_le_one, le_rfl⟩
        · exact bH _ (coord_le i q H) 1 ⟨zero_le_one, le_rfl⟩
      · simp [Fin.prod_univ_succ]; ring
    simp only [one_smul, zero_smul, add_zero] at h1 h2 h3 h4
    have e3 : iteratedFDeriv ℝ 3 f V (Fin.cons H ![S V, T V]) =
        iteratedFDeriv ℝ 3 f V ![H, S V, T V] := rfl
    rw [e3] at h1
    rw [hΛ, hexp]
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · have hKs : 1 ≤ 4 * K ^ 2 := by nlinarith
    have hK2 : K ≤ 2 * K ^ 2 := by nlinarith
    have bV (X W : Fin N → Fin r → Mat d) (hX : pgsemiFrob X ≤ pgsemiFrob W) :
        pgsemiFrob X ≤ (1 + pgsemiFrob W) * 1 := by linarith
    have bH (X : Fin N → Fin r → Mat d) (hX : pgsemiFrob X ≤ pgsemiFrob H) :
        pgsemiFrob X ≤ (1 + pgsemiFrob V) * K := by
      refine (hX.trans hHK).trans ?_
      nlinarith
    have hv (W : Fin N → Fin r → Mat d) : |iteratedFDeriv ℝ 2 f W ![S W, T W]| ≤ b := by
      refine (pgsemi_eval_relative hn (l := 2) (by norm_num) W _ ![1, 1] fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bV _ _ (coord_le i p W)
        · exact bV _ _ (coord_le i q W)
      · simp [Fin.prod_univ_succ, hb]
    have h1 : |iteratedFDeriv ℝ 3 f V ![H, S V, T V]| ≤ b * K := by
      refine (pgsemi_eval_relative hn (l := 3) (by norm_num) V _ ![K, 1, 1] fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bH _ le_rfl
        · exact bV _ _ (coord_le i p V)
        · exact bV _ _ (coord_le i q V)
      · simp [Fin.prod_univ_succ, hb]
    have h2 : |iteratedFDeriv ℝ 2 f V ![S H, T V]| ≤ b * K := by
      refine (pgsemi_eval_relative hn (l := 2) (by norm_num) V _ ![K, 1] fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bH _ (coord_le i p H)
        · exact bV _ _ (coord_le i q V)
      · simp [Fin.prod_univ_succ, hb]
    have h3 : |iteratedFDeriv ℝ 2 f V ![S V, T H]| ≤ b * K := by
      refine (pgsemi_eval_relative hn (l := 2) (by norm_num) V _ ![1, K] fun k ↦ ?_).trans_eq ?_
      · fin_cases k
        · exact bV _ _ (coord_le i p V)
        · exact bH _ (coord_le i q H)
      · simp [Fin.prod_univ_succ, hb]
    have h4 := hv (V + H)
    have h5 := hv V
    have h6 := mul_le_mul_of_nonneg_left hKs hb0
    have h7 := mul_le_mul_of_nonneg_left hK2 hb0
    have h8 : 0 ≤ b * K ^ 2 := by positivity
    rw [hΛ]
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- The generator in terms of `coord`. -/
private theorem pgsemiL_eq (f : (Fin N → Fin r → Mat d) → ℝ) (V : Fin N → Fin r → Mat d) :
    pgsemiL f V = ∑ i : Fin N, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      1 / 2 * MatrixChaos.chat d p.1 p.2 q.1 q.2 *
        iteratedFDeriv ℝ 2 f V ![coord i p V, coord i q V] := by
  simp only [pgsemiL, iteratedFDeriv_two_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rfl

/-- **First-order expansion of `𝓛f` along right multiplications**, with a constant depending only on
`d`. -/
theorem generator_taylor (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N r : ℕ}, N ≤ 2 →
    ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ →
    ∀ V : Fin N → Fin r → Mat d, ∃ Λ : (Fin N → Fin r → Mat d) →L[ℝ] ℝ,
      ∀ (A : Fin N → Mat d) (K : ℝ), 0 ≤ K → (∀ i, MatrixChaos.frobNorm (A i) ≤ K) →
        |pgsemiL f (V + fun i j ↦ V i j * A i) - pgsemiL f V - Λ (fun i j ↦ V i j * A i)| ≤
          C * (pgsemiNorm f).toReal * K ^ 2 := by
  let S : ℝ := ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
    |1 / 2 * MatrixChaos.chat d p.1 p.2 q.1 q.2|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨2 * (S * 36), by positivity, fun {N r} hN {f} hf hn V ↦ ?_⟩
  choose Λ hΛ using fun (i : Fin N) (p q : Fin d × Fin d) ↦ coord_taylor hf hn V i p q
  refine ⟨∑ i, ∑ p, ∑ q, (1 / 2 * MatrixChaos.chat d p.1 p.2 q.1 q.2) • Λ i p q,
    fun A K hK hA ↦ ?_⟩
  set b := (pgsemiNorm f).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  simp only [pgsemiL_eq, sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  calc _ ≤ ∑ _i : Fin N, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        |1 / 2 * MatrixChaos.chat d p.1 p.2 q.1 q.2| * (36 * b * K ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hΛ i p q A K hK hA) (abs_nonneg _)
    _ = N * (S * (36 * b * K ^ 2)) := by
        simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, S, mul_assoc]
    _ ≤ 2 * (S * (36 * b * K ^ 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    _ = _ := by ring

end IntermittentField.Statements
