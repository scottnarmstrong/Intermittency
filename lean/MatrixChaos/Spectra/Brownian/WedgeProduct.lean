module

public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import MatrixChaos.Frozen.Defs.tensorH
public import MatrixChaos.Frozen.Defs.lambdaS
public import MatrixChaos.Spectra.Defs
import MatrixChaos.Spectra.Brownian.ProductTaylor
import MatrixChaos.Lengths.Gen.Generator
import MatrixChaos.Lengths.Gen.Moments
import MatrixChaos.Lengths.Gen.Taylor
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Tensor.Gaussian.SecondMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small-time expansion of products of powers of the prefix volumes

The product `∏_k |H e_1 ∧ ⋯ ∧ H e_{k+1}|^{p_k}` for the left Brownian Euler limit `H = 𝐇_t`. Its
logarithm is a general linear combination of the prefix log-volumes; the mixed quadratic terms of
the expansion give the covariances of the prefix log-volumes. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

open Lengths

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The coefficients of `z` in the combination `∑_k p_k S_{k+1}(z)` of the prefix sums. -/
def suffixSum (p : Fin d → ℝ) (i : Fin d) : ℝ := ∑ k, if i ≤ k then p k else 0

theorem sum_mul_prefixSum (p z : Fin d → ℝ) :
    ∑ k : Fin d, p k * prefixSum (k + 1) k.isLt z = ∑ i, suffixSum p i * z i := by
  simp only [prefixSum, suffixSum, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Nat.lt_succ_iff, Fin.le_def]
  split_ifs <;> ring

/-- Every linear form is a combination of prefix sums. -/
theorem exists_suffixSum_eq (θ : Fin d → ℝ) : ∃ p, suffixSum p = θ := by
  let u : ℕ → ℝ := fun n => if h : n < d then θ ⟨n, h⟩ else 0
  refine ⟨fun k => u k - u (k + 1), funext fun i => ?_⟩
  have h : ∑ k : Fin d, (if i ≤ k then u k - u (k + 1) else 0) =
      ∑ k ∈ Finset.Ico (i : ℕ) d, (u k - u (k + 1)) := by
    simp only [Fin.le_def]
    rw [Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) ≤ k then u k - u (k + 1) else 0),
      ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  have ht := Finset.sum_range_sub' (fun j => u (i + j)) (d - i)
  simp only [add_zero, Nat.add_sub_cancel' i.isLt.le] at ht
  rw [suffixSum, h, Finset.sum_Ico_eq_sum_range]
  refine ht.trans ?_
  simp [u]

private def stdFrame (k : Fin d) (a : Fin (k + 1)) : Fin d → ℝ :=
  Pi.single (Fin.castLE k.isLt a) 1

private theorem stdFrame_orthonormal (k : Fin d) (a b : Fin (k + 1)) :
    stdFrame k a ⬝ᵥ stdFrame k b = if a = b then 1 else 0 := by
  simp only [stdFrame, single_one_dotProduct, Pi.single_apply, (Fin.castLE_injective k.isLt).eq_iff]

private noncomputable def diagForm (i : Fin d) : Entries d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Fin d → ℝ) i)

private noncomputable def prefixLinear (p : Fin d → ℝ) (k : Fin d) : Entries d →L[ℝ] ℝ :=
  p k • ∑ a : Fin (k + 1), diagForm (Fin.castLE k.isLt a)

private theorem prefixLinear_apply (p : Fin d → ℝ) (k : Fin d) (x : Entries d) :
    prefixLinear p k x = p k * prefixSum (k + 1) k.isLt fun i => x i i := by
  rw [← sum_castLE_eq_prefixSum]
  simp [prefixLinear, diagForm]

/-- The part of the quadratic term that is linear in the exponent. -/
private noncomputable def gramQuad {n : ℕ} (hn : n ≤ d) (x : Entries d) : ℝ :=
  (1 / 2) * (∑ a : Fin n, ∑ i, x i (Fin.castLE hn a) * x i (Fin.castLE hn a)) -
    (1 / 2) * ∑ a : Fin n, ∑ b : Fin n,
      (x (Fin.castLE hn a) (Fin.castLE hn b) * x (Fin.castLE hn a) (Fin.castLE hn b) +
        x (Fin.castLE hn a) (Fin.castLE hn b) * x (Fin.castLE hn b) (Fin.castLE hn a))

private theorem sum_sq_symm {n : ℕ} (m : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, (m a b + m b a) ^ 2 = 2 * ∑ a, ∑ b, (m a b * m a b + m a b * m b a) := by
  have h : ∑ a, ∑ b, m b a * m b a = ∑ a, ∑ b, m a b * m a b := Finset.sum_comm
  have he (a b : Fin n) : (m a b + m b a) ^ 2 =
      m a b * m a b + 2 * (m a b * m b a) + m b a * m b a := by ring
  simp only [he, Finset.sum_add_distrib, h, ← Finset.mul_sum]
  ring

private theorem prodQuadratic_prefix (p : Fin d → ℝ) (x : Entries d) :
    prodQuadratic (prefixLinear p) (fun k => volumeBilinear (stdFrame k) (p k)) x x =
      ∑ k : Fin d, p k * gramQuad (Nat.succ_le_of_lt k.isLt) x +
        (1 / 2) * (∑ i, suffixSum p i * x i i) ^ 2 := by
  have hv (k : Fin d) : volumeBilinear (stdFrame k) (p k) x x =
      p k * gramQuad (Nat.succ_le_of_lt k.isLt) x + (1 / 2) * prefixLinear p k x ^ 2 := by
    rw [volumeBilinear_apply_diag, prefixLinear_apply, ← sum_castLE_eq_prefixSum]
    simp only [stdFrame, mulVec_single_one, single_one_dotProduct, col_apply, of_apply,
      sum_sq_symm fun a b => x (Fin.castLE k.isLt a) (Fin.castLE k.isLt b), gramQuad]
    simp only [dotProduct, col_apply, of_apply]
    ring
  rw [prodQuadratic_apply_diag]
  simp only [hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← sum_mul_prefixSum p fun i => x i i]
  simp only [prefixLinear_apply]
  ring

private theorem integral_gramQuad (hd : 2 ≤ d) {Y : Ω → Matrix (Fin d) (Fin d) ℝ} {s o : ℝ}
    (h : HasCov P Y (isoTensor d s o)) {n : ℕ} (hn : n ≤ d) :
    Integrable (fun ω => gramQuad hn (Matrix.of.symm (Y ω))) P ∧
      ∫ ω, gramQuad hn (Matrix.of.symm (Y ω)) ∂P =
        n * ((d : ℝ) - n) / 2 * lambdaS d s - n * tensorH s o / 2 := by
  have hI := Tensor.integrable_entry_mul_of_hasCov h
  have hE := Tensor.integral_entry_mul_of_hasCov h
  let c := Fin.castLE hn
  have hJ (a b : Fin n) : Integrable (fun ω =>
      Y ω (c a) (c b) * Y ω (c a) (c b) + Y ω (c a) (c b) * Y ω (c b) (c a)) P :=
    (hI _ _ _ _).add (hI _ _ _ _)
  have h₁ : Integrable (fun ω => ∑ a : Fin n, ∑ i, Y ω i (c a) * Y ω i (c a)) P :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hI _ _ _ _
  have h₂ : Integrable (fun ω => ∑ a : Fin n, ∑ b : Fin n,
      (Y ω (c a) (c b) * Y ω (c a) (c b) + Y ω (c a) (c b) * Y ω (c b) (c a))) P :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hJ a b
  refine ⟨(h₁.const_mul _).sub (h₂.const_mul _), ?_⟩
  have e₁ : ∫ ω, ∑ a : Fin n, ∑ i, Y ω i (c a) * Y ω i (c a) ∂P =
      ∑ a : Fin n, ∑ i, isoTensor d s o i (c a) i (c a) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hI _ _ _ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun i _ => hI _ _ _ _]
    exact Finset.sum_congr rfl fun i _ => hE _ _ _ _
  have e₂ : ∫ ω, ∑ a : Fin n, ∑ b : Fin n,
      (Y ω (c a) (c b) * Y ω (c a) (c b) + Y ω (c a) (c b) * Y ω (c b) (c a)) ∂P =
      ∑ a : Fin n, ∑ b : Fin n,
        (isoTensor d s o (c a) (c b) (c a) (c b) + isoTensor d s o (c a) (c b) (c b) (c a)) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hJ a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hJ a b]
    exact Finset.sum_congr rfl fun b _ => by rw [integral_add (hI _ _ _ _) (hI _ _ _ _), hE, hE]
  change ∫ ω, ((1 / 2) * (∑ a : Fin n, ∑ i, Y ω i (c a) * Y ω i (c a)) -
    (1 / 2) * ∑ a : Fin n, ∑ b : Fin n,
      (Y ω (c a) (c b) * Y ω (c a) (c b) + Y ω (c a) (c b) * Y ω (c b) (c a))) ∂P = _
  rw [integral_sub (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul,
    e₁, e₂]
  have hinj (a b : Fin n) : c a = c b ↔ a = b := (Fin.castLE_injective hn).eq_iff
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have hD₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  have hD : (d : ℝ) ≠ 0 := by positivity
  have s₁ (a : Fin n) : ∑ i, isoTensor d s o i (c a) i (c a) =
      d * ((lambdaS d s + lambdaOmega d o) / 2) + (lambdaS d s - lambdaOmega d o) / 2 -
        lambdaS d s / d := by
    simp [isoTensor, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s₂ (a b : Fin n) : isoTensor d s o (c a) (c b) (c a) (c b) +
      isoTensor d s o (c a) (c b) (c b) (c a) =
        lambdaS d s + (lambdaS d s - 2 * lambdaS d s / d) * if a = b then 1 else 0 := by
    simp only [isoTensor, hinj, eq_comm (a := b) (b := a)]
    split_ifs <;> ring
  simp only [s₁, s₂, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  simp only [lambdaS, lambdaOmega, tensorH]
  field_simp
  ring

private theorem integral_diag_sq {Y : Ω → Matrix (Fin d) (Fin d) ℝ} {s o : ℝ}
    (h : HasCov P Y (isoTensor d s o)) (θ : Fin d → ℝ) :
    Integrable (fun ω => (∑ i, θ i * Y ω i i) ^ 2) P ∧
      ∫ ω, (∑ i, θ i * Y ω i i) ^ 2 ∂P =
        lambdaS d s * (∑ i, θ i ^ 2 - (∑ i, θ i) ^ 2 / d) := by
  have hI (i j : Fin d) : Integrable (fun ω => θ i * θ j * (Y ω i i * Y ω j j)) P :=
    (Tensor.integrable_entry_mul_of_hasCov h _ _ _ _).const_mul _
  have he (ω : Ω) : (∑ i, θ i * Y ω i i) ^ 2 = ∑ i, ∑ j, θ i * θ j * (Y ω i i * Y ω j j) := by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  have hj (i : Fin d) := integral_finsetSum Finset.univ fun j _ => hI i j
  have hT (i j : Fin d) : θ i * θ j * isoTensor d s o i i j j =
      lambdaS d s * (if i = j then θ i * θ j else 0) - lambdaS d s / d * (θ i * θ j) := by
    simp only [isoTensor]
    split_ifs <;> ring
  simp only [hj, integral_const_mul, Tensor.integral_entry_mul_of_hasCov h, hT,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_mul]
  simp only [pow_two]
  ring

private theorem prod_le_sum_pow_card {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) : ∏ i, a i ≤ ∑ i, a i ^ Fintype.card ι := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  calc
    _ ≤ ∏ _i : ι, a j := Finset.prod_le_prod₀ (fun i _ => ha i) fun i hi => hj i hi
    _ = a j ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ _ := Finset.single_le_sum (f := fun i => a i ^ Fintype.card ι)
      (fun i _ => pow_nonneg (ha i) _) (Finset.mem_univ j)

variable [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

private theorem prod_wedge_sq_le (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (p : Fin d → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let Z := fun ω => ∏ k : Fin d,
        wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ stdFrame k a) ^ p k
      MemLp Z 2 P ∧ (∫ ω, Z ω ^ 2 ∂P) ≤ C := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let w := fun (t : ℝ≥0) (k : Fin d) ω => wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ stdFrame k a)
  have hw (t k ω) : 0 ≤ w t k ω := Real.sqrt_nonneg _
  choose C hC H using fun k : Fin d => exists_wedgeNorm_rpow_leftBrownian_sq_le hd hG β (p k * d)
    (stdFrame k) (stdFrame_orthonormal k)
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC k, ?_⟩
  intro t ht Z
  have hm (k : Fin d) (q : ℝ) : AEMeasurable (fun ω => w t k ω ^ q) P :=
    (measurable_wedgeNorm_rpow_mulVec (stdFrame k) q).comp_aemeasurable
      (leftBrownian hG β t).measurable.aemeasurable
  have hZm : AEMeasurable Z P := by
    have := Finset.aemeasurable_fun_prod Finset.univ fun (k : Fin d) _ => hm k (p k)
    exact this
  have hle (ω : Ω) : Z ω ^ 2 ≤ ∑ k, (w t k ω ^ (p k * d)) ^ 2 := by
    calc
      Z ω ^ 2 = ∏ k, (w t k ω ^ p k) ^ 2 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∑ k, ((w t k ω ^ p k) ^ 2) ^ Fintype.card (Fin d) :=
        prod_le_sum_pow_card fun k => sq_nonneg _
      _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [Fintype.card_fin, Real.rpow_mul (hw t k ω), Real.rpow_natCast, pow_right_comm]
  have hI (k : Fin d) : Integrable (fun ω => (w t k ω ^ (p k * d)) ^ 2) P :=
    (H k t ht).1.integrable_sq
  have hS := integrable_finsetSum Finset.univ fun k _ => hI k
  have hZi : Integrable (fun ω => Z ω ^ 2) P :=
    hS.mono' (hZm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle ω)
  refine ⟨(memLp_two_iff_integrable_sq hZm.aestronglyMeasurable).2 hZi,
    (integral_mono hZi hS hle).trans ?_⟩
  rw [integral_finsetSum _ fun k _ => hI k]
  exact Finset.sum_le_sum fun k _ => (H k t ht).2

/-- Small-time expansion of a product of real powers of the volumes of the first columns of
`𝐇_t`, for the general isotropic covariance `𝖢`. With `θ = suffixSum p`, the first-order term is
`β² (∑_k p_k ((k+1)(d-k-1) λ_S - (k+1) h(𝖢)) / 2 + (λ_S/2) (|θ|² - (∑_i θ_i)²/d))`. -/
theorem exists_integral_prod_wedge_leftBrownian_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (p : Fin d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let Z := fun ω => ∏ k : Fin d,
        wedgeNorm (fun a : Fin (k + 1) => (leftBrownian hG β t ω).col (Fin.castLE k.isLt a)) ^ p k
      Integrable Z P ∧
        |(∫ ω, Z ω ∂P) - 1 - (t : ℝ) * (β ^ 2 *
          (∑ k : Fin d, p k * (((k : ℕ) + 1 : ℝ) * ((d : ℝ) - ((k : ℕ) + 1)) / 2 * lambdaS d σS2 -
              ((k : ℕ) + 1 : ℝ) * tensorH σS2 σΩ2 / 2) +
            lambdaS d σS2 / 2 *
              (∑ i, suffixSum p i ^ 2 - (∑ i, suffixSum p i) ^ 2 / d)))| ≤
          C * (t : ℝ) ^ (3 / 2 : ℝ) := by
  let f := fun x : Entries d => ∏ k : Fin d,
    wedgeNorm (fun a => (1 + Matrix.of x) *ᵥ stdFrame k a) ^ p k
  have hfH (t : ℝ≥0) (ω : Ω) : f (Matrix.of.symm (leftBrownian hG β t ω - 1)) = ∏ k : Fin d,
      wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ stdFrame k a) ^ p k := by
    simp only [f, Equiv.apply_symm_apply, add_sub_cancel]
  have hlocal := exists_prod_cubic (ρ := fun x : Entries d => frobNorm (Matrix.of x))
    norm_entries_le_frobNorm_of (L := prefixLinear p)
    (B := fun k => volumeBilinear (stdFrame k) (p k))
    (f := fun (k : Fin d) x => wedgeNorm (fun a => (1 + Matrix.of x) *ᵥ stdFrame k a) ^ p k)
    fun k => by
      obtain ⟨ε, K, hε, hK, H⟩ := wedgeNorm_rpow_one_add_cubic (stdFrame k)
        (stdFrame_orthonormal k) (p k)
      refine ⟨ε, K, hε, hK, fun x hx => ?_⟩
      have h := H (Matrix.of x) hx
      have hL : prefixLinear p k x = p k * ∑ a, stdFrame k a ⬝ᵥ (Matrix.of x *ᵥ stdFrame k a) := by
        rw [prefixLinear_apply, ← sum_castLE_eq_prefixSum]
        simp only [stdFrame, mulVec_single_one, single_one_dotProduct, col_apply, of_apply]
      rw [hL, volumeBilinear_apply_diag]
      exact h
  obtain ⟨C, hC, H⟩ := exists_leftBrownian_observable_remainder_le hd hG β f _ _ hlocal (by
    simp only [hfH]
    exact prod_wedge_sq_le hd hG β p)
  refine ⟨C, hC, ?_⟩
  intro t ht Z
  have h := H t ht
  have hZ : (fun ω => f (Matrix.of.symm (leftBrownian hG β t ω - 1))) = Z := funext fun ω => by
    rw [hfH]
    simp only [stdFrame, mulVec_single_one, Z]
  have hcov := hasCov_brownian_smul hG β t
  have hq (k : Fin d) := integral_gramQuad hd hcov (Nat.succ_le_of_lt k.isLt)
  have hD := integral_diag_sq hcov (suffixSum p)
  have hS : Integrable (fun ω => ∑ k : Fin d, p k * gramQuad (Nat.succ_le_of_lt k.isLt)
      (Matrix.of.symm (β • G t ω))) P :=
    integrable_finsetSum _ fun k _ => (hq k).1.const_mul (p k)
  have hE : ∫ ω, prodQuadratic (prefixLinear p) (fun k => volumeBilinear (stdFrame k) (p k))
      (Matrix.of.symm (β • G t ω)) (Matrix.of.symm (β • G t ω)) ∂P = (t : ℝ) * (β ^ 2 *
          (∑ k : Fin d, p k * (((k : ℕ) + 1 : ℝ) * ((d : ℝ) - ((k : ℕ) + 1)) / 2 * lambdaS d σS2 -
              ((k : ℕ) + 1 : ℝ) * tensorH σS2 σΩ2 / 2) +
            lambdaS d σS2 / 2 *
              (∑ i, suffixSum p i ^ 2 - (∑ i, suffixSum p i) ^ 2 / d))) := by
    simp_rw [prodQuadratic_prefix]
    have e₁ := integral_finsetSum Finset.univ fun (k : Fin d) _ => (hq k).1.const_mul (p k)
    simp only [integral_const_mul, (hq _).2] at e₁
    refine (integral_add hS (hD.1.const_mul _)).trans ((congrArg₂ (· + ·) e₁
      ((integral_const_mul _ _).trans (congrArg (1 / 2 * ·) hD.2))).trans ?_)
    have hl : lambdaS d (β ^ 2 * t * σS2) = t * β ^ 2 * lambdaS d σS2 := by
      simp only [lambdaS]; ring
    have hh : tensorH (β ^ 2 * t * σS2) (β ^ 2 * t * σΩ2) = t * β ^ 2 * tensorH σS2 σΩ2 := by
      simp only [tensorH]; ring
    have hs : ∑ k : Fin d, p k * (((k : ℕ) + 1 : ℕ) * ((d : ℝ) - ((k : ℕ) + 1 : ℕ)) / 2 *
          (t * β ^ 2 * lambdaS d σS2) - ((k : ℕ) + 1 : ℕ) * (t * β ^ 2 * tensorH σS2 σΩ2) / 2) =
        t * β ^ 2 * ∑ k : Fin d, p k * (((k : ℕ) + 1 : ℝ) * ((d : ℝ) - ((k : ℕ) + 1)) / 2 *
          lambdaS d σS2 - ((k : ℕ) + 1 : ℝ) * tensorH σS2 σΩ2 / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hl, hh]
    refine (congrArg (· + _) hs).trans ?_
    ring
  dsimp only at h
  rw [hE, hZ] at h
  exact h

end MatrixChaos
