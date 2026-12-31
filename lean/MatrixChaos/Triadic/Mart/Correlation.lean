module

public import MatrixChaos.Triadic.Mart.Pair
public import MatrixChaos.Frozen.Defs.alphaDisc
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The correlation factor for a pair of exponentials -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private theorem frob_expansion (A B : Mat d) : frob A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private theorem trace_mul_transpose (A B : Mat d) : (A * Bᵀ).trace = frob A B := by
  simp only [frob_expansion, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private theorem frobNorm_square (A : Mat d) : frobNorm A ^ 2 = frob A A := by
  rw [frobNorm, Real.sq_sqrt]
  simp only [frob_expansion, ← pow_two]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The factor τ(ρ), defined using independent copies of the reference Gaussian matrix. -/
@[expose] noncomputable def triadicTau (β ρ : ℝ) : ℝ :=
  (∫ p, frob (exp (β • (gaussianCorrelationPair (fun ω => X 0 ω 0) ρ p).1))
    (exp (β • (gaussianCorrelationPair (fun ω => X 0 ω 0) ρ p).2)) ∂P.prod P) /
    (d * mBeta P X β ^ 2)

private theorem integrable_frob_exp_pair {G H : Ω → Mat d} [IsProbabilityMeasure P]
    (hG : HasGaussianLaw G P) (hH : HasGaussianLaw H P) (β : ℝ) :
    Integrable (fun ω => frob (exp (β • G ω)) (exp (β • H ω))) P := by
  simp_rw [frob_expansion]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (memLp_gaussianExp_entry hG β i j (p := 2) (by norm_num)).integrable_mul
      (memLp_gaussianExp_entry hH β i j (p := 2) (by norm_num))

/-- The normalization at one is exactly the ratio defining the discrete exponent. -/
theorem triadicTau_one [IsProbabilityMeasure P] :
    triadicTau (P := P) (X := X) β 1 =
      (∫ ω, frobNorm (exp (β • X 0 ω 0)) ^ 2 ∂P) / (d * mBeta P X β ^ 2) := by
  unfold triadicTau
  simp only [gaussianCorrelationPair, one_pow, sub_self, Real.sqrt_zero, zero_smul, one_smul,
    add_zero, frobNorm_square]
  rw [integral_fun_fst (μ := P) (ν := P) (fun ω => frob (exp (β • X 0 ω 0)) (exp (β • X 0 ω 0))),
    probReal_univ, one_smul]

/-- At zero correlation the factor is one. -/
theorem triadicTau_zero [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hm : mBeta P X β ≠ 0) :
    triadicTau (P := P) (X := X) β 0 = 1 := by
  let A := fun ω => exp (β • X 0 ω 0)
  have hL i j : MemLp (fun ω => A ω i j) 2 P :=
    memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX 0 0) β i j (by norm_num)
  have hI i j : Integrable (fun p : Ω × Ω => A p.1 i j * A p.2 i j) (P.prod P) :=
    ((hL i j).comp_measurePreserving measurePreserving_fst).integrable_mul
      ((hL i j).comp_measurePreserving measurePreserving_snd)
  have hE i j : (∫ ω, A ω i j ∂P) = mBeta P X β * (1 : Mat d) i j :=
    congrFun (congrFun (matrixIntegral_triadicNoise_exp hd hX β 0 0) i) j
  unfold triadicTau
  have he : (fun p => frob (exp (β • (gaussianCorrelationPair (fun ω => X 0 ω 0) 0 p).1))
      (exp (β • (gaussianCorrelationPair (fun ω => X 0 ω 0) 0 p).2))) =
      fun p : Ω × Ω => ∑ i, ∑ j, A p.1 i j * A p.2 i j := by
    funext p
    simp only [gaussianCorrelationPair, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Real.sqrt_one,
      zero_smul, one_smul, zero_add, frob_expansion, A]
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
  have hi (i : Fin d) : (∫ p : Ω × Ω, ∑ j, A p.1 i j * A p.2 i j ∂P.prod P) =
      ∑ j, (mBeta P X β * (1 : Mat d) i j) ^ 2 := by
    rw [integral_finsetSum _ (fun j _ => hI i j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_prod_mul (fun ω => A ω i j) (fun ω => A ω i j), hE, pow_two]
  simp_rw [hi]
  have hs (i : Fin d) : (∑ j, (mBeta P X β * (1 : Mat d) i j) ^ 2) = mBeta P X β ^ 2 := by
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [Matrix.one_apply_ne hji.symm, mul_zero, zero_pow (by decide)])
      (fun hi => (hi (Finset.mem_univ _)).elim), Matrix.one_apply_eq, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => hs i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_self]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hm)

private theorem abs_frob_exp_le_half (A B : Mat d) :
    |frob A B| ≤ (frob A A + frob B B) / 2 := by
  simp only [frob_expansion]
  calc
    _ ≤ ∑ i, ∑ j, |A i j * B i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (A i j * A i j + B i j * B i j) / 2 := by
      gcongr with i _ j
      rw [abs_mul]
      nlinarith only [sq_nonneg (|A i j| - |B i j|), sq_abs (A i j), sq_abs (B i j)]
    _ = _ := by simp only [← Finset.sum_div, Finset.sum_add_distrib]

private theorem abs_integral_frob_exp_pair_le [IsProbabilityMeasure P]
    {G H : Ω → Mat d} (hG : HasGaussianLaw G P) (hH : HasGaussianLaw H P) (β : ℝ)
    (hEq : IdentDistrib H G P P) :
    |∫ ω, frob (exp (β • G ω)) (exp (β • H ω)) ∂P| ≤
      ∫ ω, frob (exp (β • G ω)) (exp (β • G ω)) ∂P := by
  let e := fun A : Mat d => exp (β • A)
  have h₁ := integrable_frob_exp_pair hG hG β
  have h₂ := integrable_frob_exp_pair hH hH β
  have h₁₂ := integrable_frob_exp_pair hG hH β
  have hme : Measurable (fun A => frob (e A) (e A)) := by
    simp only [frob_expansion]
    have h (i j : Fin d) : Measurable (fun A => e A i j) :=
      ((continuous_matrixExp.comp (continuous_id.const_smul β)).matrix_elem i j).measurable
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (h i j).mul (h i j)
  have hR : (∫ ω, frob (e (H ω)) (e (H ω)) ∂P) = ∫ ω, frob (e (G ω)) (e (G ω)) ∂P :=
    (hEq.comp hme).integral_eq
  calc
    _ ≤ ∫ ω, |frob (e (G ω)) (e (H ω))| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (frob (e (G ω)) (e (G ω)) + frob (e (H ω)) (e (H ω))) / 2 ∂P :=
      integral_mono h₁₂.abs ((h₁.add h₂).div_const 2) (fun _ => abs_frob_exp_le_half _ _)
    _ = _ := by rw [integral_div, integral_add h₁ h₂, hR, add_self_div_two]

/-- The correlation is bounded in absolute value by the completely correlated factor. -/
theorem abs_triadicTau_le_one [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : Measurable (fun ω => X 0 ω 0))
    (hm : mBeta P X β ≠ 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |triadicTau (P := P) (X := X) β ρ| ≤ triadicTau (P := P) (X := X) β 1 := by
  let G := fun ω => X 0 ω 0
  let U := gaussianCorrelationPair G ρ
  have hG := hasGaussianLaw_triadicNoise_eval hX 0 0
  have hg : HasGaussianLaw (E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
      (fun p => ((U p).1, (U p).2)) (P.prod P) := hasGaussianLaw_gaussianCorrelationPair hG hXm ρ
  have h₁ : HasGaussianLaw (fun p => (U p).1) (P.prod P) := hg.fst
  have h₂ : HasGaussianLaw (fun p => (U p).2) (P.prod P) := hg.snd
  have hf : IdentDistrib (Prod.fst : Ω × Ω → Ω) id (P.prod P) P :=
    ⟨measurable_fst.aemeasurable, measurable_id.aemeasurable, by simp only [Measure.map_fst_prod,
      Measure.map_id, measure_univ, one_smul]⟩
  have hi : IdentDistrib (fun p : Ω × Ω => G p.1) G (P.prod P) P := hf.comp hXm
  have hs : IdentDistrib (fun p => (U p).2) G (P.prod P) P :=
    identDistrib_gaussianCorrelationPair_snd hG (hasCov_triadicNoise_eval hX 0 0) hXm hρ
  have hEq : IdentDistrib (fun p => (U p).2) (fun p => (U p).1) (P.prod P) (P.prod P) :=
    hs.trans hi.symm
  let c := (d : ℝ) * mBeta P X β ^ 2
  have hpos : 0 < c := mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_ne_zero hm)
  rw [triadicTau_one]
  change |(∫ p, frob (exp (β • (U p).1)) (exp (β • (U p).2)) ∂P.prod P) / c| ≤
    (∫ ω, frobNorm (exp (β • G ω)) ^ 2 ∂P) / c
  rw [abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  have hle := abs_integral_frob_exp_pair_le (P := P.prod P) h₁ h₂ β hEq
  refine hle.trans_eq ?_
  simp only [frobNorm_square]
  exact (integral_fun_fst (μ := P) (ν := P) (fun ω => frob (exp (β • G ω)) (exp (β • G ω)))).trans
    (by rw [probReal_univ, one_smul])

/-- The expected two-point product of one exponential factor is scalar. -/
theorem matrixIntegral_triadicNoise_exp_pair [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : Measurable (fun ω => X 0 ω 0))
    (hk : SatisfiesK1 k₀) (hm : mBeta P X β ≠ 0) (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    matrixIntegral P (fun ω => exp (β • X k ω x) * (exp (β • X k ω y))ᵀ) =
      (mBeta P X β ^ 2 * triadicTau (P := P) (X := X) β (k₀ ((3 : ℝ) ^ k • (x - y)) / k₀ 0)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let G := fun ω => X 0 ω 0
  let ρ := k₀ ((3 : ℝ) ^ k • (x - y)) / k₀ 0
  let e (A : Mat d) := exp (β • A)
  let v (p : Mat d × Mat d) := e p.1 * (e p.2)ᵀ
  let U := fun ω => (X k ω x, X k ω y)
  let V := gaussianCorrelationPair G ρ
  have he : Continuous e := continuous_matrixExp.comp (continuous_id.const_smul β)
  have hv : Continuous v :=
    (he.comp continuous_fst).matrix_mul (he.comp continuous_snd).matrix_transpose
  have hL a b (z : EuclideanSpace ℝ (Fin d)) : MemLp (fun ω => e (X k ω z) a b) 2 P :=
    memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX k z) β a b (by norm_num)
  have hint i j : Integrable (fun ω => v (U ω) i j) P := by
    simp only [v, U, Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum _ fun l _ => (hL i l x).integrable_mul (hL j l y)
  have hUV : IdentDistrib U V P (P.prod P) := identDistrib_triadicNoise_pair hX hXm hk k x y
  have ht : Continuous (fun A : Mat d => A.trace) :=
    continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
  rw [matrixIntegral_eq_trace_smul_one_of_orthogonal hint]
  · have hh : (∫ ω, (v (U ω)).trace ∂P) = ∫ p, (v (V p)).trace ∂P.prod P :=
      (hUV.comp (ht.comp hv).measurable).integral_eq
    rw [hh]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [v, trace_mul_transpose, triadicTau]
    change ((d : ℝ)⁻¹ * (∫ p, frob (e (V p).1) (e (V p).2) ∂P.prod P)) • (1 : Mat d) =
      (mBeta P X β ^ 2 * ((∫ p, frob (e (V p).1) (e (V p).2) ∂P.prod P) /
        (d * mBeta P X β ^ 2))) • (1 : Mat d)
    congr 1
    field_simp
  · intro R hR
    let L := orthogonalConj R
    let W := fun p : Mat d × Mat d => (L p.1, L p.2)
    have hW : Measurable W :=
      (L.continuous.measurable.comp measurable_fst).prodMk (L.continuous.measurable.comp measurable_snd)
    have hVV : IdentDistrib (W ∘ V) V (P.prod P) (P.prod P) :=
      identDistrib_gaussianCorrelationPair_conj hXm ρ R (identDistrib_triadicNoise_conj hd hX 0 0 hR)
    have hU := (((hUV.comp hW).trans hVV).trans hUV.symm).comp hv.measurable
    have hR' := (Matrix.mem_orthogonalGroup_iff' _ _).1 hR
    have heq (A : Mat d) : e (L A) = R * e A * Rᵀ := by
      change exp (β • (R * A * Rᵀ)) = _
      simpa only [e, Matrix.mul_smul, Matrix.smul_mul] using
        (matrixExp_orthogonalConj (A := β • A) hR)
    have hvW (p : Mat d × Mat d) : v (W p) = R * v p * Rᵀ := by
      change e (L p.1) * (e (L p.2))ᵀ = _
      simp only [heq, v, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R, hR', one_mul]
    simpa only [Function.comp_def, hvW] using hU

private theorem abs_frob_le_mul (A B : Mat d) : |frob A B| ≤ frobNorm A * frobNorm B := by
  have hnonneg : 0 ≤ frobNorm A * frobNorm B :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine abs_le_of_sq_le_sq ?_ hnonneg
  simp only [mul_pow, frobNorm_square, frob_expansion]
  simpa only [pow_two, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => A p.1 p.2)
      (fun p : Fin d × Fin d => B p.1 p.2)

/-- The normalized correlation differs from one by at most a constant times |ρ|. -/
theorem abs_triadicTau_sub_one_le [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : Measurable (fun ω => X 0 ω 0))
    (hm : mBeta P X β ≠ 0) :
    ∃ L ≥ 0, ∀ ρ, |ρ| ≤ 1 → |triadicTau (P := P) (X := X) β ρ - 1| ≤ L * |ρ| := by
  let G := fun ω => X 0 ω 0
  let c := (d : ℝ) * mBeta P X β ^ 2
  let C := max (frobNorm (1 : Mat d)) 1 * |β|
  let w := fun ω => Real.exp ((2 * |β| + 1) * frobNorm (G ω))
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_ne_zero hm)
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (abs_nonneg _)
  have hG := hasGaussianLaw_triadicNoise_eval hX 0 0
  have hw : Integrable w P := hG.integrable_exp_frobNorm _
  refine ⟨C * (∫ p : Ω × Ω, w p.1 * w p.2 ∂P.prod P) / c,
    div_nonneg (mul_nonneg hC (integral_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))) hc.le, fun ρ hρ => ?_⟩
  let e (A : Mat d) := exp (β • A)
  let v (t : ℝ) (p : Ω × Ω) := frob (e (G p.1)) (e (gaussianCorrelationPair G t p).2)
  have hi (t : ℝ) : Integrable (v t) (P.prod P) := by
    let U := gaussianCorrelationPair G t
    have hg : HasGaussianLaw (E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
        (fun p => ((U p).1, (U p).2)) (P.prod P) := hasGaussianLaw_gaussianCorrelationPair hG hXm t
    exact integrable_frob_exp_pair hg.fst hg.snd β
  rw [← triadicTau_zero hd hX hm]
  change |(∫ p, v ρ p ∂P.prod P) / c - (∫ p, v 0 p ∂P.prod P) / c| ≤ _
  rw [← sub_div, ← integral_sub (hi ρ) (hi 0), abs_div, abs_of_pos hc, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi ρ |>.sub (hi 0)).abs
    ((hw.mul_prod hw).const_mul (C * |ρ|)) ?_).trans_eq ?_)
  · intro p
    have he : v ρ p - v 0 p =
        frob (e (G p.1)) (e (ρ • G p.1 + Real.sqrt (1 - ρ ^ 2) • G p.2) - e (G p.2)) := by
      simp only [v, gaussianCorrelationPair, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
        Real.sqrt_one, zero_smul, one_smul, zero_add, frob_expansion, Matrix.sub_apply,
        mul_sub, Finset.sum_sub_distrib]
    change |v ρ p - v 0 p| ≤ C * |ρ| * (w p.1 * w p.2)
    rw [he]
    refine (abs_frob_le_mul _ _).trans ((frobNorm_exp_correlation_bound _ _ β ρ hρ).trans_eq ?_)
    dsimp only [w]
    rw [mul_add, Real.exp_add, mul_comm |ρ| C]
  · rw [integral_const_mul]
    ring

end MatrixChaos.Triadic
