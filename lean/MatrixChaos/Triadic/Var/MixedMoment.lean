module

public import MatrixChaos.Triadic.Mart.Pair
public import MatrixChaos.Frozen.Defs.chat
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MatrixChaos.Tensor.Gaussian.SecondMoments
import MatrixChaos.Common.Gaussian.Isotropy
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod

/-! # The mixed moment of a Gaussian matrix and its exponential

The symmetric part of the mixed moment, divided by the coupling, is positive definite
uniformly at small coupling for the centred Gaussian law with covariance `κ₀ Ĉ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal BigOperators

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Ω → Matrix (Fin d) (Fin d) ℝ}

@[expose] noncomputable def triadicMixedMoment (P : Measure Ω)
    (G : Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (e : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral P (fun ω => vecMulVec (exp (β • G ω) *ᵥ e) (G ω *ᵥ e))

omit [IsProbabilityMeasure P] in
private theorem memLp_triadic_mulVec_entry
    {U : Ω → Matrix (Fin d) (Fin d) ℝ} (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (e : Fin d → ℝ) (i : Fin d) : MemLp (fun ω => (U ω *ᵥ e) i) 2 P :=
  by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun j _ => (hU i j).mul_const (e j)

private theorem integral_triadic_mulVec_entry_eq_zero
    (hG : ∀ i j, MemLp (fun ω => G ω i j) 2 P)
    (h0 : ∀ i j, ∫ ω, G ω i j ∂P = 0)
    (e : Fin d → ℝ) (i : Fin d) : ∫ ω, (G ω *ᵥ e) i ∂P = 0 := by
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ (fun j _ => ((hG i j).integrable one_le_two).mul_const _)]
  simp only [integral_mul_const, h0, zero_mul, Finset.sum_const_zero]

open scoped Matrix.Norms.Frobenius in
private theorem triadic_norm_eq_frobNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ = frobNorm A := by
  rw [Matrix.frobenius_norm_def, frobNorm, frob, Matrix.trace, Real.sqrt_eq_rpow]
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _

private theorem triadic_norm_exp_remainder {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (M : A) : ‖exp M - 1 - M‖ ≤ ‖M‖ ^ 2 * Real.exp ‖M‖ := by
  have ht := (hasSum_nat_add_iff' 2).2 (exp_series_hasSum_exp' (𝕂 := ℝ) M)
  norm_num [Finset.sum_range_succ, sub_sub] at ht
  have hr := (exp_series_hasSum_exp' (𝕂 := ℝ) ‖M‖).mul_left (‖M‖ ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at hr
  rw [sub_sub]
  refine ht.norm_le_of_bounded hr fun n => ?_
  have hfac : (↑(n + 2).factorial : ℝ)⁻¹ ≤ (↑n.factorial : ℝ)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, smul_eq_mul]
  calc
    _ ≤ (↑(n + 2).factorial : ℝ)⁻¹ * ‖M‖ ^ (n + 2) :=
      mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by positivity)
    _ = (↑(n + 2).factorial : ℝ)⁻¹ * (‖M‖ ^ n * ‖M‖ ^ 2) := by rw [pow_add]
    _ ≤ (↑n.factorial : ℝ)⁻¹ * (‖M‖ ^ n * ‖M‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = _ := by ring

open scoped Matrix.Norms.Frobenius in
private theorem triadic_abs_mulVec_le (M : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ)
    (he : e ⬝ᵥ e = 1) (i : Fin d) : |(M *ᵥ e) i| ≤ (d : ℝ) * ‖M‖ := by
  have heb j : |e j| ≤ 1 := by
    have hs : (e j) ^ 2 ≤ ∑ l, (e l) ^ 2 :=
      Finset.single_le_sum (f := fun l => (e l) ^ 2)
        (fun l _ => sq_nonneg (e l)) (Finset.mem_univ j)
    simp only [pow_two] at hs
    change e j * e j ≤ e ⬝ᵥ e at hs
    rw [he] at hs
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  calc
    _ ≤ ∑ j, |M i j * e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, ‖M‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (heb j) (abs_nonneg _)).trans
        (by simpa only [mul_one, triadic_norm_eq_frobNorm] using abs_entry_le_frobNorm M i j)
    _ = _ := by simp

private theorem triadic_measurable_frobNorm : Measurable (frobNorm (d := d)) := by
  have h (M : Matrix (Fin d) (Fin d) ℝ) : frobNorm M = Real.sqrt (∑ i, ∑ j, M j i ^ 2) := by
    simp only [frobNorm, frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, pow_two]
  rw [funext h]
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ =>
      (((measurable_pi_apply i).comp (measurable_pi_apply j)).pow_const 2))

open scoped Matrix.Norms.Frobenius in
private theorem triadic_integrable_cubic_exp (hG : HasGaussianLaw G P) :
    Integrable (fun ω => ‖G ω‖ ^ 3 * Real.exp ‖G ω‖) P := by
  have hnorm := triadic_measurable_frobNorm (d := d)
  have hmeas : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => ‖M‖ ^ 3 * Real.exp ‖M‖) := by
    simp only [triadic_norm_eq_frobNorm]
    exact (hnorm.pow_const 3).mul (Real.measurable_exp.comp hnorm)
  refine ((hG.integrable_exp_frobNorm 2).const_mul 6).mono'
    (hmeas.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← triadic_norm_eq_frobNorm]
  have hp := Real.pow_div_factorial_le_exp ‖G ω‖ (norm_nonneg (G ω)) 3
  norm_num at hp
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp hp)
    (Real.exp_pos ‖G ω‖).le
  rw [two_mul, Real.exp_add]
  linarith only [ht]

open scoped Matrix.Norms.Frobenius in
private theorem triadic_mixed_entry_error (hG : HasGaussianLaw G P)
    {T : Fin d → Fin d → Fin d → Fin d → ℝ} (hcov : HasCov P G T)
    {β : ℝ} (hβ : |β| ≤ 1) (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1) (i j : Fin d) :
    let S := matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e))
    |triadicMixedMoment P G β e i j - β * S i j| ≤
      |β| ^ 2 * ((d : ℝ) ^ 2 * ∫ ω, ‖G ω‖ ^ 3 * Real.exp ‖G ω‖ ∂P) := by
  let R (ω : Ω) := exp (β • G ω) - 1 - β • G ω
  let H (ω : Ω) := (R ω *ᵥ e) i * (G ω *ᵥ e) j
  have hL k := memLp_triadic_mulVec_entry (fun a b => (hcov.1 a b).1) e k
  have hE := memLp_triadic_mulVec_entry
    (fun a b => memLp_gaussianExp_entry hG β a b (p := 2) (by norm_num)) e i
  have h0 := integral_triadic_mulVec_entry_eq_zero (fun a b => (hcov.1 a b).1)
    (fun a b => (hcov.1 a b).2) e j
  have hident : ∀ ω, H ω =
      ((exp (β • G ω) *ᵥ e) i * (G ω *ᵥ e) j - e i * (G ω *ᵥ e) j) -
        β * ((G ω *ᵥ e) i * (G ω *ᵥ e) j) := by
    intro ω
    simp only [H, R, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
  have hiE : Integrable (fun ω => (exp (β • G ω) *ᵥ e) i * (G ω *ᵥ e) j) P :=
    hE.integrable_mul (hL j)
  have hi0 := ((hL j).integrable one_le_two).const_mul (e i)
  have hiL : Integrable (fun ω => β * ((G ω *ᵥ e) i * (G ω *ᵥ e) j)) P :=
    ((hL i).integrable_mul (hL j)).const_mul β
  have hsplit : (∫ ω, H ω ∂P) =
      triadicMixedMoment P G β e i j -
        β * matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e)) i j := by
    simp_rw [hident]
    have hh := integral_sub (hiE.sub hi0) hiL
    simp only [Pi.sub_apply] at hh
    rw [hh, integral_sub hiE hi0, integral_const_mul, h0,
      mul_zero, sub_zero, integral_const_mul]
    rfl
  change |triadicMixedMoment P G β e i j -
    β * matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e)) i j| ≤ _
  rw [← hsplit]
  calc
    |∫ ω, H ω ∂P| ≤ ∫ ω, |H ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (|β| ^ 2 * (d : ℝ) ^ 2) * (‖G ω‖ ^ 3 * Real.exp ‖G ω‖) ∂P := by
      refine integral_mono ((hiE.sub hi0).sub hiL |>.congr (.of_forall fun ω => (hident ω).symm)).abs
        ((triadic_integrable_cubic_exp hG).const_mul _) fun ω => ?_
      have hn : |β| * ‖G ω‖ ≤ ‖G ω‖ := mul_le_of_le_one_left (norm_nonneg _) hβ
      have hR : ‖R ω‖ ≤ (|β| * ‖G ω‖) ^ 2 * Real.exp ‖G ω‖ := by
        refine (triadic_norm_exp_remainder (β • G ω)).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn) (sq_nonneg _)
      calc
        |H ω| = |(R ω *ᵥ e) i| * |(G ω *ᵥ e) j| := abs_mul _ _
        _ ≤ ((d : ℝ) * ‖R ω‖) * ((d : ℝ) * ‖G ω‖) :=
          mul_le_mul (triadic_abs_mulVec_le _ e he i) (triadic_abs_mulVec_le _ e he j)
            (abs_nonneg _) (by positivity)
        _ ≤ ((d : ℝ) * ((|β| * ‖G ω‖) ^ 2 * Real.exp ‖G ω‖)) * ((d : ℝ) * ‖G ω‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg d))
            (by positivity)
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

private theorem triadic_dotProduct_error (M : Matrix (Fin d) (Fin d) ℝ) {a : ℝ}
    (hM : ∀ i j, |M i j| ≤ a) (ha : 0 ≤ a) (w : Fin d → ℝ) :
    |w ⬝ᵥ (M *ᵥ w)| ≤ a * (d : ℝ) * (w ⬝ᵥ w) := by
  have hc : (∑ i, |w i|) ^ 2 ≤ (d : ℝ) * (w ⬝ᵥ w) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d => (1 : ℝ)) (fun i => |w i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hh
    simpa only [dotProduct, pow_two] using hh
  calc
    _ ≤ ∑ i, ∑ j, |w i * (M i j * w j)| := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |w i| * (a * |w j|) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simp only [abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _))
          (abs_nonneg _)
    _ = a * (∑ i, |w i|) ^ 2 := by simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc ha

omit [IsProbabilityMeasure P] in
private theorem triadic_column_cov_lower (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hcov : HasCov P G (isoTensor d (κ / 2) (κ / 2))) (e : Fin d → ℝ)
    (he : e ⬝ᵥ e = 1) (w : Fin d → ℝ) :
    let S := matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e))
    (κ / ((d : ℝ) + 2)) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w) := by
  dsimp only
  rw [Tensor.matrixIntegral_vecMulVec_of_hasCov_isoTensor hcov e, he, mul_one]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm e w]
  have hb : (w ⬝ᵥ e) ^ 2 ≤ w ⬝ᵥ w := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w e
    simp only [pow_two] at h
    change (w ⬝ᵥ e) * (w ⬝ᵥ e) ≤ (w ⬝ᵥ w) * (e ⬝ᵥ e) at h
    simpa only [he, mul_one, pow_two] using h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hd2 : 0 < (d : ℝ) + 2 := by positivity
  have hs : (lambdaS d (κ / 2) + lambdaOmega d (κ / 2)) / 2 =
      κ / ((d : ℝ) + 2) + 2 * κ / (((d : ℝ) - 1) * (d + 2)) := by
    unfold lambdaS lambdaOmega
    field_simp
    ring
  have ht : (lambdaS d (κ / 2) - lambdaOmega d (κ / 2)) / 2 - lambdaS d (κ / 2) / ↑d =
      -(2 * κ / (((d : ℝ) - 1) * (d + 2))) := by
    unfold lambdaS lambdaOmega
    field_simp
    ring
  rw [hs, ht, smul_eq_mul, smul_eq_mul, dotProduct_smul]
  rw [show MulOpposite.op (w ⬝ᵥ e) • (w ⬝ᵥ e) = (w ⬝ᵥ e) ^ 2 by
    change (w ⬝ᵥ e) * (w ⬝ᵥ e) = _
    rw [pow_two]]
  have h := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2 * κ / (((d : ℝ) - 1) * (d + 2)) by positivity)
  nlinarith only [h]

open scoped Matrix.Norms.Frobenius in
private theorem triadic_mixed_posDef_of_bound (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hG : HasGaussianLaw G P) (hcov : HasCov P G (isoTensor d (κ / 2) (κ / 2)))
    {β : ℝ} (hβ0 : 0 < |β|) (hβ1 : |β| ≤ 1)
    (hsmall : |β| * ((d : ℝ) ^ 3 * ∫ ω, ‖G ω‖ ^ 3 * Real.exp ‖G ω‖ ∂P) <
      κ / ((d : ℝ) + 2))
    (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1) :
    let A := triadicMixedMoment P G β e
    ((2 * β)⁻¹ • (A + Aᵀ)).PosDef := by
  dsimp only
  let A := triadicMixedMoment P G β e
  let B := (2 * β)⁻¹ • (A + Aᵀ)
  let S := matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e))
  let C := ∫ ω, ‖G ω‖ ^ 3 * Real.exp ‖G ω‖ ∂P
  let a := |β| * ((d : ℝ) ^ 2 * C)
  have hC : 0 ≤ C := integral_nonneg fun ω => by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hS (i j : Fin d) : S j i = S i j :=
    integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  have herr (i j : Fin d) : |(B - S) i j| ≤ a := by
    have h₁ := triadic_mixed_entry_error hG hcov hβ1 e he i j
    have h₂ := triadic_mixed_entry_error hG hcov hβ1 e he j i
    change |A i j - β * S i j| ≤ |β| ^ 2 * ((d : ℝ) ^ 2 * C) at h₁
    change |A j i - β * S j i| ≤ |β| ^ 2 * ((d : ℝ) ^ 2 * C) at h₂
    rw [hS i j] at h₂
    have hb : (B - S) i j = ((A i j - β * S i j) + (A j i - β * S i j)) / (2 * β) := by
      change (2 * β)⁻¹ * (A i j + A j i) - S i j = _
      field_simp [abs_pos.mp hβ0]
      ring
    rw [hb, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by positivity)).2
    exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [a]; ring))
  change B.PosDef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (.ext fun i j => ?_) fun w hw => ?_
  · change (2 * β)⁻¹ * (A j i + A i j) = (2 * β)⁻¹ * (A i j + A j i)
    rw [add_comm (A j i)]
  rw [star_trivial]
  have hwpos : 0 < w ⬝ᵥ w := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    exact (sq_pos_of_ne_zero hi).trans_le
      (show w i ^ 2 ≤ w ⬝ᵥ w by
        simpa only [dotProduct, pow_two] using
          Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg (w j))
            (Finset.mem_univ i))
  have hbase := triadic_column_cov_lower hd hκ hcov e he w
  have herror := neg_le_of_abs_le (triadic_dotProduct_error _ herr ha w)
  rw [Matrix.sub_mulVec, dotProduct_sub] at herror
  have hs : a * (d : ℝ) < κ / ((d : ℝ) + 2) := by
    dsimp [a, C]
    convert hsmall using 1; ring
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hs) hwpos) (by linarith only [hbase, herror])

/-- The small-coupling bound depends only on dimension and the covariance scale. -/
theorem exists_triadicMixedMoment_posDef (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (G : Ω → Matrix (Fin d) (Fin d) ℝ),
        HasGaussianLaw G P → HasCov P G (isoTensor d (κ / 2) (κ / 2)) →
      ∀ β : ℝ, 0 < |β| → |β| < δ →
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
        let A := triadicMixedMoment P G β e
        ((2 * β)⁻¹ • (A + Aᵀ)).PosDef := by
  let T := isoTensor d (κ / 2) (κ / 2)
  let μ := Gaussian.gaussianMatrix T
  have hT : Gaussian.IsCovTensor T := Gaussian.isCovTensor_isoTensor hd (by positivity) (by positivity)
  have hμ : HasGaussianLaw id μ := Gaussian.hasGaussianLaw_gaussianMatrix hT
  let C := ∫ M, frobNorm M ^ 3 * Real.exp (frobNorm M) ∂μ
  let K := (d : ℝ) ^ 3 * C + 1
  have hC : 0 ≤ C := integral_nonneg fun M =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg (frob M M)) _) (Real.exp_pos _).le
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := min 1 (κ / ((d : ℝ) + 2) / K)
  refine ⟨δ, lt_min one_pos (by positivity), ?_⟩
  intro Ω _ P _ G hG hcov β hβ0 hβ e he
  apply triadic_mixed_posDef_of_bound hd hκ hG hcov hβ0
    ((lt_min_iff.mp hβ).1.le) _ e he
  open scoped Matrix.Norms.Frobenius in
  have hmoment : (∫ ω, ‖G ω‖ ^ 3 * Real.exp ‖G ω‖ ∂P) = C := by
    simp only [triadic_norm_eq_frobNorm]
    have hl := Gaussian.identDistrib_of_hasCov hG hμ hcov (Gaussian.hasCov_gaussianMatrix hT)
    exact (hl.comp ((triadic_measurable_frobNorm.pow_const 3).mul
      (Real.measurable_exp.comp triadic_measurable_frobNorm))).integral_eq
  rw [hmoment]
  calc
    _ ≤ |β| * K := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hβ0.le
    _ < _ := (lt_div_iff₀ hK).1 ((lt_min_iff.mp hβ).2)

variable {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The exponential-linear two-point coefficient is the mixed moment at the origin
times the normalized spatial covariance. -/
theorem integral_triadic_mixed_pair (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hm : Measurable (fun ω => X 0 ω 0)) (hk : SatisfiesK1 k₀)
    (x y : EuclideanSpace ℝ (Fin d)) (e : Fin d → ℝ) (i j : Fin d) :
    (∫ ω, (exp (β • X 0 ω x) *ᵥ e) i * (X 0 ω y *ᵥ e) j ∂P) =
      (k₀ (x - y) / k₀ 0) * triadicMixedMoment P (fun ω => X 0 ω 0) β e i j := by
  let G := fun ω => X 0 ω 0
  let ρ := k₀ (x - y) / k₀ 0
  let s := Real.sqrt (1 - ρ ^ 2)
  let F (A : Matrix (Fin d) (Fin d) ℝ) := (exp (β • A) *ᵥ e) i
  let L (A : Matrix (Fin d) (Fin d) ℝ) := (A *ᵥ e) j
  have hF : Measurable F := by
    exact ((continuous_apply i).comp ((continuous_matrixExp.comp
      (continuous_id.const_smul β)).matrix_mulVec (continuous_const (y := e)))).measurable
  have hL : Measurable L :=
    ((continuous_apply j).comp (continuous_id.matrix_mulVec (continuous_const (y := e)))).measurable
  have hlaw : IdentDistrib (fun ω => (X 0 ω x, X 0 ω y)) (gaussianCorrelationPair G ρ) P
      (P.prod P) := by
    simpa only [pow_zero, one_smul] using identDistrib_triadicNoise_pair hX hm hk 0 x y
  have hG := hasGaussianLaw_triadicNoise_eval hX 0 0
  have hc := hasCov_triadicNoise_eval hX 0 0
  have hFp : MemLp (F ∘ G) 2 P := memLp_triadic_mulVec_entry
    (fun a b => memLp_gaussianExp_entry hG β a b (p := 2) (by norm_num)) e i
  have hLp : MemLp (L ∘ G) 2 P :=
    memLp_triadic_mulVec_entry (fun a b => (hc.1 a b).1) e j
  have hzero : (∫ ω, L (G ω) ∂P) = 0 :=
    integral_triadic_mulVec_entry_eq_zero (fun a b => (hc.1 a b).1) (fun a b => (hc.1 a b).2) e j
  let f (p : Ω × Ω) := (F ∘ G) p.1 * (L ∘ G) p.1
  let g (p : Ω × Ω) := (F ∘ G) p.1 * (L ∘ G) p.2
  have hf : Integrable f (P.prod P) := (hFp.integrable_mul hLp).comp_fst P
  have hg : Integrable g (P.prod P) := (hFp.comp_fst P).integrable_mul (hLp.comp_snd P)
  have hfg : ∀ p : Ω × Ω, F (gaussianCorrelationPair G ρ p).1 *
      L (gaussianCorrelationPair G ρ p).2 = ρ * f p + s * g p := by
    intro p
    simp only [gaussianCorrelationPair, L, Matrix.add_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, f, g, s]
    ring
  calc
    _ = ∫ p, F (gaussianCorrelationPair G ρ p).1 *
        L (gaussianCorrelationPair G ρ p).2 ∂(P.prod P) :=
      (hlaw.comp ((hF.comp measurable_fst).mul (hL.comp measurable_snd))).integral_eq
    _ = ∫ p, ρ * f p + s * g p ∂(P.prod P) := integral_congr_ae (.of_forall hfg)
    _ = _ := by
      rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
      have hfi : (∫ p, f p ∂(P.prod P)) = ∫ ω, F (G ω) * L (G ω) ∂P := by
        simpa only [mul_one, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, f,
          Function.comp_apply] using
          integral_prod_mul (μ := P) (ν := P) (fun ω => F (G ω) * L (G ω)) (fun _ => (1 : ℝ))
      rw [hfi, show (∫ p, g p ∂(P.prod P)) = 0 by
        rw [show (∫ p, g p ∂(P.prod P)) = _ from integral_prod_mul (F ∘ G) (L ∘ G)]
        rw [show (∫ ω, (L ∘ G) ω ∂P) = 0 from hzero, mul_zero], mul_zero, add_zero]
      rfl

end MatrixChaos.Triadic
