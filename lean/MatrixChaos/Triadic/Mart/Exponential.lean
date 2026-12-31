module

public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Common.Gaussian.Law
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Exponential moments and marginal laws of triadic Gaussian fields -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

open scoped Matrix.Norms.Frobenius in
private theorem norm_eq_frobNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ = frobNorm A := by
  rw [Matrix.frobenius_norm_def, frobNorm, frob, Matrix.trace, Real.sqrt_eq_rpow]
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _

open scoped Matrix.Norms.Frobenius in
private theorem norm_exp_bound (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖exp A‖ ≤ max ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ 1 * Real.exp ‖A‖ := by
  let C := max ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ 1
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖A‖ : ℝ)).mul_left C
  rw [← Real.exp_eq_exp_ℝ] at h
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).norm_le_of_bounded h fun n => ?_
  have hpow : ‖A ^ n‖ ≤ C * ‖A‖ ^ n := by
    cases n with
    | zero => simpa only [pow_zero, mul_one] using le_max_left ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ 1
    | succ n =>
      exact (norm_pow_le' A n.succ_pos).trans
        (le_mul_of_one_le_left (pow_nonneg (norm_nonneg A) _) (le_max_right _ _))
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((n.factorial : ℝ)⁻¹) * (C * ‖A‖ ^ n) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring


open scoped Matrix.Norms.Frobenius in
private theorem norm_pow_sub_pow_le (A B : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    ‖A ^ (n + 1) - B ^ (n + 1)‖ ≤ (n + 1 : ℝ) * (‖A‖ + ‖B‖) ^ n * ‖A - B‖ := by
  let R := ‖A‖ + ‖B‖
  have hA : ‖A‖ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hB : ‖B‖ ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A (n + 1), pow_succ B (n + 1), show A ^ (n + 1) * A - B ^ (n + 1) * B =
      A ^ (n + 1) * (A - B) + (A ^ (n + 1) - B ^ (n + 1)) * B by
        rw [mul_sub, sub_mul, sub_add_sub_cancel]]
    calc
      _ ≤ ‖A ^ (n + 1)‖ * ‖A - B‖ + ‖A ^ (n + 1) - B ^ (n + 1)‖ * ‖B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ R ^ (n + 1) * ‖A - B‖ + ((n + 1 : ℝ) * R ^ n * ‖A - B‖) * R := by
        have ha := (norm_pow_le' A (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
        gcongr
      _ = _ := by simp only [Nat.cast_succ, ← show ‖A‖ + ‖B‖ = R from rfl, pow_succ]; ring

/-- A Lipschitz estimate for the exponential, weighted by the sizes of its two arguments. -/
theorem frobNorm_exp_sub_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (exp A - exp B) ≤ frobNorm (A - B) * Real.exp (frobNorm A + frobNorm B) := by
  open scoped Matrix.Norms.Frobenius in
  simp only [← norm_eq_frobNorm]
  open scoped Matrix.Norms.Frobenius in
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).sub
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hshift := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul, sub_self, sub_zero, ← smul_sub] at hshift
  have hg := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖A‖ + ‖B‖)).mul_left ‖A - B‖
  rw [← Real.exp_eq_exp_ℝ] at hg
  refine hshift.norm_le_of_bounded hg fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le A B n) (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

open scoped Matrix.Norms.Frobenius in
/-- The exponential difference in the correlation coupling retains a factor of the correlation. -/
theorem frobNorm_exp_correlation_bound (A B : Matrix (Fin d) (Fin d) ℝ) (β ρ : ℝ) (hρ : |ρ| ≤ 1) :
    frobNorm (exp (β • A)) *
      frobNorm (exp (β • (ρ • A + Real.sqrt (1 - ρ ^ 2) • B)) - exp (β • B)) ≤
    |ρ| * (max (frobNorm (1 : Matrix (Fin d) (Fin d) ℝ)) 1 * |β|) *
      Real.exp ((2 * |β| + 1) * (frobNorm A + frobNorm B)) := by
  let s := Real.sqrt (1 - ρ ^ 2)
  let M := ρ • A + s • B
  let r := ‖A‖ + ‖B‖
  let C := max ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ 1
  have hs : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.2 (by simpa only [one_pow] using (sq_le_sq (a := ρ) (b := 1)).2 (by simpa using hρ)))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
  have hsρ : |s - 1| ≤ |ρ| := by
    apply sq_le_sq.1
    nlinarith only [hs, hs0, mul_nonneg hs0 (sub_nonneg.2 hs1)]
  have hM : ‖M‖ ≤ r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hρ) (mul_le_of_le_one_left (norm_nonneg _) hs1)
  have hD : ‖M - B‖ ≤ |ρ| * r := by
    dsimp only [M, r]
    rw [add_sub_assoc, show s • B - B = (s - 1) • B by rw [sub_smul, one_smul]]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hsρ (norm_nonneg B))
  simp only [← norm_eq_frobNorm]
  have hE := frobNorm_exp_sub_le (β • M) (β • B)
  simp only [← norm_eq_frobNorm, ← smul_sub, norm_smul, Real.norm_eq_abs] at hE
  have hA := norm_exp_bound (β • A)
  rw [norm_smul, Real.norm_eq_abs] at hA
  calc
    _ ≤ (C * Real.exp (|β| * ‖A‖)) *
        (|β| * (|ρ| * r) * Real.exp (|β| * ‖M‖ + |β| * ‖B‖)) := by
      exact mul_le_mul hA (hE.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = (|ρ| * (C * |β|)) * (r * Real.exp (|β| * (‖M‖ + r))) := by
      rw [show |β| * (‖M‖ + r) = |β| * ‖A‖ + (|β| * ‖M‖ + |β| * ‖B‖) by
        dsimp only [r]
        ring]
      simp only [Real.exp_add]
      ring
    _ ≤ _ := by
      have hr : r ≤ Real.exp r := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp r)
      rw [show (2 * |β| + 1) * (‖A‖ + ‖B‖) = r + |β| * (r + r) by
        change (2 * |β| + 1) * r = _; ring, Real.exp_add]
      gcongr

/-- The matrix exponential is continuous in the entrywise topology. -/
theorem continuous_matrixExp : Continuous (exp : Matrix (Fin d) (Fin d) ℝ → _) := by
  open scoped Matrix.Norms.Frobenius in
  exact NormedSpace.exp_continuous

/-- The Frobenius norm bounds each entry. -/
theorem abs_entry_le_frobNorm (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : |A i j| ≤ frobNorm A := by
  rw [frobNorm, frob, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  rw [Finset.sum_comm]
  calc
    |A i j| = Real.sqrt (A i j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt <|
      (Finset.single_le_sum (f := fun b => A i b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, A a b ^ 2)
          (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Each entry of the exponential of a Gaussian matrix has all finite moments. -/
theorem memLp_gaussianExp_entry [IsProbabilityMeasure P] {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hG : HasGaussianLaw G P) (β : ℝ) (i j : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => exp (β • G ω) i j) p P := by
  have hm : AEStronglyMeasurable (fun ω => exp (β • G ω) i j) P :=
    let h := ((continuous_matrixExp.comp (continuous_id.const_smul β)).matrix_elem i j).measurable
    (h.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable
  by_cases hp0 : p = 0
  · subst p
    exact memLp_zero_iff_aestronglyMeasurable.2 hm
  apply (integrable_norm_rpow_iff hm hp0 hp).1
  open scoped Matrix.Norms.Frobenius in
  have hbound (ω : Ω) : |exp (β • G ω) i j| ≤
      max ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ 1 * Real.exp (|β| * frobNorm (G ω)) := by
    refine (abs_entry_le_frobNorm _ _ _).trans ?_
    rw [← norm_eq_frobNorm]
    simpa only [norm_smul, Real.norm_eq_abs, norm_eq_frobNorm (G ω)] using norm_exp_bound (β • G ω)
  open scoped Matrix.Norms.Frobenius in
  let C := max ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ 1
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  refine ((hG.integrable_exp_frobNorm (p.toReal * |β|)).const_mul (C ^ p.toReal)).mono'
    (((measurable_id.pow_const p.toReal).comp_aemeasurable hm.norm.aemeasurable).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
  refine (Real.rpow_le_rpow (abs_nonneg _) (hbound ω) ENNReal.toReal_nonneg).trans_eq ?_
  rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

/-- Each marginal of the triadic field is Gaussian. -/
theorem hasGaussianLaw_triadicNoise_eval
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGaussianLaw (fun ω => X n ω x) P := by
  have h : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun y ω => X n ω y) P := hX.gaussian n
  exact h.hasGaussianLaw_eval x

/-- Every marginal has the same centred Gaussian law as the sample at scale zero and the origin. -/
theorem identDistrib_triadicNoise_eval [IsProbabilityMeasure P]
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω => X k ω x) (fun ω => X 0 ω 0) P P := by
  let T (i j a b : Fin d) := isoTensor d σS2 σΩ2 i j a b * k₀ 0
  have hcov (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : HasCov P (fun ω => X n ω y) T := by
    have hg : HasGaussianLaw (E := Fin d → Fin d → ℝ) (fun ω => X n ω y) P :=
      hasGaussianLaw_triadicNoise_eval hX n y
    refine ⟨fun i j => ⟨?_, hX.centred n y i j⟩, ?_⟩
    · exact (hg.map_of_measurable (ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i)
        ((measurable_pi_apply j).comp (measurable_pi_apply i))).memLp_two
    · funext i j a b
      simpa only [covTensor, T, sub_self, smul_zero] using hX.cov n y y i j a b
  exact Gaussian.identDistrib_of_hasCov (hasGaussianLaw_triadicNoise_eval hX k x)
    (hasGaussianLaw_triadicNoise_eval hX 0 0) (hcov k x) (hcov 0 0)

end MatrixChaos.Triadic
