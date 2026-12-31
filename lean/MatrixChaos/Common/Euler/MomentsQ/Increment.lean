module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Gaussian.Law
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Moments of Gaussian Euler increments

The covariance bound controls each entry by the moments of a scaled standard Gaussian.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Frobenius pairing is the sum of the entrywise products. -/
theorem frob_eq_sum_entries (A B : Matrix (Fin d) (Fin d) ℝ) :
    frob A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The Frobenius norm squared is the sum of the squares of the entries. -/
theorem frobNorm_sq_eq_sum_entries (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobNorm, frob_eq_sum_entries, Real.sq_sqrt]
  · simp only [pow_two]
  · simp only [← pow_two]
    positivity

/-- The Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- The absolute value of each matrix entry is bounded by the Frobenius norm. -/
theorem abs_apply_le_frobNorm (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ frobNorm A := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (frobNorm_nonneg _) ?_
  rw [sq_abs, frobNorm_sq_eq_sum_entries]
  exact (Finset.single_le_sum (f := fun k => A i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, A k l ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))

/-- The Frobenius norm of the identity is the square root of the dimension. -/
theorem frobNorm_one_eq : frobNorm (1 : Matrix (Fin d) (Fin d) ℝ) = Real.sqrt d := by
  simp only [frobNorm, frob, transpose_one, mul_one, Matrix.trace_one, Fintype.card_fin]

/-- The Frobenius norm satisfies the triangle inequality. -/
theorem frobNorm_add_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm, frob_eq_sum_entries, Real.sqrt_eq_rpow, Matrix.frobenius_norm_def,
    Real.norm_eq_abs, Real.rpow_two, sq_abs, ← pow_two] using norm_add_le A B

/-- Scalar multiplication scales the Frobenius norm by the absolute value of the scalar. -/
theorem frobNorm_smul_eq (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm, frob_eq_sum_entries, Real.sqrt_eq_rpow, Matrix.frobenius_norm_def,
    Real.norm_eq_abs, Real.rpow_two, sq_abs, ← pow_two] using norm_smul c A

/-- The Frobenius norm is submultiplicative. -/
theorem frobNorm_mul_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm, frob_eq_sum_entries, Real.sqrt_eq_rpow, Matrix.frobenius_norm_def,
    Real.norm_eq_abs, Real.rpow_two, sq_abs, ← pow_two] using Matrix.frobenius_norm_mul A B

/-- The Frobenius norm raised to a fixed nonnegative real power is continuous. -/
theorem continuous_frobNorm_rpow {q : ℝ} (hq : 0 ≤ q) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => frobNorm A ^ q) := by
  have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => ∑ i, ∑ j, A i j * A i j) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      have hentry : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      hentry.mul hentry
  simpa only [frobNorm, frob_eq_sum_entries] using hc.sqrt.rpow_const (fun _ => Or.inr hq)

theorem frobNorm_rpow_le_sum {q : ℝ} (hq : 2 ≤ q) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A ^ q ≤ ((d : ℝ) ^ 2) ^ (q / 2 - 1) *
      ∑ p : Fin d × Fin d, |A p.1 p.2| ^ q := by
  have hl : frobNorm A ^ q = (∑ p : Fin d × Fin d, (A p.1 p.2) ^ (2 : ℕ)) ^ (q / 2) := by
    rw [Fintype.sum_prod_type]
    change frobNorm A ^ q = (∑ i, ∑ j, A i j ^ (2 : ℕ)) ^ (q / 2)
    rw [← frobNorm_sq_eq_sum_entries, ← Real.rpow_natCast, ← Real.rpow_mul (frobNorm_nonneg A)]
    norm_num [mul_div_cancel₀]
  rw [hl]
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin d × Fin d))) (p := q / 2)
    (f := fun p => A p.1 p.2 ^ (2 : ℕ)) (by linarith) (fun _ _ => sq_nonneg _)
  have hexp (x : ℝ) : (x ^ (2 : ℕ)) ^ (q / 2) = |x| ^ q := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [mul_div_cancel₀]
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← pow_two, Nat.cast_pow,
    hexp] using h

/-- Integrable powers of all entries imply integrability of the Frobenius moment. -/
theorem integrable_frobNorm_rpow_of_entries {X : Ω → Matrix (Fin d) (Fin d) ℝ} {q : ℝ}
    (hq : 2 ≤ q) (hX : AEMeasurable X P)
    (hi : ∀ i j, Integrable (fun ω => |X ω i j| ^ q) P) :
    Integrable (fun ω => frobNorm (X ω) ^ q) P := by
  have hsum : Integrable (fun ω => ∑ p : Fin d × Fin d, |X ω p.1 p.2| ^ q) P :=
    integrable_finsetSum _ fun p _ => hi p.1 p.2
  exact (hsum.const_mul (((d : ℝ) ^ 2) ^ (q / 2 - 1))).mono'
    ((continuous_frobNorm_rpow (by linarith)).measurable.aestronglyMeasurable.comp_aemeasurable hX)
    (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (frobNorm_nonneg _) _)]
      exact frobNorm_rpow_le_sum hq (X ω))

private theorem gaussian_abs_rpow {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {q : ℝ} (hq : 0 ≤ q) :
    ∫ ω, |X ω| ^ q ∂P =
      (∫ x, |x| ^ q ∂gaussianReal 0 1) * (Real.sqrt (Var[X; P])) ^ q := by
  let c := Real.sqrt (Var[X; P])
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : (NNReal.mk (c ^ 2) (sq_nonneg c)) = (Var[X; P]).toNNReal := by
    ext
    simp [c, Real.sq_sqrt (variance_nonneg X P), Real.toNNReal_of_nonneg (variance_nonneg X P)]
  have hm : Measurable (fun x : ℝ => |x| ^ q) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hq)).measurable
  calc
    _ = ∫ x, |x| ^ q ∂(P.map X) := (integral_map hX.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x, |x| ^ q ∂((gaussianReal 0 1).map (c * ·)) := by
      rw [hX.map_eq_gaussianReal, hmean, gaussianReal_map_const_mul, hc₂, mul_zero, mul_one]
    _ = _ := by
      rw [integral_map (by fun_prop : Measurable (c * ·)).aemeasurable hm.aestronglyMeasurable]
      simp_rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _), integral_const_mul]
      exact mul_comm _ _

namespace IsEulerDriver

variable {Λ : ℝ≥0} {C₀ : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {a b : ℝ≥0}

/-- An entry of an increment has a real absolute moment bounded by the standard Gaussian
moment times the corresponding power of the covariance bound. -/
theorem integral_abs_rpow_increment_le (h : IsEulerDriver P Λ C₀ B Sig)
    (hab : a ≤ b) (hb : b ≤ Λ) {q : ℝ} (hq : 0 ≤ q) (i j : Fin d) :
    Integrable (fun ω => |(B b ω - B a ω) i j| ^ q) P ∧
      (∫ ω, |(B b ω - B a ω) i j| ^ q ∂P) ≤
        (∫ x, |x| ^ q ∂gaussianReal 0 1) * ((max C₀ 0) * ((b : ℝ) - a)) ^ (q / 2) := by
  have := h.isProbabilityMeasure
  let X : Ω → ℝ := fun ω => (B b ω - B a ω) i j
  have hX : HasGaussianLaw X P :=
    ((show HasGaussianLaw (E := Fin d → Fin d → ℝ) _ P from
      h.hasGaussianLaw_increment (hab.trans hb) hb).eval i).eval j
  have hvar : Var[X; P] ≤ (max C₀ 0) * ((b : ℝ) - a) := by
    rw [variance_eq_integral hX.aemeasurable, show ∫ ω, X ω ∂P = 0 from
      h.integral_increment (hab.trans hb) hb i j]
    simp only [sub_zero, X, pow_two]
    exact (le_abs_self _).trans ((h.abs_integral_increment_mul_le hab hb i j i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))))
  constructor
  · simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq] using
      (hX.memLp (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top).integrable_norm_rpow'
  · change (∫ ω, |X ω| ^ q ∂P) ≤ _
    rw [gaussian_abs_rpow hX (h.integral_increment (hab.trans hb) hb i j) hq,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (variance_nonneg X P), show (1 / 2 : ℝ) * q = q / 2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (variance_nonneg X P) hvar (by positivity))
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- The Frobenius moment of an increment scales as the length to the power `q/2`. -/
theorem integral_frobNorm_rpow_increment_le (q : ℝ) (hq : 2 ≤ q) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {Λ : ℝ≥0}
      {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ},
      IsEulerDriver P Λ C₀ B Sig → ∀ {a b : ℝ≥0}, a ≤ b → b ≤ Λ →
      Integrable (fun ω => frobNorm (B b ω - B a ω) ^ q) P ∧
        (∫ ω, frobNorm (B b ω - B a ω) ^ q ∂P) ≤ C * ((b : ℝ) - a) ^ (q / 2) := by
  let D := ((d : ℝ) ^ 2) ^ (q / 2 - 1)
  let m := ∫ x, |x| ^ q ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨D * ((d : ℝ) ^ 2 * (m * (max C₀ 0) ^ (q / 2))), by positivity, ?_⟩
  intro P Λ B Sig h a b hab hb
  have hi := fun i j => h.integral_abs_rpow_increment_le hab hb (by linarith : 0 ≤ q) i j
  have hX := (h.hasGaussianLaw_increment (hab.trans hb) hb).aemeasurable
  have hmoment := integrable_frobNorm_rpow_of_entries hq hX fun i j => (hi i j).1
  have hsum : Integrable (fun ω => ∑ p : Fin d × Fin d, |(B b ω - B a ω) p.1 p.2| ^ q) P :=
    integrable_finsetSum _ fun p _ => (hi p.1 p.2).1
  refine ⟨hmoment, (integral_mono hmoment (hsum.const_mul D) fun ω =>
    frobNorm_rpow_le_sum hq (B b ω - B a ω)).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun p _ => (hi p.1 p.2).1]
  calc
    _ ≤ D * ∑ _p : Fin d × Fin d, m * (max C₀ 0 * ((b : ℝ) - a)) ^ (q / 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => (hi p.1 p.2).2) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (le_max_right _ _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
      simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, pow_two, mul_assoc]

/-- Every increment of a centred Gaussian Euler driver has the law of its negative. -/
theorem identDistrib_neg_increment (h : IsEulerDriver P Λ C₀ B Sig) (ha : a ≤ Λ) (hb : b ≤ Λ) :
    IdentDistrib (fun ω => -(B b ω - B a ω)) (fun ω => B b ω - B a ω) P P := by
  have := h.isProbabilityMeasure
  let X : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => B b ω - B a ω
  have hX : HasGaussianLaw X P := h.hasGaussianLaw_increment ha hb
  have hneg : HasGaussianLaw (fun ω => -X ω) P :=
    (show HasGaussianLaw (E := Fin d → Fin d → ℝ) (fun ω => -X ω) P from
      hX.map_of_measurable (-ContinuousLinearMap.id ℝ (Fin d → Fin d → ℝ)) (by fun_prop))
  apply Gaussian.identDistrib_of_hasCov hneg hX (T := covTensor P X)
  · refine ⟨fun i j => ?_, ?_⟩
    · change MemLp (-fun ω => X ω i j) 2 P ∧ (∫ ω, -(X ω i j) ∂P) = 0
      exact ⟨(h.memLp_increment ha hb i j ENNReal.ofNat_ne_top).neg,
        by rw [integral_neg, h.integral_increment ha hb, neg_zero]⟩
    · funext i j k l
      simp only [covTensor, Matrix.neg_apply, neg_mul_neg]
  · exact ⟨fun i j => ⟨h.memLp_increment ha hb i j ENNReal.ofNat_ne_top, h.integral_increment ha hb i j⟩, rfl⟩

end IsEulerDriver
end MatrixChaos
