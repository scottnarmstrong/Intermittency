module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Common.SubGaussian.Lemma
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Moments.Variance

/-!
# Moments of sums of independent symmetric vectors

The probabilistic inputs of AZ, Lemma 6.3 (`l.fr.vector`): power and exponential moments of a
nonnegative sub-Gaussian variable, the Cauchy–Schwarz inequality, and, for independent random
vectors, the sub-Gaussian norm of `|∑ Z_k|`, the symmetry of `∑ Z_k` and the additivity of second
moments.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Fresh.Vector

open AnomalousScaling.SubGaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem continuous_euclideanVecNorm {d : ℕ} : Continuous (vecNorm : Vec d → ℝ) :=
  (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).norm

omit [IsProbabilityMeasure μ] in
private theorem integrable_of_lintegral_ofReal_le {f : Ω → ℝ} {B : ℝ} (hf : AEMeasurable f μ)
    (h0 : ∀ ω, 0 ≤ f ω) (hB : 0 ≤ B) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ B := by
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h

section Scalar

variable {S : Ω → ℝ} {b : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Power moments: `E S^n ≤ (2 √n b)^n` if `S ≥ 0` and `‖S‖_{ψ₂} ≤ b`. -/
theorem integral_pow_le_of_psi2Norm (hS : AEMeasurable S μ) (h0 : ∀ ω, 0 ≤ S ω) (hb : 0 ≤ b)
    (h : psi2Norm S μ ≤ ENNReal.ofReal b) {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun ω => S ω ^ n) μ ∧ ∫ ω, S ω ^ n ∂μ ≤ (2 * √n * b) ^ n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  have h1 : eLpNorm' S n μ ≤ ENNReal.ofReal (2 * √n * b) := by
    refine (eLpNorm'_le_psi2Norm hn1).trans ?_
    rw [ENNReal.ofReal_mul (p := 2 * √n) (by positivity)]
    gcongr
  have h2 := ENNReal.rpow_le_rpow h1 hn0.le
  rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_mul, one_div_mul_cancel hn0.ne',
    ENNReal.rpow_one] at h2
  simp only [ENNReal.rpow_natCast] at h2
  rw [← ENNReal.ofReal_pow (by positivity)] at h2
  refine integrable_of_lintegral_ofReal_le (hS.pow_const n) (fun ω => pow_nonneg (h0 ω) n)
    (by positivity) (le_of_eq_of_le (lintegral_congr fun ω => ?_) h2)
  rw [Real.enorm_of_nonneg (h0 ω), ENNReal.ofReal_pow (h0 ω)]

omit [IsProbabilityMeasure μ] in
/-- Exponential moments: `E e^{tS} ≤ 2 e^{t² b² / 2}` if `S ≥ 0` and `‖S‖_{ψ₂} ≤ b`. -/
theorem integral_exp_mul_le_of_psi2Norm (hS : AEMeasurable S μ) (h0 : ∀ ω, 0 ≤ S ω)
    (hb : 0 ≤ b) (h : psi2Norm S μ ≤ ENNReal.ofReal b) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * S ω)) μ ∧
      ∫ ω, Real.exp (t * S ω) ∂μ ≤ 2 * Real.exp (t ^ 2 * b ^ 2 / 2) := by
  refine integrable_of_lintegral_ofReal_le (by fun_prop) (fun _ => (Real.exp_pos _).le)
    (by positivity) (le_of_eq_of_le (lintegral_congr fun ω => ?_)
      (lintegral_exp_mul_norm_le hb h t))
  rw [Real.norm_of_nonneg (h0 ω)]

end Scalar

omit [IsProbabilityMeasure μ] in
/-- The Cauchy–Schwarz inequality for nonnegative variables, from bounds on the second
moments. -/
theorem integrable_mul_and_integral_mul_le {F G : Ω → ℝ} {A B : ℝ} (hF : AEMeasurable F μ)
    (hG : AEMeasurable G μ) (hF0 : ∀ ω, 0 ≤ F ω) (hG0 : ∀ ω, 0 ≤ G ω)
    (hFi : Integrable (fun ω => F ω ^ 2) μ) (hGi : Integrable (fun ω => G ω ^ 2) μ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hFA : ∫ ω, F ω ^ 2 ∂μ ≤ A ^ 2)
    (hGB : ∫ ω, G ω ^ 2 ∂μ ≤ B ^ 2) :
    Integrable (fun ω => F ω * G ω) μ ∧ ∫ ω, F ω * G ω ∂μ ≤ A * B := by
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have mF : MemLp F 2 μ := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hFi
  have mG : MemLp G 2 μ := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).2 hGi
  refine ⟨mF.integrable_mul mG, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall hF0) (.of_forall hG0) (h2 ▸ mF) (h2 ▸ mG)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hA)
  · exact (Real.sqrt_le_sqrt hFA).trans_eq (Real.sqrt_sq hA)
  · exact (Real.sqrt_le_sqrt hGB).trans_eq (Real.sqrt_sq hB)

/-- Second moments of independent centred real variables add. -/
theorem integral_sq_sum_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (hind : iIndepFun X μ)
    (s : Finset ι) (hX : ∀ i, MemLp (X i) 2 μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
  have hsum : ∫ ω, (∑ i ∈ s, X i) ω ∂μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum s fun i _ => (hX i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => h0 i
  have h := IndepFun.variance_sum (μ := μ) (s := s) (X := X) (fun i _ => hX i)
    fun i _ j _ hij => hind.indepFun hij
  rw [variance_of_integral_eq_zero
    (Finset.aemeasurable_sum s fun i _ => (hX i).aemeasurable) hsum] at h
  simp only [Finset.sum_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ =>
    variance_of_integral_eq_zero (hX i).aemeasurable (h0 i)

section Sums

variable {d g : ℕ} {Z : Fin g → Ω → Vec d}

/-- A sum of independent symmetric random vectors is symmetric. -/
theorem identDistrib_sum_neg_of_iIndepFun (hind : iIndepFun Z μ)
    (hsym : ∀ k, IdentDistrib (Z k) (fun ω => -Z k ω) μ μ) (s : Finset (Fin g)) :
    IdentDistrib (fun ω => ∑ k ∈ s, Z k ω) (fun ω => -∑ k ∈ s, Z k ω) μ μ := by
  have hm k : AEMeasurable (Z k) μ := (hsym k).aemeasurable_fst
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, neg_zero]
    exact IdentDistrib.refl aemeasurable_const
  | insert j s hj ih =>
    have hi : IndepFun (fun ω => ∑ k ∈ s, Z k ω) (Z j) μ := by
      have := hind.indepFun_finsetSum_of_notMem₀ hm hj
      rwa [Finset.sum_fn] at this
    have h := (ih.prodMk (hsym j) hi (hi.comp measurable_neg measurable_neg)).comp
      (measurable_fst.add measurable_snd)
    simp only [Finset.sum_insert hj, neg_add]
    simpa only [Function.comp_def, Pi.add_apply, add_comm] using h

/-- AZ, proof of Lemma 6.3: by Hoeffding's inequality for the coordinates,
`‖|∑_{k ∈ s} Z_k|‖_{ψ₂} ≤ 7 d ε`. -/
theorem psi2Norm_vecNorm_sum_le (hind : iIndepFun Z μ)
    (hsym : ∀ k, IdentDistrib (Z k) (fun ω => -Z k ω) μ μ) {ε : Fin g → ℝ}
    (hε : ∀ k, 0 ≤ ε k)
    (hψ : ∀ k, psi2Norm (fun ω => vecNorm (Z k ω)) μ ≤ ENNReal.ofReal (ε k))
    (s : Finset (Fin g)) :
    psi2Norm (fun ω => vecNorm (∑ k ∈ s, Z k ω)) μ
      ≤ ENNReal.ofReal (7 * d * √(∑ k, ε k ^ 2)) := by
  set η := √(∑ k, ε k ^ 2) with hη
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hm k : AEMeasurable (Z k) μ := (hsym k).aemeasurable_fst
  have hmi k (i : Fin d) : AEMeasurable (fun ω => Z k ω i) μ :=
    (measurable_pi_apply i).comp_aemeasurable (hm k)
  have hcoord (i : Fin d) :
      psi2Norm (fun ω => ∑ k ∈ s, Z k ω i) μ ≤ ENNReal.ofReal (7 * η) := by
    have h0 k : ∫ ω, Z k ω i ∂μ = 0 := by
      have h : ∫ ω, Z k ω i ∂μ = ∫ ω, -Z k ω i ∂μ :=
        ((hsym k).comp (measurable_pi_apply i)).integral_eq
      rw [integral_neg] at h
      linarith
    have hle k : psi2Norm (fun ω => Z k ω i) μ ≤ ENNReal.ofReal (ε k) := by
      refine (psi2Norm_mono_ae (.of_forall fun ω => ?_)).trans (hψ k)
      rw [Real.norm_of_nonneg (vecNorm_nonneg _)]
      exact PiLp.norm_apply_le (WithLp.toLp 2 (Z k ω)) i
    have h := psi2Norm_sum_sq_le_of_iIndepFun
      (hind.comp (fun _ x => x i) fun _ => measurable_pi_apply i) s (fun k _ => hmi k i)
      fun k _ => h0 k
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans ?_)
    have hsum : ∑ k ∈ s, psi2Norm (fun ω => Z k ω i) μ ^ 2 ≤ ENNReal.ofReal (η ^ 2) := by
      rw [hη, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
      refine (Finset.sum_le_sum fun k _ => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
      rw [ENNReal.ofReal_pow (hε k)]
      exact pow_le_pow_left' (hle k) 2
    refine (mul_le_mul_right hsum _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 48,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg η])
  have hdom : ∀ ω, ‖vecNorm (∑ k ∈ s, Z k ω)‖ ≤ ‖∑ i, ‖∑ k ∈ s, Z k ω i‖‖ := fun ω => by
    rw [Real.norm_of_nonneg (vecNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine (pow_le_pow_iff_left₀ (vecNorm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 ?_
    refine le_of_eq_of_le ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)
    rw [vecNorm_sq_eq_vecNormSq]
    simp only [vecNormSq, vecDot, Finset.sum_apply, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
  refine (psi2Norm_mono_ae (.of_forall hdom)).trans ?_
  refine (psi2Norm_sum_le Finset.univ fun i _ =>
    (Finset.aemeasurable_fun_sum s fun k _ => hmi k i).norm.aestronglyMeasurable).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (7 * η)) fun i _ =>
    (psi2Norm_norm _).trans_le (hcoord i)).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  congr 1
  ring

end Sums

end AnomalousScaling.Fresh.Vector
