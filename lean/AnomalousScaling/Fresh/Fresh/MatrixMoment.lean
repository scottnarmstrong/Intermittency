module

public import AnomalousScaling.Fresh.Shell.Displays
public import AnomalousScaling.Frozen.Defs.freshC
public import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Fresh.Fresh.ProjectedMoments
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Fresh.Shell.Average
import Homogenization.Book.Ch05.Theorems.Section54.GoodScale.ScalarBounds
import Mathlib.Data.Fintype.EquivFin

/-!
# Fresh matrix moments from shell moments

Reindex the fresh shells by `Fin g` to apply Lemma 6.3, and restore the
length of the test vector by homogeneity.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

open scoped Matrix.Norms.L2Operator in
private theorem matrixOperatorNorm_matTranspose {d : ℕ} (A : Mat d) :
    matrixOperatorNorm (matTranspose A) = matrixOperatorNorm A := by
  rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm]
  have h : matTranspose A = A.conjTranspose := by
    ext i j
    simp [matTranspose, Matrix.conjTranspose_apply]
  rw [h, Matrix.l2_opNorm_conjTranspose]

private theorem freshMoment_homogeneous {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Mat d} {p q H : ℝ} (hp : 0 < p)
    (h : ∀ ζ : Vec d, vecNorm ζ = 1 →
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + T ω)) ζ) ^ p ∂μ) - q| ≤ H) (ζ : Vec d) :
    |(∫ ω, vecNorm (matVecMul (matTranspose (1 + T ω)) ζ) ^ p ∂μ) - q * vecNorm ζ ^ p| ≤
      H * vecNorm ζ ^ p := by
  by_cases hz : vecNorm ζ = 0
  · have hζ₂ : vecNormSq ζ = 0 := by rw [← vecNorm_sq_eq_vecNormSq, hz, zero_pow two_ne_zero]
    have hζ : ζ = 0 := vecNormSq_eq_zero_iff.1 hζ₂
    rw [hz, hζ]
    simp [matVecMul_zero, vecNorm, Real.zero_rpow hp.ne']
  · have hzpos : 0 < vecNorm ζ := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hz)
    let u : Vec d := (vecNorm ζ)⁻¹ • ζ
    have hu : vecNorm u = 1 := by
      dsimp [u]
      rw [Book.Ch05.Section54.GoodScale.vecNorm_smul, abs_of_pos (inv_pos.mpr hzpos), inv_mul_cancel₀ hz]
    have hu' : vecNorm ζ • u = ζ := smul_inv_smul₀ hz _
    have hscale (A : Mat d) : vecNorm (matVecMul A ζ) ^ p =
        vecNorm ζ ^ p * vecNorm (matVecMul A u) ^ p := by
      calc
        _ = vecNorm (matVecMul A (vecNorm ζ • u)) ^ p := congrArg (fun v ↦ vecNorm (matVecMul A v) ^ p) hu'.symm
        _ = _ := by
          rw [matVecMul_smul, Book.Ch05.Section54.GoodScale.vecNorm_smul, abs_of_pos hzpos,
            Real.mul_rpow hzpos.le (vecNorm_nonneg _)]
    simp_rw [hscale, integral_const_mul]
    rw [mul_comm q, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hzpos.le _), mul_comm H]
    exact mul_le_mul_of_nonneg_left (h u hu) (Real.rpow_nonneg hzpos.le _)

/-- Part (c) with the Taylor and covariance errors prior to substituting
their bounds in the admissible range. -/
theorem exists_abs_freshMatrix_moment_sub_exp_le_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ)
      (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D)
      {p b τ e : ℝ}, 1 ≤ p → 0 ≤ b → 0 ≤ e →
      (∀ k ∈ Finset.Ioc (l - (g : ℤ)) l,
        psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
          (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
          ENNReal.ofReal (sigmaBar M (l - g) * b)) →
      p ^ 2 * (g * b ^ 2) ≤ 1 → growthExponent d p * τ ≤ 1 →
      (∀ i j m n : Fin d, |(∫ ω, freshMatrix M x l g D hD ω i j *
        freshMatrix M x l g D hD ω m n ∂M.P.toMeasure) - τ * freshC d i j m n| ≤ e) →
      ∀ ζ : Vec d,
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + freshMatrix M x l g D hD ω)) ζ) ^ p ∂M.P.toMeasure) -
        Real.exp (growthExponent d p * τ) * vecNorm ζ ^ p| ≤
        (C * (p ^ 2 * Real.sqrt (g * b ^ 2) ^ 3 + p ^ 4 * (g * b ^ 4)) +
          Real.exp 4 * (p ^ 2 * (d : ℝ) ^ 4 * e)) * vecNorm ζ ^ p := by
  obtain ⟨C, hC, hmoment⟩ := exists_abs_integral_projectedSum_rpow_sub_exp_le_of_one_le d hd
  refine ⟨C, hC, fun M x l g D hD p b τ e hp hb he hψ hsmall hτ hcov ↦
    freshMoment_homogeneous (show 0 < p by linarith only [hp]) (fun ζ hζ ↦ ?_)⟩
  let S := Finset.Ioc (l - (g : ℤ)) l
  let μ := M.P.toMeasure
  let σ := sigmaBar M (l - g)
  have hσ : 0 < σ := (Annealed.sigmaBar M (l - g)).2
  let U := cube_isDomain x l
  let A (k : ℤ) (ω : ℤ → ShellField d) : Mat d :=
    volumeAverageMat D (oneShellMatrix U (ω k))
  have hA (k : ℤ) : Measurable (A k) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_average_oneShellMatrix U hD.1 hD.2.1 hD.2.2 i j).comp (measurable_pi_apply k)
  let T := freshMatrix M x l g D hD
  have hsplit : ∀ᵐ ω ∂μ, T ω = σ⁻¹ •
      ∑ k ∈ S, volumeAverageMat D (oneShellMatrix U (ω k)) :=
    (freshMatrix_eq_sum_oneShellMatrix M).mono fun ω hω ↦ hω x l g D hD
  have hcard : S.card = g := by dsimp [S]; rw [Int.card_Ioc, sub_sub_cancel, Int.toNat_natCast]
  let eS : Fin g ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let k (i : Fin g) : ℤ := eS i
  have hk : Function.Injective k := Subtype.val_injective.comp eS.injective
  let f (B : Fin d → Fin d → ℝ) := σ⁻¹ • matVecMul (matTranspose B) ζ
  have hf : Measurable f := by
    refine Measurable.of_eval fun j ↦ ?_
    have hev (i : Fin d) : Measurable (fun B : Fin d → Fin d → ℝ ↦ B i j * ζ i) := by
      have h : Measurable (fun B : Fin d → Fin d → ℝ ↦ B i j) :=
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact h.mul_const _
    have h := (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hev i).const_mul σ⁻¹
    change Measurable (fun B : Fin d → Fin d → ℝ ↦ σ⁻¹ * ∑ i, B i j * ζ i)
    exact h
  let Z (i : Fin g) : (ℤ → ShellField d) → Vec d := f ∘ A (k i)
  have hZ (i : Fin g) : Measurable (Z i) := hf.comp (hA (k i))
  have hind : iIndepFun Z μ := by
    have h := (iIndepFun_average_oneShellMatrix M U hD.1 hD.2.1 hD.2.2).precomp hk
    exact h.comp (fun _ ↦ f) (fun _ ↦ hf)
  have hsym (i : Fin g) : IdentDistrib (Z i) (fun ω ↦ -Z i ω) μ μ := by
    have ha : IdentDistrib (A (k i)) (fun ω a b ↦ -A (k i) ω a b) μ μ :=
      ⟨(hA _).aemeasurable, (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hA _))).neg).aemeasurable,
        (map_neg_average_oneShellMatrix M U hD.1 hD.2.1 hD.2.2 (k i)).symm⟩
    have h : IdentDistrib (Z i) (f ∘ fun ω a b ↦ -A (k i) ω a b) μ μ := ha.comp hf
    have ho (ω : ℤ → ShellField d) : f (fun a b ↦ -A (k i) ω a b) = -Z i ω := by
      ext j
      change σ⁻¹ * (∑ t, (-A (k i) ω t j) * ζ t) = -(σ⁻¹ * ∑ t, A (k i) ω t j * ζ t)
      simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
    have heq : f ∘ (fun ω a b ↦ -A (k i) ω a b) = (fun ω ↦ -Z i ω) := funext ho
    rw [heq] at h
    exact h
  have hzψ (i : Fin g) : psi2Norm (fun ω ↦ vecNorm (Z i ω)) μ ≤ ENNReal.ofReal b := by
    have hdom (ω : ℤ → ShellField d) : vecNorm (Z i ω) ≤ σ⁻¹ * matrixOperatorNorm (A (k i) ω) := by
      change vecNorm (σ⁻¹ • matVecMul (matTranspose (A (k i) ω)) ζ) ≤ _
      rw [Book.Ch05.Section54.GoodScale.vecNorm_smul, abs_of_pos (inv_pos.mpr hσ)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hσ.le)
      simpa only [matrixOperatorNorm_matTranspose, hζ, mul_one] using
        vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (A (k i) ω)) ζ
    have hψ' : psi2Norm (fun ω ↦ vecNorm (Z i ω)) μ ≤
        psi2Norm (fun ω ↦ σ⁻¹ • matrixOperatorNorm (A (k i) ω)) μ := psi2Norm_mono_ae (μ := μ) (.of_forall fun ω ↦
      show ‖vecNorm (Z i ω)‖ ≤ ‖σ⁻¹ • matrixOperatorNorm (A (k i) ω)‖ from by
        rw [Real.norm_of_nonneg (vecNorm_nonneg _), smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) (matrixOperatorNorm_nonneg _))]
        exact hdom ω)
    rw [psi2Norm_const_smul, abs_of_pos (inv_pos.mpr hσ)] at hψ'
    refine hψ'.trans ((mul_le_mul_right (hψ (k i) (eS i).2) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), inv_mul_cancel_left₀ hσ.ne']
  have hvec : ∀ᵐ ω ∂μ, matVecMul (matTranspose (T ω)) ζ = ∑ i, Z i ω := by
    filter_upwards [hsplit] with ω hω
    have hsum : (∑ i, volumeAverageMat D (oneShellMatrix U (ω (k i)))) =
        ∑ r ∈ S, volumeAverageMat D (oneShellMatrix U (ω r)) := by
      refine (Equiv.sum_comp eS (fun r : S ↦ volumeAverageMat D (oneShellMatrix U (ω r)))).trans ?_
      rw [← Finset.attach_eq_univ]
      exact Finset.sum_attach S (fun r : ℤ ↦ volumeAverageMat D (oneShellMatrix U (ω r)))
    rw [hω, ← hsum, matTranspose, Matrix.transpose_smul, smul_matVecMul, Matrix.transpose_sum]
    change σ⁻¹ • (∑ i, (volumeAverageMat D (oneShellMatrix U (ω (k i)))).transpose).mulVec ζ = _
    rw [Matrix.sum_mulVec, Finset.smul_sum]
    rfl
  have hTLp (i j : Fin d) : MemLp (fun ω ↦ T ω i j) 2 μ := by
    have hALp (r : ℤ) (hr : r ∈ S) : MemLp (fun ω ↦ A r ω i j) 2 μ := by
      have hm : Measurable (fun ω ↦ A r ω i j) :=
        (measurable_average_oneShellMatrix U hD.1 hD.2.1 hD.2.2 i j).comp (measurable_pi_apply r)
      refine (memLp_two_and_integral_sq_le_of_psi2Norm hm (mul_nonneg hσ.le hb) ?_).1
      refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans (hψ r hr)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact abs_entry_le_matrixOperatorNorm (A r ω) _ _
    have hai : (fun ω ↦ T ω i j) =ᵐ[μ] (fun ω ↦ σ⁻¹ * ∑ r ∈ S, A r ω i j) := by
      filter_upwards [hsplit] with ω hω
      rw [hω]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, A]
    exact (memLp_congr_ae hai).2 ((memLp_finsetSum S hALp).const_mul _)
  have hc (i j : Fin d) : |(∫ ω, (∑ k, Z k ω i) * (∑ k, Z k ω j) ∂μ) -
      τ * freshV ζ i j| ≤ (d : ℝ) ^ 2 * e := by
    have h : (∫ ω, (∑ k, Z k ω i) * (∑ k, Z k ω j) ∂μ) =
        ∫ ω, matVecMul (matTranspose (T ω)) ζ i * matVecMul (matTranspose (T ω)) ζ j ∂μ := by
      apply integral_congr_ae
      filter_upwards [hvec] with ω hω
      rw [hω, Finset.sum_apply, Finset.sum_apply]
    rw [h]
    exact abs_projectedCovariance_sub_le hTLp hζ hcov i j
  have hobs : ∀ᵐ ω ∂μ, matVecMul (matTranspose (1 + T ω)) ζ = ζ + ∑ i, Z i ω := by
    filter_upwards [hvec] with ω hω
    rw [← hω]
    simp only [matTranspose, Matrix.transpose_add, Matrix.transpose_one, add_matVecMul,
      show matVecMul (1 : Mat d) ζ = ζ from Matrix.one_mulVec _]
  rw [integral_congr_ae (hobs.mono fun _ h ↦ congrArg (fun v ↦ vecNorm v ^ p) h)]
  refine (hmoment μ hp hζ hb hind hsym hZ hzψ hsmall (by positivity) hτ hc).trans_eq ?_
  ring

theorem exists_abs_freshMatrix_moment_sub_exp_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ)
      (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D)
      {p b τ e : ℝ}, 2 ≤ p → 0 ≤ b → 0 ≤ e →
      (∀ k ∈ Finset.Ioc (l - (g : ℤ)) l,
        psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
          (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
          ENNReal.ofReal (sigmaBar M (l - g) * b)) →
      p ^ 2 * (g * b ^ 2) ≤ 1 → growthExponent d p * τ ≤ 1 →
      (∀ i j m n : Fin d, |(∫ ω, freshMatrix M x l g D hD ω i j *
        freshMatrix M x l g D hD ω m n ∂M.P.toMeasure) - τ * freshC d i j m n| ≤ e) →
      ∀ ζ : Vec d,
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + freshMatrix M x l g D hD ω)) ζ) ^ p ∂M.P.toMeasure) -
        Real.exp (growthExponent d p * τ) * vecNorm ζ ^ p| ≤
        (C * (p ^ 2 * Real.sqrt (g * b ^ 2) ^ 3 + p ^ 4 * (g * b ^ 4)) +
          Real.exp 4 * (p ^ 2 * (d : ℝ) ^ 4 * e)) * vecNorm ζ ^ p := by
  obtain ⟨C, hC, h⟩ := exists_abs_freshMatrix_moment_sub_exp_le_of_one_le d hd
  exact ⟨C, hC, fun M x l g D hD {p b τ e} hp ↦ h M x l g D hD
    (p := p) (b := b) (τ := τ) (e := e) (by linarith)⟩

end AnomalousScaling.Fresh
