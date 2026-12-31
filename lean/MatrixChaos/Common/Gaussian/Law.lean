module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Gaussian laws of finite real matrices

Flatten the matrix entries to use Mathlib's finite-dimensional Gaussian measures. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal

namespace MatrixChaos.Gaussian

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-- A symmetric positive semidefinite four-tensor, indexed by pairs of matrix entries. -/
@[expose] def IsCovTensor (T : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  (∀ i j k l, T i j k l = T k l i j) ∧
    ∀ M : Matrix (Fin d) (Fin d) ℝ, 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * T i j k l

private def matrixCoords : Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] (Fin d × Fin d → ℝ) where
  toFun M p := M p.1 p.2
  invFun x := Matrix.of fun i j => x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun p => continuous_id.matrix_elem p.1 p.2
  continuous_invFun := continuous_matrix fun i j => continuous_apply (i, j)

private noncomputable def gaussianCoords :
    Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
  matrixCoords.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).symm

private def tensorMatrix (T : Fin d → Fin d → Fin d → Fin d → ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun p q => T p.1 p.2 q.1 q.2

private theorem tensorMatrix_posSemidef {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hT : IsCovTensor T) : (tensorMatrix T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext ⟨i, j⟩ ⟨k, l⟩
    change star (T k l i j) = T i j k l
    rw [star_trivial, hT.1]
  · simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type,
      tensorMatrix, of_apply]
    have heq : ∀ i j k l,
        x (i, j) * (T i j k l * x (k, l)) =
          matrixCoords.symm x i j * matrixCoords.symm x k l * T i j k l := by
      intro i j k l
      change x (i, j) * (T i j k l * x (k, l)) = x (i, j) * x (k, l) * T i j k l
      ring
    simp_rw [heq]
    exact hT.2 (matrixCoords.symm x)

/-- The centred multivariate Gaussian on matrices with covariance specified by a
symmetric positive semidefinite tensor. -/
noncomputable def gaussianMatrix (T : Fin d → Fin d → Fin d → Fin d → ℝ) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (multivariateGaussian 0 (tensorMatrix T)).map gaussianCoords.symm

private theorem isGaussian_gaussianMatrix (T : Fin d → Fin d → Fin d → Fin d → ℝ) :
    IsGaussian (gaussianMatrix T) := by
  unfold gaussianMatrix
  exact isGaussian_map_of_measurable (L := gaussianCoords.symm.toContinuousLinearMap)
    gaussianCoords.symm.continuous.measurable

/-- The Gaussian measure on matrices has total mass one. -/
instance instIsProbabilityMeasureGaussianMatrix (T : Fin d → Fin d → Fin d → Fin d → ℝ) :
    IsProbabilityMeasure (gaussianMatrix T) := by
  let := isGaussian_gaussianMatrix T
  exact IsGaussian.toIsProbabilityMeasure _

/-- The identity on the matrix space has Gaussian law under its Gaussian measure. -/
theorem hasGaussianLaw_gaussianMatrix {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (_hT : IsCovTensor T) : HasGaussianLaw id (gaussianMatrix T) := by
  let := isGaussian_gaussianMatrix T
  exact IsGaussian.hasGaussianLaw_id

/-- The centred matrix Gaussian realizes the prescribed covariance. -/
theorem hasCov_gaussianMatrix {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hT : IsCovTensor T) : HasCov (gaussianMatrix T) id T := by
  let μ := multivariateGaussian 0 (tensorMatrix T)
  have he (p : Fin d × Fin d) : HasGaussianLaw (fun x : EuclideanSpace ℝ _ => x p) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (EuclideanSpace.proj p)
  have hm (p : Fin d × Fin d) : ∫ x : EuclideanSpace ℝ _, x p ∂μ = 0 := by
    change ∫ x, EuclideanSpace.proj p (id x) ∂μ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_id]
    simp [μ]
  have hmap : Measurable (gaussianCoords (d := d)).symm :=
    gaussianCoords.symm.continuous.measurable
  constructor
  · intro i j
    have hme : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) :=
      (continuous_id.matrix_elem i j).measurable
    constructor
    · exact (memLp_map_measure_iff hme.aestronglyMeasurable hmap.aemeasurable).2
        (he (i, j)).memLp_two
    · exact (integral_map hmap.aemeasurable hme.aestronglyMeasurable).trans (hm (i, j))
  · funext i j k l
    have hme : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => M i j * M k l) :=
      ((continuous_id.matrix_elem i j).mul (continuous_id.matrix_elem k l)).measurable
    change ∫ M, M i j * M k l ∂(μ.map gaussianCoords.symm) = _
    rw [integral_map hmap.aemeasurable hme.aestronglyMeasurable]
    change (∫ x, x (i, j) * x (k, l) ∂μ) = T i j k l
    have hc := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ _))
      (tensorMatrix_posSemidef hT) (i, j) (k, l)
    rw [covariance_eq_sub (he (i, j)).memLp_two (he (k, l)).memLp_two,
      hm (i, j), hm (k, l), mul_zero, sub_zero] at hc
    exact hc

private theorem identDistrib_euclidean_of_cov [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : Type*} [Fintype ι] {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hXm : ∀ i, ∫ ω, X ω i ∂P = 0) (hYm : ∀ i, ∫ ω, Y ω i ∂P' = 0)
    (hcov : ∀ i j, ∫ ω, X ω i * X ω j ∂P = ∫ ω, Y ω i * Y ω j ∂P') :
    IdentDistrib X Y P P' := by
  refine ⟨hX.aemeasurable, hY.aemeasurable, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have coordX (i : ι) : MemLp (fun ω => X ω i) 2 P := (hX.map_fun (EuclideanSpace.proj i)).memLp_two
  have coordY (i : ι) : MemLp (fun ω => Y ω i) 2 P' := (hY.map_fun (EuclideanSpace.proj i)).memLp_two
  have meanX : ∫ ω, ∑ i, t i * X ω i ∂P = 0 := by
    rw [integral_finsetSum _ (fun i _ => (coordX i).integrable (by norm_num) |>.const_mul _)]
    simp only [integral_const_mul, hXm, mul_zero, Finset.sum_const_zero]
  have meanY : ∫ ω, ∑ i, t i * Y ω i ∂P' = 0 := by
    rw [integral_finsetSum _ (fun i _ => (coordY i).integrable (by norm_num) |>.const_mul _)]
    simp only [integral_const_mul, hYm, mul_zero, Finset.sum_const_zero]
  have entry_cov (i j : ι) :
      cov[fun ω => X ω i, fun ω => X ω j; P] =
        cov[fun ω => Y ω i, fun ω => Y ω j; P'] := by
    rw [covariance_eq_sub (coordX i) (coordX j), covariance_eq_sub (coordY i) (coordY j)]
    change (∫ ω, X ω i * X ω j ∂P) - _ = (∫ ω, Y ω i * Y ω j ∂P') - _
    rw [hcov, hXm, hYm, zero_mul, zero_mul]
  have hm : Measurable (fun x : EuclideanSpace ℝ ι => ∑ j, t j * x j) := by fun_prop
  have varX : AEMeasurable (fun ω => ∑ i, t i * X ω i) P := hm.comp_aemeasurable hX.aemeasurable
  have varY : AEMeasurable (fun ω => ∑ i, t i * Y ω i) P' := hm.comp_aemeasurable hY.aemeasurable
  rw [hX.charFun_map_eq t, hY.charFun_map_eq t]
  simp only [PiLp.inner_apply, Real.inner_apply, meanX, meanY]
  rw [← covariance_self varX, ← covariance_self varY,
    covariance_fun_sum_fun_sum (fun i => (coordX i).const_mul _) (fun i => (coordX i).const_mul _),
    covariance_fun_sum_fun_sum (fun i => (coordY i).const_mul _) (fun i => (coordY i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, entry_cov]

/-- A centred Gaussian matrix has law determined by its entry covariances. -/
theorem identDistrib_of_hasCov [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Matrix (Fin d) (Fin d) ℝ} {Y : Ω' → Matrix (Fin d) (Fin d) ℝ}
    {T : Fin d → Fin d → Fin d → Fin d → ℝ} (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hXc : HasCov P X T) (hYc : HasCov P' Y T) : IdentDistrib X Y P P' := by
  have h := identDistrib_euclidean_of_cov
    (hX.map_of_measurable gaussianCoords.toContinuousLinearMap gaussianCoords.continuous.measurable)
    (hY.map_of_measurable gaussianCoords.toContinuousLinearMap gaussianCoords.continuous.measurable)
    (fun p => (hXc.1 p.1 p.2).2) (fun p => (hYc.1 p.1 p.2).2)
    (fun p q => congrFun (congrFun (congrFun (congrFun (hXc.2.trans hYc.2.symm) p.1) p.2) q.1) q.2)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h.comp gaussianCoords.symm.continuous.measurable

private def familyCoords {ι : Type*} :
    (ι → Matrix (Fin d) (Fin d) ℝ) ≃L[ℝ] (ι × (Fin d × Fin d) → ℝ) where
  toFun M p := M p.1 p.2.1 p.2.2
  invFun x i := Matrix.of fun a b => x (i, a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun p =>
    (continuous_apply p.1).matrix_elem p.2.1 p.2.2
  continuous_invFun := continuous_pi fun i =>
    continuous_matrix fun a b => continuous_apply (i, a, b)

/-- Jointly Gaussian centred finite matrix families have equal laws when their cross
covariances agree. -/
theorem identDistrib_pi_of_cov [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : Type*}
    [Fintype ι] {X : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Y : ι → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (hY : HasGaussianLaw (fun ω i => Y i ω) P')
    (hXm : ∀ i a b, ∫ ω, X i ω a b ∂P = 0) (hYm : ∀ i a b, ∫ ω, Y i ω a b ∂P' = 0)
    (hcov : ∀ i j a b a' b', ∫ ω, X i ω a b * X j ω a' b' ∂P =
      ∫ ω, Y i ω a b * Y j ω a' b' ∂P') :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P P' := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (ι → Matrix (Fin d) (Fin d) ℝ) :=
    Pi.borelSpace (X := fun _ : ι => Matrix (Fin d) (Fin d) ℝ)
  let e := (familyCoords (d := d) (ι := ι)).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).symm
  have h := identDistrib_euclidean_of_cov
    (hX.map_of_measurable e.toContinuousLinearMap e.continuous.measurable)
    (hY.map_of_measurable e.toContinuousLinearMap e.continuous.measurable)
    (fun p => hXm p.1 p.2.1 p.2.2) (fun p => hYm p.1 p.2.1 p.2.2)
    (fun p q => hcov p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h.comp e.symm.continuous.measurable

/-- Jointly Gaussian centred matrices with zero cross covariances are independent. -/
theorem indepFun_of_cross_cov_eq_zero [IsProbabilityMeasure P]
    {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (hX : ∀ a b, ∫ ω, X ω a b ∂P = 0)
    (hY : ∀ a b, ∫ ω, Y ω a b ∂P = 0)
    (hXY : ∀ a b a' b', ∫ ω, X ω a b * Y ω a' b' ∂P = 0) :
    IndepFun X Y P := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let e := (matrixCoords (d := d)).prodCongr (matrixCoords (d := d))
  have hflat : HasGaussianLaw (fun ω => (matrixCoords (X ω), matrixCoords (Y ω))) P :=
    h.map_of_measurable e.toContinuousLinearMap e.continuous.measurable
  have hi := hflat.indepFun_of_covariance_eval fun p q => by
    have hp : MemLp (fun ω => matrixCoords (X ω) p) 2 P := (hflat.fst.eval p).memLp_two
    have hq : MemLp (fun ω => matrixCoords (Y ω) q) 2 P := (hflat.snd.eval q).memLp_two
    rw [covariance_eq_sub hp hq]
    change (∫ ω, X ω p.1 p.2 * Y ω q.1 q.2 ∂P) -
      (∫ ω, X ω p.1 p.2 ∂P) * (∫ ω, Y ω q.1 q.2 ∂P) = 0
    rw [hXY, hX, hY, mul_zero, sub_zero]
  have hh := hi.comp (φ := matrixCoords.symm) (ψ := matrixCoords.symm)
    matrixCoords.symm.continuous.measurable matrixCoords.symm.continuous.measurable
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hh

private theorem norm_gaussianCoords (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖gaussianCoords M‖ = frobNorm M := by
  rw [EuclideanSpace.norm_eq, frobNorm, frob, Matrix.trace]
  congr 1
  simp only [Fintype.sum_prod_type, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _

/-- The exponential of any real multiple of a Gaussian matrix's Frobenius norm is integrable. -/
theorem _root_.ProbabilityTheory.HasGaussianLaw.integrable_exp_frobNorm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : HasGaussianLaw X P) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * frobNorm (X ω))) P := by
  let Z := gaussianCoords ∘ X
  have hZ : HasGaussianLaw Z P :=
    hX.map_of_measurable gaussianCoords.toContinuousLinearMap gaussianCoords.continuous.measurable
  let := hZ.isGaussian_map
  obtain ⟨C, hC, hFernique⟩ := IsGaussian.exists_integrable_exp_sq (P.map Z)
  have hsq := hFernique.comp_aemeasurable hZ.aemeasurable
  let a := c / (2 * C)
  have ha : 2 * C * a = c := mul_div_cancel₀ _ (by positivity)
  simp_rw [← norm_gaussianCoords]
  refine (hsq.const_mul (Real.exp (C * a ^ 2))).mono'
    ((show Measurable (fun z : EuclideanSpace ℝ (Fin d × Fin d) =>
      Real.exp (c * ‖z‖)) by fun_prop).aestronglyMeasurable.comp_aemeasurable hZ.aemeasurable) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (c * ‖Z ω‖) ≤ Real.exp (C * a ^ 2) * Real.exp (C * ‖Z ω‖ ^ 2)
  rw [← Real.exp_add, Real.exp_le_exp]
  apply sub_nonneg.mp
  calc
    C * a ^ 2 + C * ‖Z ω‖ ^ 2 - c * ‖Z ω‖ = C * (‖Z ω‖ - a) ^ 2 := by
      rw [← ha]
      ring
    _ ≥ 0 := mul_nonneg hC.le (sq_nonneg _)

end MatrixChaos.Gaussian
