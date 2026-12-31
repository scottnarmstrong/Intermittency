module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Independence.Basic
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Tensor.Gaussian.LinearImage
import MatrixChaos.Tensor.Gaussian.SecondMoments

/-! Proof of `MatrixChaos.exists_indep_gaussian_pair_sym` (non-vacuity of Proposition 5.2): the
trace-free symmetric parts of the two coordinates under a product of two Gaussian matrix laws with
covariance `𝖢(κ₀ σ_S², 0)`; under that law `S_M = M` almost surely. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- With `σ_Ω² = 0` the matrix is symmetric almost surely, hence equal to its part `S_G`. -/
private theorem symTracelessPart_ae_eq_self_of_hasCov (hd : 2 ≤ d) {σ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} (hcov : HasCov P G (isoTensor d σ 0)) :
    ∀ᵐ ω ∂P, symTracelessPart (G ω) = G ω := by
  have hsymm : ∀ a b : Fin d, ∀ᵐ ω ∂P, G ω b a = G ω a b := fun a b => by
    have h2 := Tensor.integrable_entry_mul_of_hasCov hcov
    have hsq : (fun ω => (G ω b a - G ω a b) ^ 2) = fun ω =>
        G ω b a * G ω b a - G ω b a * G ω a b - (G ω a b * G ω b a - G ω a b * G ω a b) := by
      funext ω
      ring
    have hI : Integrable (fun ω => (G ω b a - G ω a b) ^ 2) P := by
      rw [hsq]
      exact ((h2 b a b a).sub' (h2 b a a b)).sub' ((h2 a b b a).sub' (h2 a b a b))
    have h0 : ∫ ω, (G ω b a - G ω a b) ^ 2 ∂P = 0 := by
      rw [hsq, integral_sub ((h2 b a b a).sub' (h2 b a a b)) ((h2 a b b a).sub' (h2 a b a b)),
        integral_sub (h2 b a b a) (h2 b a a b), integral_sub (h2 a b b a) (h2 a b a b)]
      simp only [Tensor.integral_entry_mul_of_hasCov hcov, isoTensor, lambdaOmega, mul_zero,
        zero_div, add_zero, sub_zero, eq_comm]
      ring
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI).1 h0] with ω hω
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  filter_upwards [Tensor.trace_ae_eq_zero_of_hasCov_isoTensor hd hcov,
    ae_all_iff.2 fun a => ae_all_iff.2 (hsymm a)] with ω htr hs
  ext a b
  simp only [symTracelessPart, htr, zero_div, zero_smul, sub_zero, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hs a b]
  ring

theorem exists_indep_gaussian_pair_sym (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2)
    (hκ₀ : 0 < κ₀) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ HasGaussianLaw X₀ P ∧ HasGaussianLaw X₁ P ∧
      HasCov P X₀ (κ₀ • isoTensor d σS2 0) ∧ HasCov P X₁ (κ₀ • isoTensor d σS2 0) ∧
      IndepFun X₀ X₁ P ∧ (∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0) ∧
      (∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) := by
  have hσ : 0 ≤ κ₀ * σS2 := (mul_pos hκ₀ hS).le
  have hsmul : κ₀ • isoTensor d σS2 0 = isoTensor d (κ₀ * σS2) 0 := by
    funext i j k l
    simp only [Pi.smul_apply, smul_eq_mul, isoTensor, lambdaS, lambdaOmega]
    ring
  have hT := Gaussian.isCovTensor_isoTensor hd hσ (le_refl (0 : ℝ))
  set μ := Gaussian.gaussianMatrix (isoTensor d (κ₀ * σS2) 0) with hμ
  have hG : HasGaussianLaw (fun M => M) μ := Gaussian.hasGaussianLaw_gaussianMatrix hT
  have hcov : HasCov μ (fun M => M) (isoTensor d (κ₀ * σS2) 0) := Gaussian.hasCov_gaussianMatrix hT
  have hae := symTracelessPart_ae_eq_self_of_hasCov hd hcov
  have hmeas : Measurable (symTracelessPart (d := d)) :=
    (Tensor.symTracelessPartLinear (d := d)).continuous_of_finiteDimensional.measurable
  -- the law and covariance of `S_M` along a coordinate with law `μ`
  have key : ∀ φ : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin d) ℝ, MeasurePreserving φ (μ.prod μ) μ →
      HasGaussianLaw (fun ω => symTracelessPart (φ ω)) (μ.prod μ) ∧
        HasCov (μ.prod μ) (fun ω => symTracelessPart (φ ω)) (κ₀ • isoTensor d σS2 0) := by
    intro φ hφ
    have hφG : HasGaussianLaw φ (μ.prod μ) := ⟨hφ.measurable.aemeasurable, by
      rw [hφ.map_eq]
      simpa only [Measure.map_id'] using hG.isGaussian_map⟩
    refine ⟨Tensor.hasGaussianLaw_linearMap_matrix hφG Tensor.symTracelessPartLinear, ?_⟩
    have haeφ : ∀ᵐ ω ∂μ.prod μ, symTracelessPart (φ ω) = φ ω :=
      hφ.quasiMeasurePreserving.ae hae
    have htransfer : ∀ f : Matrix (Fin d) (Fin d) ℝ → ℝ, AEStronglyMeasurable f μ →
        ∫ ω, f (φ ω) ∂μ.prod μ = ∫ M, f M ∂μ := fun f hf => by
      have h := integral_map (f := f) hφ.measurable.aemeasurable (by rwa [hφ.map_eq])
      rw [hφ.map_eq] at h
      exact h.symm
    rw [hsmul]
    refine ⟨fun i j => ?_, ?_⟩
    · have heq : (fun ω => φ ω i j) =ᵐ[μ.prod μ] fun ω => symTracelessPart (φ ω) i j := by
        filter_upwards [haeφ] with ω hω
        rw [hω]
      have hL := (hcov.1 i j).1
      refine ⟨(hL.comp_measurePreserving hφ).ae_eq heq, ?_⟩
      rw [← integral_congr_ae heq, htransfer _ hL.aestronglyMeasurable]
      exact (hcov.1 i j).2
    · funext i j k l
      have heq : (fun ω => φ ω i j * φ ω k l) =ᵐ[μ.prod μ]
          fun ω => symTracelessPart (φ ω) i j * symTracelessPart (φ ω) k l := by
        filter_upwards [haeφ] with ω hω
        rw [hω]
      change ∫ ω, symTracelessPart (φ ω) i j * symTracelessPart (φ ω) k l ∂μ.prod μ = _
      rw [← integral_congr_ae heq,
        htransfer _ (Tensor.integrable_entry_mul_of_hasCov hcov i j k l).aestronglyMeasurable]
      exact Tensor.integral_entry_mul_of_hasCov hcov i j k l
  have hparts : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (symTracelessPart M)ᵀ = symTracelessPart M ∧ (symTracelessPart M).trace = 0 := fun M => by
    have h0 : (d : ℝ) ≠ 0 := by positivity
    constructor
    · simp only [symTracelessPart, transpose_sub, transpose_smul, transpose_add,
        transpose_transpose, transpose_one, add_comm]
    · simp only [symTracelessPart, trace_sub, trace_smul, trace_add, trace_transpose, trace_one,
        Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ h0]
      ring
  have h₀ := key Prod.fst measurePreserving_fst
  have h₁ := key Prod.snd measurePreserving_snd
  exact ⟨_, inferInstance, μ.prod μ, fun ω => symTracelessPart ω.1,
    fun ω => symTracelessPart ω.2, inferInstance, h₀.1, h₁.1, h₀.2, h₁.2,
    indepFun_prod hmeas hmeas, fun ω => hparts _, fun ω => hparts _⟩

end MatrixChaos.Provider
