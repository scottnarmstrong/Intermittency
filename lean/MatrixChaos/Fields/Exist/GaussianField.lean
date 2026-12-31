module

public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import MatrixChaos.Tensor.Gaussian.SecondMoments
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Gaussian versions of matrix fields

Scalar moments control the coordinate modifications. The trace projection makes
the modified matrices traceless on every path and preserves their laws.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.Fields

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- The Gaussian increment bound for an isonormal process with a bound on squared Hilbert distance. -/
theorem isonormal_increment_bound (hW : IsGaussianProcess W P) (hWm : ∀ h, Measurable (W h))
    (hW0 : ∀ h, ∫ ω, W h ω ∂P = 0)
    (hWc : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ)
    (hWlin : ∀ a h k, W (a • h + k) =ᵐ[P] fun ω => a * W h ω + W k ω)
    {q : ℝ} (hq : 0 < q) (C : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ (h k : H) (r : ℝ≥0), ‖h - k‖ ^ 2 ≤ (C : ℝ) * (r : ℝ) →
      ∫⁻ ω, ‖W h ω - W k ω‖ₑ ^ (2 * q) ∂P ≤ M * (r : ℝ≥0∞) ^ q := by
  let p := 2 * q
  have hp : 0 < p := mul_pos two_pos hq
  let A := ∫⁻ z : ℝ, ‖z‖ₑ ^ p ∂gaussianReal 0 1
  have hA : A ≠ ∞ := by
    let pNN : ℝ≥0 := ⟨p, hp.le⟩
    have hpNN : pNN ≠ 0 := fun h => hp.ne' (congrArg NNReal.toReal h)
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (pNN : ℝ≥0∞)) (by exact_mod_cast hpNN) ENNReal.coe_ne_top
      (memLp_id_gaussianReal (μ := 0) (v := 1) pNN).eLpNorm_lt_top
    exact h.ne
  refine ⟨A.toNNReal * C ^ q, fun h k r hdist => ?_⟩
  have hlaw (u : H) : P.map (W u) = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [(hW.hasGaussianLaw_eval u).map_eq_gaussianReal, hW0,
      variance_of_integral_eq_zero (hWm u).aemeasurable (hW0 u)]
    congr 1
    simp_rw [sq (W u _)]
    rw [hWc, real_inner_self_eq_norm_sq, Real.toNNReal_pow (norm_nonneg _), norm_toNNReal]
  have hsub : (fun ω => W h ω - W k ω) =ᵐ[P] W (h - k) := by
    have hs := hWlin (-1) k h
    rw [neg_one_smul, neg_add_eq_sub] at hs
    exact hs.symm.mono fun ω hω => by
      change -1 * W k ω + W h ω = W (h - k) ω at hω
      change W h ω - W k ω = W (h - k) ω
      rw [← hω]
      ring
  have hmap (a : ℝ≥0) : (gaussianReal 0 1).map ((a : ℝ) * ·) = gaussianReal 0 (a ^ 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  have hnorm : ‖h - k‖₊ ^ 2 ≤ C * r := by
    exact_mod_cast hdist
  have hle : (‖h - k‖ₑ : ℝ≥0∞) ^ (2 * q) ≤ (C : ℝ≥0∞) ^ q * (r : ℝ≥0∞) ^ q := by
    rw [ENNReal.rpow_mul, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    apply ENNReal.rpow_le_rpow _ hq.le
    rw [enorm_eq_nnnorm, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact hnorm
  change (∫⁻ ω, ‖W h ω - W k ω‖ₑ ^ p ∂P) ≤ _
  calc
    _ = ∫⁻ ω, ‖W (h - k) ω‖ₑ ^ p ∂P :=
      lintegral_congr_ae (hsub.mono fun _ hω => congrArg (fun z : ℝ => ‖z‖ₑ ^ p) hω)
    _ = ∫⁻ z, ‖z‖ₑ ^ p ∂gaussianReal 0 (‖h - k‖₊ ^ 2) := by
      rw [← hlaw, lintegral_map (by fun_prop) (hWm _)]
    _ = ‖h - k‖ₑ ^ p * A := by
      rw [← hmap, lintegral_map (by fun_prop) (by fun_prop)]
      simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [lintegral_const_mul _ (by fun_prop)]
      rw [Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      rfl
    _ ≤ _ := by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hA, ENNReal.coe_rpow_of_nonneg _ hq.le]
      rw [mul_comm _ A, mul_assoc]
      exact mul_le_mul_right hle _

variable {d : ℕ} {S : Type*}

/-- Remove the scalar trace component from a matrix. -/
@[expose] noncomputable def fieldTraceProjection (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  A - (A.trace / d) • 1

theorem continuous_fieldTraceProjection :
    Continuous (fieldTraceProjection (d := d)) := by
  apply continuous_matrix
  intro i j
  change Continuous fun A : Matrix (Fin d) (Fin d) ℝ =>
    A i j - (A.trace / d) * (1 : Matrix (Fin d) (Fin d) ℝ) i j
  exact (continuous_id.matrix_elem i j).sub
    (((continuous_finsetSum _ fun i _ =>
      (continuous_id : Continuous (id : Matrix (Fin d) (Fin d) ℝ → _)).matrix_elem i i).div_const
        _).mul continuous_const)

theorem trace_fieldTraceProjection (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    (fieldTraceProjection A).trace = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp [fieldTraceProjection, trace_sub, trace_smul, trace_one, div_mul_cancel₀ _ hd']

/-- The trace projection preserves the centred Gaussian law and covariance of coordinate
modifications of an isonormal matrix process with isotropic covariance. -/
theorem isonormal_matrix_version (hd : 2 ≤ d) (hW : IsGaussianProcess W P)
    (hW0 : ∀ h, ∫ ω, W h ω ∂P = 0)
    (hWc : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ)
    {σS2 σΩ2 : ℝ} {K : S → S → ℝ} (g : S → Fin d → Fin d → H)
    (hK : ∀ s t i j k l, ⟪g s i j, g t k l⟫_ℝ = isoTensor d σS2 σΩ2 i j k l * K s t)
    {Y : S → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ s i j, (fun ω => Y s ω i j) =ᵐ[P] W (g s i j)) :
    IsGaussianProcess (fun s ω => fieldTraceProjection (Y s ω)) P ∧
    (∀ s i j, ∫ ω, fieldTraceProjection (Y s ω) i j ∂P = 0) ∧
    ∀ s t i j k l, ∫ ω, fieldTraceProjection (Y s ω) i j * fieldTraceProjection (Y t ω) k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * K s t := by
  have hgauss : IsGaussianProcess (E := Fin d → Fin d → ℝ) Y P := by
    classical
    refine (hW.of_isGaussianProcess (Y := fun s ω i j => W (g s i j) ω)
      fun s => ?_).congr fun s => ?_
    · let I := Finset.univ.image fun p : Fin d × Fin d => g s p.1 p.2
      let L : (I → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
        ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
          ContinuousLinearMap.proj ⟨g s i j, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
      exact ⟨I, L, fun _ => rfl⟩
    · filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hY s i j] with ω hω
      exact Matrix.ext fun i j => (hω i j).symm
  have hmean (s : S) (i j : Fin d) : ∫ ω, Y s ω i j ∂P = 0 :=
    (integral_congr_ae (hY s i j)).trans (hW0 _)
  have hcov (s t : S) (i j k l : Fin d) :
      ∫ ω, Y s ω i j * Y t ω k l ∂P = isoTensor d σS2 σΩ2 i j k l * K s t :=
    (integral_congr_ae ((hY s i j).mul (hY t k l))).trans ((hWc _ _).trans (hK ..))
  have htrace (s : S) : ∀ᵐ ω ∂P, (Y s ω).trace = 0 := by
    apply Tensor.trace_ae_eq_zero_of_hasCov_isoTensor hd (σS2 := σS2 * K s s) (σΩ2 := σΩ2 * K s s)
    refine ⟨fun i j => ⟨((hW.hasGaussianLaw_eval _).memLp_two).ae_eq (hY s i j).symm,
      hmean s i j⟩, ?_⟩
    funext i j k l
    change (∫ ω, Y s ω i j * Y s ω k l ∂P) = _
    rw [hcov]
    simp only [isoTensor, lambdaS, lambdaOmega, div_eq_mul_inv]
    ring
  have heq (s : S) : (fun ω => fieldTraceProjection (Y s ω)) =ᵐ[P] Y s :=
    (htrace s).mono fun ω hω => by simp [fieldTraceProjection, hω]
  refine ⟨hgauss.congr fun s => (heq s).symm, fun s i j => ?_, fun s t i j k l => ?_⟩
  · rw [integral_congr_ae ((heq s).mono fun ω hω => congrArg (fun M => M i j) hω), hmean]
  · apply (integral_congr_ae ?_).trans (hcov s t i j k l)
    filter_upwards [heq s, heq t] with ω hs ht
    exact congrArg₂ (· * ·) (congrArg (fun M => M i j) hs) (congrArg (fun M => M k l) ht)

end MatrixChaos.Fields
