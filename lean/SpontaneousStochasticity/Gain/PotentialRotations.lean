module

public import SpontaneousStochasticity.Gain.ShellRotations
public import SpontaneousStochasticity.Gain.RotationKernels
import SpontaneousStochasticity.Gain.StationaryEquation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Signed coordinate changes on the closed potential space -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A signed coordinate change pulls back the sample and rotates the values. -/
noncomputable def comparisonRotateL2 (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    ComparisonL2 P →L[ℝ] ComparisonL2 P :=
  ((matToHilbertOperator d R).compLpL (p := 2) (μ := P.toMeasure)).comp
    (Lp.compMeasurePreservingₗᵢ (p := 2) ℝ (comparisonRotateSample R hR)
      (comparisonRotateSample_measurePreserving hP R hR)).toContinuousLinearMap

theorem comparisonRotateL2_ae (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) (F : ComparisonL2 P) :
    ((comparisonRotateL2 hP R hR F : ComparisonL2 P) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] fun ω => matToHilbertOperator d R (F (comparisonRotateSample R hR ω)) := by
  let S := comparisonRotateSample R hR
  let hS := comparisonRotateSample_measurePreserving hP R hR
  let G := Lp.compMeasurePreserving S hS F
  unfold comparisonRotateL2
  exact ((matToHilbertOperator d R).coeFn_compLp' G).trans
    ((Lp.coeFn_compMeasurePreserving F hS).mono fun ω h => congrArg _ h)

theorem comparison_hilbert_rotation_product (R A : Mat d) (x : HilbertVec d) :
    matToHilbertOperator d R (matToHilbertOperator d A x) =
      matToHilbertOperator d (R * A) x := by
  simp only [matToHilbertOperator_apply, HilbertVec.applyMat_apply, HilbertVec.toVec_ofVec,
    matVecMul_mul]

theorem comparison_hilbert_rotation_one (x : HilbertVec d) :
    matToHilbertOperator d 1 x = x := by
  simp only [matToHilbertOperator_apply, HilbertVec.applyMat_apply,
    matVecMul_one_signedPerm, HilbertVec.ofVec_toVec]

theorem comparison_hilbert_rotation_inner (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (x y : HilbertVec d) :
    ⟪matToHilbertOperator d R x, matToHilbertOperator d R y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hRt : R.transpose * R = 1 := hR.transpose_mul_self
  rw [comparison_matrix_inner_transpose, comparison_hilbert_rotation_product, hRt,
    comparison_hilbert_rotation_one]

theorem comparisonRotateL2_inner (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) (F G : ComparisonL2 P) :
    ⟪comparisonRotateL2 hP R hR F, comparisonRotateL2 hP R hR G⟫_ℝ = ⟪F, G⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  let S := comparisonRotateSample R hR
  let hS := comparisonRotateSample_measurePreserving hP R hR
  calc
    _ = ∫ ω, ⟪F (S ω), G (S ω)⟫_ℝ ∂P.toMeasure := by
      apply integral_congr_ae
      filter_upwards [comparisonRotateL2_ae hP R hR F, comparisonRotateL2_ae hP R hR G]
        with ω hF hG
      change ⟪comparisonRotateL2 hP R hR F ω, comparisonRotateL2 hP R hR G ω⟫_ℝ = _
      rw [hF, hG, comparison_hilbert_rotation_inner R hR]
    _ = _ := hS.integral_comp' (fun ω : ShellSequence d => ⟪F ω, G ω⟫_ℝ)

theorem comparisonRotateL2_inverse (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) (F : ComparisonL2 P) :
    comparisonRotateL2 hP R hR (comparisonRotateL2 hP R.transpose hR.transpose F) = F := by
  apply Lp.ext
  let S := comparisonRotateSample R hR
  let hS := comparisonRotateSample_measurePreserving hP R hR
  filter_upwards [comparisonRotateL2_ae hP R hR (comparisonRotateL2 hP R.transpose hR.transpose F),
    hS.quasiMeasurePreserving.ae (comparisonRotateL2_ae hP R.transpose hR.transpose F)]
    with ω h₁ h₂
  rw [h₁]
  have h₂' := h₂
  change comparisonRotateL2 hP R.transpose hR.transpose F (comparisonRotateSample R hR ω) = _ at h₂'
  have hRt : R * R.transpose = 1 := hR.mul_transpose_self
  rw [h₂', comparison_hilbert_rotation_product, hRt,
    comparison_hilbert_rotation_one, ← comparisonRotateSample_symm_apply R hR]
  rw [MeasurableEquiv.symm_apply_apply]

/-- Rotating a stationary potential field preserves membership in the
closed potential space by acting on its smooth generators. -/
theorem comparisonRotateL2_mem_potential (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) {F : ComparisonL2 P}
    (hF : F ∈ comparisonPot P) :
    comparisonRotateL2 hP R hR F ∈ comparisonPot P := by
  let L := comparisonRotateL2 hP R hR
  let Q := (comparisonPot P).comap L
  let H := signedPermutationHomeomorph R.transpose hR.transpose
  let S := comparisonRotateSample R hR
  let hS := comparisonRotateSample_measurePreserving hP R hR
  have hle : (comparisonPot P).toSubmodule ≤ Q.toSubmodule := by
    apply Submodule.topologicalClosure_minimal _ _ Q.isClosed
    apply Submodule.span_le.2
    rintro u ⟨g, ψ, B, hg, hB, hψ, hc, hu⟩
    change L u ∈ comparisonPot P
    apply Submodule.le_topologicalClosure (Submodule.span ℝ _)
    apply Submodule.subset_span
    have hψ' : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ matVecMul R.transpose) :=
      hψ.comp (Algsuperdiff.Frozen.Assumptions.ShellField.matVecContinuousLinearMap R.transpose).contDiff
    have hc' : HasCompactSupport (ψ ∘ matVecMul R.transpose) := hc.comp_homeomorph H
    refine ⟨g ∘ S, ψ ∘ matVecMul R.transpose, B, hg.comp hS.measurable,
      fun ω => hB (S ω), hψ', hc', ?_⟩
    filter_upwards [comparisonRotateL2_ae hP R hR u, hS.quasiMeasurePreserving.ae hu]
      with ω h₁ h₂
    change L u ω = _
    have h₂' : u (S ω) = Grad.shellSmoothedGradient g ψ (S ω) := h₂
    rw [show L u ω = _ from h₁, h₂']
    have hh := comparison_rotate_smoothedGradient R.transpose hR.transpose S
      (comparisonRotateSample_translate R hR) hg hB hψ hc ω
    simpa only [Matrix.transpose_transpose] using hh
  exact hle hF

theorem comparisonRotateL2_preserves_projection_zero (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) (J : ComparisonL2 P)
    (hJ : (comparisonPot P).orthogonalProjectionOnto J = 0) :
    (comparisonPot P).orthogonalProjectionOnto (comparisonRotateL2 hP R hR J) = 0 := by
  apply ext_inner_right ℝ
  intro V
  rw [(comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right, inner_zero_left]
  let V' : comparisonPot P :=
    ⟨comparisonRotateL2 hP R.transpose hR.transpose V,
      comparisonRotateL2_mem_potential hP R.transpose hR.transpose V.property⟩
  have he : comparisonRotateL2 hP R hR (V' : ComparisonL2 P) = V :=
    comparisonRotateL2_inverse hP R hR V
  rw [← he, comparisonRotateL2_inner,
    ← (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right V', hJ, inner_zero_left]

end SpontaneousStochasticity.Gain
