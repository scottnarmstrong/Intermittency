module

public import SpontaneousStochasticity.Gain.PotentialRotations
public import SpontaneousStochasticity.Gain.ScalarFormula
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Equivariance of the stationary comparison flux -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

theorem comparison_gradient_iff_zero_projection (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (s σ : ℝ) (e : Vec d) (F : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let G := comparisonLoading P e + F
    Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F ↔
      F ∈ comparisonPot P ∧ (comparisonPot P).orthogonalProjectionOnto (s • G + σ • M G) = 0 := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  dsimp only
  have he := comparison_stationary_equation hP hB hρ hbound s σ e F
  dsimp only at he
  rw [he]
  constructor
  · rintro ⟨U, rfl, hU⟩
    refine ⟨U.property, ?_⟩
    rw [comparison_projection_flux hP M s σ e U, add_eq_zero_iff_eq_neg]
    exact hU
  · rintro ⟨hF, h⟩
    let U : comparisonPot P := ⟨F, hF⟩
    refine ⟨U, rfl, ?_⟩
    change (comparisonPot P).orthogonalProjectionOnto
      (s • (comparisonLoading P e + (U : ComparisonL2 P)) +
        σ • M (comparisonLoading P e + (U : ComparisonL2 P))) = 0 at h
    rw [comparison_projection_flux hP M s σ e U, add_eq_zero_iff_eq_neg] at h
    exact h

private theorem comparison_pointwise_flux_rotate
    (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (hrot : ∀ ω, B (comparisonRotateSample R hR ω) 0 = R.transpose * B ω 0 * R)
    (s σ : ℝ) (G : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :
    let W := matToHilbertOperator d R
    let S := comparisonRotateSample R hR
    Grad.shellSkewFlux s (fun ω x => σ • B ω x) (fun ω => W (G (S ω))) ω =
      W (Grad.shellSkewFlux s (fun ω x => σ • B ω x) G (S ω)) := by
  let W := matToHilbertOperator d R
  let S := comparisonRotateSample R hR
  change s • W (G (S ω)) + matToHilbertOperator d (σ • B ω 0) (W (G (S ω))) =
    W (s • G (S ω) + matToHilbertOperator d (σ • B (S ω) 0) (G (S ω)))
  rw [map_add, map_smul W]
  change _ + matToHilbertOperator d (σ • B ω 0) (matToHilbertOperator d R (G (S ω))) =
    _ + matToHilbertOperator d R (matToHilbertOperator d (σ • B (S ω) 0) (G (S ω)))
  rw [comparison_hilbert_rotation_product, comparison_hilbert_rotation_product,
    show B (S ω) 0 = _ from hrot ω, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, show R * R.transpose = 1 from hR.mul_transpose_self,
    one_mul]


private theorem comparison_rotated_flux_ae (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (hrot : ∀ ω, B (comparisonRotateSample R hR ω) 0 = R.transpose * B ω 0 * R)
    (s σ : ℝ) (e : Vec d) (F : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let L := comparisonRotateL2 hP R hR
    let G := comparisonLoading P e + F
    let G' := comparisonLoading P (matVecMul R e) + L F
    s • G' + σ • M G' = L (s • G + σ • M G) := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let L := comparisonRotateL2 hP R hR
  let S := comparisonRotateSample R hR
  let hS := comparisonRotateSample_measurePreserving hP R hR
  let G := comparisonLoading P e + F
  let J := s • G + σ • M G
  let G' := comparisonLoading P (matVecMul R e) + L F
  let J' := s • G' + σ • M G'
  change J' = L J
  apply Lp.ext
  filter_upwards [comparison_flux_ae hB hρ hbound s σ (matVecMul R e) (L F),
    hS.quasiMeasurePreserving.ae (comparison_flux_ae hB hρ hbound s σ e F),
    comparisonRotateL2_ae hP R hR F, comparisonRotateL2_ae hP R hR J] with ω h₁ h₂ h₃ h₄
  have h₂' : J (S ω) = Grad.shellSkewFlux s (fun ω x => σ • B ω x)
      (fun ω => HilbertVec.ofVec e + F ω) (S ω) := h₂
  have he : HilbertVec.ofVec (matVecMul R e) = matToHilbertOperator d R (HilbertVec.ofVec e) := by
    rw [matToHilbertOperator_apply, HilbertVec.applyMat_apply, HilbertVec.toVec_ofVec]
  change J' ω = L J ω
  rw [show J' ω = _ from h₁, show L J ω = _ from h₄, h₂']
  change s • (HilbertVec.ofVec (matVecMul R e) + L F ω) +
    Grad.shellSkewOperator (fun ω x => σ • B ω x) ω (HilbertVec.ofVec (matVecMul R e) + L F ω) = _
  rw [he, show L F ω = _ from h₃, ← map_add]
  exact comparison_pointwise_flux_rotate R hR hrot s σ (fun ω => HilbertVec.ofVec e + F ω) ω

/-- Under a simultaneous coordinate change the stationary correction and
its mean flux transform by the same rotation as the load. -/
theorem comparison_stationary_flux_rotate (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (hrot : ∀ ω, B (comparisonRotateSample R hR ω) 0 = R.transpose * B ω 0 * R)
    (s σ : ℝ) (e : Vec d) (F : ComparisonL2 P)
    (hF : Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F) :
    let F' := comparisonRotateL2 hP R hR F
    let κ := fun ω x => σ • B ω x
    Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0)
      (matVecMul R e) F' ∧
    Grad.shellStationaryMeanFlux P s κ (matVecMul R e) F' =
      matToHilbertOperator d R (Grad.shellStationaryMeanFlux P s κ e F) := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let L := comparisonRotateL2 hP R hR
  let G := comparisonLoading P e + F
  let J := s • G + σ • M G
  let G' := comparisonLoading P (matVecMul R e) + L F
  let J' := s • G' + σ • M G'
  let W := matToHilbertOperator d R
  let S := comparisonRotateSample R hR
  let hS := comparisonRotateSample_measurePreserving hP R hR
  have he : J' = L J := comparison_rotated_flux_ae hP hB hρ hbound R hR hrot s σ e F
  obtain ⟨hp, hzero⟩ := (comparison_gradient_iff_zero_projection hP hB hρ hbound s σ e F).mp hF
  have hproj : (comparisonPot P).orthogonalProjectionOnto J' = 0 := by
    rw [he]
    exact comparisonRotateL2_preserves_projection_zero hP R hR J hzero
  refine ⟨(comparison_gradient_iff_zero_projection hP hB hρ hbound s σ (matVecMul R e) (L F)).mpr
    ⟨comparisonRotateL2_mem_potential hP R hR hp, hproj⟩, ?_⟩
  have hi : Integrable (fun ω => J (S ω)) P.toMeasure :=
    ((Lp.memLp J).comp_measurePreserving hS).integrable (by norm_num)
  have hJ' := integral_congr_ae (comparison_flux_ae hB hρ hbound s σ (matVecMul R e) (L F))
  have hJ := integral_congr_ae (comparison_flux_ae hB hρ hbound s σ e F)
  change _ = _ at hJ' hJ
  calc
    _ = ∫ ω, J' ω ∂P.toMeasure := hJ'.symm
    _ = ∫ ω, W (J (S ω)) ∂P.toMeasure :=
      integral_congr_ae (he.symm ▸ comparisonRotateL2_ae hP R hR J)
    _ = W (∫ ω, J (S ω) ∂P.toMeasure) := W.integral_comp_comm hi
    _ = _ := by rw [hS.integral_comp', hJ]; rfl

end SpontaneousStochasticity.Gain
