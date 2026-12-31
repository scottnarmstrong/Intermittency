module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Perturb.GaugeResponse
public import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.Spine
public import Homogenization.Ambient.ScalarMatrix
import Algsuperdiff.Section4.Provider.Annular.ValueBridge

/-!
# Smooth response estimates on rotated cubes
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
  (gradientW1Infinity_nonneg w1Infinity_nonneg)
open Algsuperdiff.Section24.Sensitivity.Provider.Lambda (unitCubeLambda_pos)
open Algsuperdiff.Section4.Provider.Annular (valueL2_nonneg)
open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem exists_perturb_cube_data [NeZero d] {U : Set (Vec d)} (hU : IsOpen U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {k : ℤ}
    (hsub : rotCube R x k ⊆ U) {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x k) a)
    {H : Mat d} (hH : matTranspose H = -H) {D T M : ℝ} (hD₀ : 0 ≤ D) (hT₀ : 0 ≤ T) (hM₀ : 0 ≤ M)
    (hD : ∀ᵐ y ∂volume.restrict U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D)
    (hT : ∀ᵐ y ∂volume.restrict U, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) y) ≤ T)
    (hM : ∀ y ∈ rotCube R x k, matrixNorm (K y - H) ≤ M) :
    ∃ (b : CoeffOn (cubeDomain (originCube d 0))) (h : UnitCubeSkewW2Infinity d),
      (∀ σ, coarseJ (rotCube R x k) a σ = coarseJ (cubeDomain (originCube d 0)) b.toCoeffField σ) ∧
      (∀ σ, coarseJ (rotCube R x k) (fun y ↦ a y + (K y - H)) σ =
        coarseJ (cubeDomain (originCube d 0))
          (perturbCoeffOn _ b h.toLInfSkewMatrixFieldOn 1).toCoeffField σ) ∧
      (∀ s q, lowerEllipticity s q R x k a = unitCubeLambda s q b) ∧
      (∀ s σ, homogErrorS s R x k a σ =
        unitCubeHomogenizationError s .infinity (.finite 2) b (scalarMatrix σ)) ∧
      h.gradientW1Infinity ≤ max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D) ∧
      h.w1Infinity ≤ max ((3 : ℝ) ^ k * D) M ∧ h.valueL2 ≤ M := by
  obtain ⟨b, hb, _, hL, hE⟩ := exists_unitCube_coeffOn_rotCube hR ha
  obtain ⟨h, hf, hg, hw, hv⟩ := exists_perturb_unit_gauges hU hK hR hsub hH hD₀ hT₀ hM₀ hD hT hM
  have hK' : IsSkewW2Infty (rotCube R x k) K := by
    obtain ⟨N, hN⟩ := hK.2.2
    exact ⟨fun y hy ↦ hK.1 y (hsub hy), fun y hy ↦ hK.2.1 y (hsub hy), N, hN.mono hsub⟩
  have ha' := perturb_elliptic_add (rotCube_isDomain hR x k).1.measurableSet ha hK' hH hM
  exact ⟨b, h, perturb_coarseJ_unit hR ha b hb,
    perturb_coarseJ_unit hR ha' _ (perturb_unit_add_aeeq hb hf), hL,
    fun s σ ↦ hE s .infinity (.finite 2) σ, hg, hw, hv⟩

/-- Conditional smooth perturbation on any rotated cube, priced with bounds
on the original derivatives and the centered field. -/
theorem perturb_cube_response_small [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {U : Set (Vec d)}, IsOpen U →
    ∀ {K : Vec d → Mat d}, IsSkewW2Infty U K →
    ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ {x : Vec d} {k : ℤ},
    rotCube R x k ⊆ U → ∀ {a : CoeffField d}, IsUniformlyElliptic (rotCube R x k) a →
    ∀ {H : Mat d}, matTranspose H = -H → ∀ {D T M σ δ : ℝ}, 0 ≤ D → 0 ≤ T → 0 ≤ M →
    (∀ᵐ y ∂volume.restrict U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D) →
    (∀ᵐ y ∂volume.restrict U, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) y) ≤ T) →
    (∀ y ∈ rotCube R x k, matrixNorm (K y - H) ≤ M) → 0 < σ → 0 < δ → δ ≤ 1 →
    let L := σ * (lowerEllipticity (3 / 8) (.finite 2) R x k a)⁻¹
    let G := σ⁻¹ * max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D)
    let W := σ⁻¹ * max ((3 : ℝ) ^ k * D) M
    G * L ≤ C⁻¹ →
    coarseJ (rotCube R x k) (fun y ↦ a y + (K y - H)) σ ≤
      (1 + δ + C * (G * L)) * coarseJ (rotCube R x k) a σ +
        C * δ⁻¹ * (W ^ 2 * L + (G * L) ^ 2) := by
  obtain ⟨C, hC, hmain⟩ := perturb_unit_response_small hd
  refine ⟨C, hC, ?_⟩
  intro U hU K hK R hR x k hsub a ha H hH D T M σ δ hD₀ hT₀ hM₀ hD hT hM hσ hδ hδ₁ L G W hgate
  obtain ⟨b, h, hJ, hJ', hL, _, hg, hw, _⟩ :=
    exists_perturb_cube_data hU hK hR hsub ha hH hD₀ hT₀ hM₀ hD hT hM
  let t := unitCubeLambda (3 / 8) (.finite 2) b
  have ht : 0 < t := unitCubeLambda_pos b (by norm_num)
    (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])
  have hL' : L = σ * t⁻¹ := congrArg (fun u ↦ σ * u⁻¹) (hL _ _)
  have he (v : ℝ) : σ⁻¹ * v * L = v * t⁻¹ := by rw [hL']; field_simp
  have hGL : h.gradientW1Infinity * t⁻¹ ≤ G * L :=
    (mul_le_mul_of_nonneg_right hg (inv_nonneg.2 ht.le)).trans_eq (he _).symm
  have hgate' : h.gradientW1Infinity ≤ C⁻¹ * t := by
    have H := hGL.trans hgate
    rwa [mul_inv_le_iff₀ ht] at H
  have hval : σ⁻¹ * h.w1Infinity ^ 2 * t⁻¹ ≤ W ^ 2 * L := by
    have hv := pow_le_pow_left₀ (w1Infinity_nonneg h) hw 2
    rw [hL']
    calc
      _ ≤ σ⁻¹ * (max ((3 : ℝ) ^ k * D) M) ^ 2 * t⁻¹ := by gcongr
      _ = _ := by dsimp only [W]; field_simp
  have hgrad : h.gradientW1Infinity ^ 2 * t⁻¹ ^ 2 ≤ (G * L) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (gradientW1Infinity_nonneg h) (inv_nonneg.2 ht.le)) hGL _
  rw [hJ', hJ]
  refine (hmain b h σ δ hσ hδ hδ₁ hgate').trans ?_
  have h₀ := coarseJ_nonneg (cubeDomain (originCube d 0)) b.toCoeffField σ
  have hcoef : C * h.gradientW1Infinity * t⁻¹ ≤ C * (G * L) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hGL hC.le
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hcoef]) h₀)
    (mul_le_mul_of_nonneg_left (add_le_add hval hgrad) (by positivity))

/-- Unconditional smooth perturbation on a rotated cube at the faster error
discount (1/8). -/
theorem perturb_cube_response_large [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {U : Set (Vec d)}, IsOpen U →
    ∀ {K : Vec d → Mat d}, IsSkewW2Infty U K →
    ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ {x : Vec d} {k : ℤ},
    rotCube R x k ⊆ U → ∀ {a : CoeffField d}, IsUniformlyElliptic (rotCube R x k) a →
    ∀ {H : Mat d}, matTranspose H = -H → ∀ {D T M σ : ℝ}, 0 ≤ D → 0 ≤ T → 0 ≤ M →
    (∀ᵐ y ∂volume.restrict U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D) →
    (∀ᵐ y ∂volume.restrict U, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) y) ≤ T) →
    (∀ y ∈ rotCube R x k, matrixNorm (K y - H) ≤ M) → 0 < σ →
    let L := σ * (lowerEllipticity (1 / 8) (.finite 2) R x k a)⁻¹
    let G := σ⁻¹ * max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D)
    let V := σ⁻¹ * M
    let E := homogErrorS (1 / 8) R x k a σ
    coarseJ (rotCube R x k) (fun y ↦ a y + (K y - H)) σ ≤
      C * ((1 + G * L) ^ (1 / 3 : ℝ) * (E ^ 2 + L * V ^ 2) + G ^ 2 + (G * L) ^ 2) := by
  obtain ⟨C, hC, hmain⟩ := perturb_unit_response_large hd
  refine ⟨C, hC, ?_⟩
  intro U hU K hK R hR x k hsub a ha H hH D T M σ hD₀ hT₀ hM₀ hD hT hM hσ L G V E
  obtain ⟨b, h, _, hJ, hL, hE, hg, _, hv⟩ :=
    exists_perturb_cube_data hU hK hR hsub ha hH hD₀ hT₀ hM₀ hD hT hM
  have hL' : L = σ * (unitCubeLambda (1 / 8) (.finite 2) b)⁻¹ :=
    congrArg (fun u ↦ σ * u⁻¹) (hL _ _)
  have hL₀ : 0 ≤ L := by
    rw [hL']
    exact mul_nonneg hσ.le (inv_nonneg.2 (unitCubeLambda_pos b (by norm_num)
      (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])).le)
  have hG := mul_le_mul_of_nonneg_left hg (inv_nonneg.2 hσ.le)
  have hV := mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hσ.le)
  have hG₀ : 0 ≤ σ⁻¹ * h.gradientW1Infinity :=
    mul_nonneg (inv_nonneg.2 hσ.le) (gradientW1Infinity_nonneg h)
  have hV₀ : 0 ≤ σ⁻¹ * h.valueL2 := mul_nonneg (inv_nonneg.2 hσ.le) (valueL2_nonneg h)
  rw [hJ]
  have H := hmain b h σ hσ
  dsimp only at H
  rw [← hL', ← show E = _ from hE _ _] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  apply add_le_add
  · apply add_le_add
    · refine mul_le_mul ?_ ?_ (by positivity) ?_
      · apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact add_le_add_right (mul_le_mul_of_nonneg_right hG hL₀) 1
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV₀ hV 2) hL₀) _
      · positivity
    · exact pow_le_pow_left₀ hG₀ hG 2
  · exact pow_le_pow_left₀ (mul_nonneg hG₀ hL₀) (mul_le_mul_of_nonneg_right hG hL₀) 2

end AnomalousScaling
