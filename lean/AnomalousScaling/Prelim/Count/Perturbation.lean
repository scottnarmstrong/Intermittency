module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.CubeSmooth
import AnomalousScaling.Prelim.Perturb.BoundArithmetic
import AnomalousScaling.Prelim.Perturb.ScaleGauges
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Perturbation on a stopped cube

The cube estimate in AZ `sections/05-preliminaries.tex:265–267` uses the large
smooth perturbation bound on the stopped cube itself, followed by the
constant-skew and comparator bound.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

/-- `pre_count_centered_perturbation` for any index `0 < s ≤ 1/8` in place of `1/256`. -/
theorem pre_count_centered_perturbation_s (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : Mat d} (_hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      {y : Vec d} {k : ℤ} {a : CoeffField d} (_ha : IsUniformlyElliptic (rotCube R y k) a)
      {K : Vec d → Mat d} (_hK : IsSkewW2Infty (rotCube R y k) K) {σ : ℝ} (_hσ : 0 < σ),
      let Q := rotCube R y k
      let b : CoeffField d := fun z ↦ a z + (K z - volumeAverageMat Q K)
      let E := homogErrorS s R y k a σ
      let B := (skewSize σ k Q K).toReal
      IsUniformlyElliptic Q b ∧
        Real.sqrt (coarseJ Q b σ) ≤ C * (1 + E + B) ^ 2 * (E + B) := by
  let F := (d : ℝ) ^ 3 * Real.sqrt d
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨C₀, hC₀, hlarge⟩ := perturb_cube_response_large hd
  obtain ⟨C₁, hC₁, harith⟩ := perturb_large_arithmetic (A := 4) (by norm_num) hF
  refine ⟨Real.sqrt (C₀ * C₁), Real.sqrt_pos.2 (mul_pos hC₀ hC₁), ?_⟩
  intro R hR y k a ha K hK σ hσ Q b E B
  have hQ := isOpenBoundedConvexDomain_rotCube hR y k
  obtain ⟨_, D, T, hD₀, hT₀, hD, hT, hDT⟩ :=
    perturb_skewSize_bounds hQ.1 (rotCube_isDomain hR y k).2.1 hK hσ k
  obtain ⟨hH, hM⟩ := perturb_center_matrixNorm_le hQ.2.2 hQ.1.measurableSet
    (by rw [volume_toReal_rotCube hR]; positivity) (Set.Subset.rfl (s := Q)) hK
    (perturb_derivative_le_on hQ.1 hK hD) (fun _ hz _ hw ↦ perturb_rotCube_dist_le hR hz hw)
  refine ⟨perturb_elliptic_add hQ.1.measurableSet ha hK hH hM, ?_⟩
  let M := (d : ℝ) ^ 3 * D * (Real.sqrt d * (3 : ℝ) ^ k)
  let L := σ * (lowerEllipticity (1 / 8) (.finite 2) R y k a)⁻¹
  let G := σ⁻¹ * max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D)
  let V := σ⁻¹ * M
  let J := homogErrorS (1 / 8) R y k a σ ^ 2
  have hE := homogErrorS_nonneg hs0 R y k a σ
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hJ : J ≤ E ^ 2 := pow_le_pow_left₀
    (homogErrorS_nonneg (by norm_num) R y k a σ)
    (homogErrorS_antitone hs0 hs8 R y k a σ) 2
  have hL₀ : 0 ≤ L := by
    obtain ⟨f, hf⟩ := exists_isFamilyOn_rigidPull hR ha
    dsimp only [L]
    rw [lowerEllipticity_eq hf]
    exact mul_nonneg hσ.le (inv_nonneg.2 (lambdaSq_pos _ _ (by norm_num)
      (by norm_num [MultiscaleExponent.IsAdmissible])).le)
  have hL : L ≤ 4 * (1 + J) :=
    (perturb_lambda_le_error hR ha (by norm_num : (0 : ℝ) < 1 / 8) hσ).trans (by
      dsimp only [J]
      nlinarith only [sq_nonneg (homogErrorS (1 / 8) R y k a σ - 1)])
  have hB' : σ⁻¹ * ((3 : ℝ) ^ k * D + ((3 : ℝ) ^ k) ^ 2 * T) = B := by
    rw [hDT]
    change σ⁻¹ * (σ * B) = B
    rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  have hG : G ≤ B := by
    rw [← hB']
    exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right (by positivity))) (inv_nonneg.2 hσ.le)
  have hV : V ≤ F * B := by
    rw [← hB']
    calc
      V = F * (σ⁻¹ * ((3 : ℝ) ^ k * D)) := by dsimp [V, M, F]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have hGL : G * L ≤ 4 * (1 + E) ^ 2 * B := calc
    _ ≤ B * (4 * (1 + J)) := mul_le_mul hG hL hL₀ hB
    _ ≤ 4 * (1 + E) ^ 2 * B := by
      have hh := mul_le_mul_of_nonneg_left hJ hB
      nlinarith only [hh, mul_nonneg hB hE]
  have hG₀ : 0 ≤ G := by dsimp [G]; positivity
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hV₀ : 0 ≤ V := by dsimp [V]; positivity
  have he := hlarge hQ.1 hK hR Set.Subset.rfl ha hH hD₀ hT₀ hM₀ hD hT hM hσ
  change 0 ≤ E at hE
  have he' := harith (s := 1) (E := E) (J := J) (by norm_num) le_rfl hE hB
    (sq_nonneg _) hL₀ hG₀ hV₀ hL (hG.trans (by linarith only [hB]))
    (by simpa only [inv_one, mul_one] using hGL) hV
  change coarseJ Q b σ ≤ C₀ * ((1 + G * L) ^ (1 / 3 : ℝ) * (J + L * V ^ 2) +
    G ^ 2 + (G * L) ^ 2) at he
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, he.trans ?_⟩
  have hsum : J + B ^ 2 ≤ (E + B) ^ 2 := by
    nlinarith only [hJ, mul_nonneg hE hB]
  calc
    _ ≤ C₀ * (C₁ * (1 + E + B) ^ 4 * (E + B) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      simpa only [inv_one, one_pow, one_mul] using
        he'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hC₀.le hC₁.le), ← pow_mul]
      ring

theorem pre_count_centered_perturbation (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : Mat d} (_hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      {y : Vec d} {k : ℤ} {a : CoeffField d} (_ha : IsUniformlyElliptic (rotCube R y k) a)
      {K : Vec d → Mat d} (_hK : IsSkewW2Infty (rotCube R y k) K) {σ : ℝ} (_hσ : 0 < σ),
      let Q := rotCube R y k
      let b : CoeffField d := fun z ↦ a z + (K z - volumeAverageMat Q K)
      let E := homogErrorS (1 / 256) R y k a σ
      let B := (skewSize σ k Q K).toReal
      IsUniformlyElliptic Q b ∧
        Real.sqrt (coarseJ Q b σ) ≤ C * (1 + E + B) ^ 2 * (E + B) :=
  pre_count_centered_perturbation_s hd (1 / 256) (by norm_num) (by norm_num)

end AnomalousScaling
