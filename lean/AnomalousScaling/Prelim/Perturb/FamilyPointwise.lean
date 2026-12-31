module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Homogenization.CoarseGraining.Definitions
import AnomalousScaling.Prelim.Perturb.BoundArithmetic
import AnomalousScaling.Prelim.Perturb.CubeSmooth
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.Discounts
import AnomalousScaling.Prelim.Perturb.ScaleComparison
import AnomalousScaling.Prelim.Perturb.ScaleGauges
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# A uniform one-cube majorant in the large smooth perturbation estimate

The majorant uses the faster local error and is uniform over all
perturbations in the prescribed skew-size ball.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz (norm_vec_le_vecNorm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_fast_discount_ratio {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32) :
    (1 - (3 : ℝ) ^ (-(2 * (1 / 8 : ℝ)))) / (1 - (3 : ℝ) ^ (-(2 * s))) ≤ s⁻¹ := by
  have h := perturb_discount_ge hs.le (by linarith : s ≤ 1 / 2)
  have hc : 0 < 1 - (3 : ℝ) ^ (-(2 * s)) := by linarith
  rw [div_le_iff₀ hc, ← div_eq_inv_mul, le_div_iff₀ hs]
  have h3 := Real.rpow_nonneg three_pos.le (-(2 * (1 / 8 : ℝ)))
  nlinarith only [h, hs.le, mul_nonneg hs.le h3]

theorem perturb_damped_discount {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32)
    {l k : ℤ} (hk : k ≤ l + 2) :
    (3 : ℝ) ^ (k - l) * (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ)) ≤ 9 := by
  rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
  have he : (((k - l : ℤ) : ℝ) + 2 * s * ((l - k : ℤ) : ℝ)) =
      (1 - 2 * s) * ((k - l : ℤ) : ℝ) := by push_cast; ring
  rw [he]
  have h : ((k - l : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (show k - l ≤ 2 by omega)
  calc
    _ ≤ (3 : ℝ) ^ (2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - 2 * s by linarith)
      linarith
    _ = _ := by norm_num

/-- Uniform pointwise estimate for every allowed perturbation, including
those used in the cube-by-cube supremum. -/
theorem perturb_family_cube_le [NeZero d] (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : ℤ} {s σ : ℝ}, 0 < s → s ≤ 1 / 32 → 0 < σ →
      ∀ {U : Set (Vec d)}, IsOpen U → Bornology.IsBounded U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ l) →
      ∀ {G : Set (Vec d)}, MeasurableSet G → 0 < (volume G).toReal → G ⊆ U →
      ∀ {A : ℤ → Set (Set (Vec d))} {w : ℤ → ℝ}, IsWeightedFamily A w → IsSubdivisionClosed A →
      (∀ k ≤ l + 2, w k =
        (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((l - k : ℤ) : ℝ))) →
      ∀ {a : CoeffField d}, IsUniformlyElliptic U a →
      Summable (fun k ↦ w k * sSup ((fun Q ↦ coarseJ Q a σ) '' A k)) →
      ∀ {k : ℤ}, k ≤ l + 2 → ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ {x : Vec d}, rotCube R x k ∈ A k → rotCube R x k ⊆ U →
      ∀ {B : ℝ}, 0 ≤ B → ∀ {K : Vec d → Mat d}, IsSkewW2Infty U K →
        skewSize σ l U K ≤ ENNReal.ofReal B →
      let E := familyError A w a σ
      coarseJ (rotCube R x k) (fun y ↦ a y + (K y - volumeAverageMat G K)) σ ≤
        C * (s⁻¹ ^ 2 * (1 + E + B) ^ 4) * (homogErrorS (1 / 8) R x k a σ ^ 2 + B ^ 2) := by
  obtain ⟨C, hC, hlarge⟩ := perturb_cube_response_large hd
  let F := (d : ℝ) ^ 3 * |C₀|
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨C', hC', halg⟩ := perturb_large_arithmetic (by norm_num : (0 : ℝ) ≤ 324) hF
  refine ⟨C * C', mul_pos hC hC', ?_⟩
  intro l s σ hs hs' hσ U hU hUb hconv hdiam G hG hGvol hGU A w hA hclosed hw a ha hSum
    k hk R hR x hmem hsub B hB K hK hsize E
  obtain ⟨_, D, T, hD₀, hT₀, hD, hT, hDT⟩ := perturb_skewSize_bounds hU hUb hK hσ l
  have hbud := hDT.le.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal hB hsize) hσ.le)
  have hD' := perturb_derivative_le_on hU hK hD
  have hdiam' (y : Vec d) (hy : y ∈ U) (z : Vec d) (hz : z ∈ U) :
      dist y z ≤ |C₀| * (3 : ℝ) ^ l := by
    rw [dist_eq_norm]
    exact (norm_vec_le_vecNorm _).trans ((hdiam y hy z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  obtain ⟨hH, hM⟩ := perturb_center_matrixNorm_le hconv hG hGvol hGU hK hD' hdiam'
  let M := F * (σ * B)
  have hM' (y : Vec d) (hy : y ∈ rotCube R x k) :
      matrixNorm (K y - volumeAverageMat G K) ≤ M := by
    refine (hM y (hsub hy)).trans ?_
    have hb := (le_add_of_nonneg_right (by positivity : 0 ≤ ((3 : ℝ) ^ l) ^ 2 * T)).trans hbud
    calc
      _ = F * ((3 : ℝ) ^ l * D) := by dsimp [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hF
  let r := (3 : ℝ) ^ (k - l)
  let α := (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ))
  have hr : 0 ≤ r := zpow_nonneg three_pos.le _
  have hr₉ : r ≤ 9 := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show k - l ≤ 2 by omega)).trans_eq (by norm_num)
  have hα : 0 ≤ α := Real.rpow_nonneg three_pos.le _
  have hrα : r * α ≤ 9 := perturb_damped_discount hs hs' hk
  let J := homogErrorS (1 / 8) R x k a σ ^ 2
  let L := σ * (lowerEllipticity (1 / 8) (.finite 2) R x k a)⁻¹
  let g := σ⁻¹ * max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D)
  let V := σ⁻¹ * M
  have hQ := perturb_elliptic_restrict ha hsub
  have hE₀ : 0 ≤ E := Real.sqrt_nonneg _
  have hJ : J ≤ s⁻¹ * α * E ^ 2 := by
    refine (homogErrorS_sq_le_familyError_sq hA hclosed hk hR hmem hQ hσ hs
      (by linarith : s ≤ 1 / 8) hw hSum).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (perturb_fast_discount_ratio hs hs') hα) (sq_nonneg _)
  have hL : L ≤ 4 * (1 + J) := by
    refine (perturb_lambda_le_error hR hQ (by norm_num : (0 : ℝ) < 1 / 8) hσ).trans ?_
    dsimp only [J]
    nlinarith only [sq_nonneg (homogErrorS (1 / 8) R x k a σ - 1)]
  have hL₀ : 0 ≤ L := by
    obtain ⟨F', hF'⟩ := exists_isFamilyOn_rigidPull hR hQ
    dsimp only [L]
    rw [lowerEllipticity_eq hF']
    exact mul_nonneg hσ.le (inv_nonneg.2 (lambdaSq_pos _ _ (by norm_num)
      (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])).le)
  have hg : g ≤ 9 * r * B := by
    have H := perturb_scaled_derivatives hD₀ hT₀ hbud (k := k)
    have hmax : max (r ^ 2) r ≤ 9 * r := by
      exact max_le (by nlinarith only [mul_le_mul_of_nonneg_right hr₉ hr])
        (by linarith only [hr])
    have hh := mul_le_mul_of_nonneg_right hmax (show 0 ≤ σ * B by positivity)
    exact (mul_le_mul_of_nonneg_left (H.trans hh) (inv_nonneg.2 hσ.le)).trans_eq (by field_simp)
  have hg₀ : 0 ≤ g := by dsimp [g]; positivity
  have hg' : g ≤ 81 * B := hg.trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr₉ (by norm_num : (0 : ℝ) ≤ 9)).trans_eq
      (by norm_num)) hB)
  have hV : V = F * B := by dsimp [V, M]; field_simp
  have hsI : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 (by linarith)
  have hh : g * L ≤ 324 * s⁻¹ * (1 + E) ^ 2 * B := by
    have h₁ := mul_le_mul hg hL hL₀ (by positivity : 0 ≤ 9 * r * B)
    have h₂ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 36 * r * B by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hrα (show 0 ≤ 36 * B * s⁻¹ * E ^ 2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hr₉ (show 0 ≤ 36 * B by positivity)
    have h₅ := mul_le_mul_of_nonneg_right hsI (show 0 ≤ 324 * B by positivity)
    have h₆ : 0 ≤ 648 * s⁻¹ * E * B := by positivity
    nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆]
  have H := hlarge hU hK hR hsub hQ hH hD₀ hT₀ (show 0 ≤ M by positivity) hD hT hM' hσ
  refine H.trans ((mul_le_mul_of_nonneg_left
    (halg hs (by linarith) hE₀ hB (sq_nonneg _) hL₀ hg₀ (hV.symm ▸ mul_nonneg hF hB)
      hL hg' hh hV.le) hC.le).trans_eq ?_)
  ring

end AnomalousScaling
