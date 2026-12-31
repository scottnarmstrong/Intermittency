module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Homogenization.CoarseGraining.Definitions
import AnomalousScaling.Prelim.Perturb.BoundArithmetic
import AnomalousScaling.Prelim.Perturb.CubeSmooth
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.Spine
import AnomalousScaling.Prelim.Perturb.Discounts
import AnomalousScaling.Prelim.Perturb.ScaleGauges
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Prelim.Perturb.Squared
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Small smooth perturbations of a cube error

AZ §5.4, Lemma `l.pre.perturb` (b.2), source lines 154–156 and 194–200.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz (matrixNorm_le_sq_mul_norm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_small_lambda_bound [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l k : ℤ} (hk : k ≤ l)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d k l) {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4)
    (hσ : 0 < σ) (hE : homogErrorS s R x l a σ ≤ 1) :
    let y := x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)
    let p := (3 : ℝ) ^ ((1 / 4 : ℝ) * ((l - k : ℤ) : ℝ))
    σ * (lowerEllipticity (3 / 8) (.finite 2) R y k a)⁻¹ ≤ 8 * p ^ 3 := by
  intro y p
  have hp : 1 ≤ p := Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num)
    (Int.cast_nonneg (sub_nonneg.2 hk)))
  have ht : (0 : ℝ) < 3 / 8 := by norm_num
  have hsub := perturb_subcube_subset R x hk hz
  have hQ := perturb_elliptic_restrict ha hsub
  have h := perturb_lambda_le_error hR hQ ht hσ
  let E := homogErrorS (3 / 8) R y k a σ
  have hEQ₀ : 0 ≤ E := homogErrorS_nonneg ht ..
  have hroot := (homogErrorS_antitone hs (show s ≤ 3 / 8 by linarith) R x l a σ).trans hE
  have hroot₀ := homogErrorS_nonneg ht R x l a σ
  have hbase := perturb_subcube_error_sq_le hR hk hz ha ht hσ
  have hpow : (3 : ℝ) ^ (2 * (3 / 8 : ℝ) * ((l - k : ℤ) : ℝ)) = p ^ 3 := by
    dsimp [p]
    rw [← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  rw [hpow] at hbase
  have hEQ : E ^ 2 ≤ p ^ 3 := hbase.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hroot₀ hroot 2) (by positivity)).trans_eq (by ring))
  have hp' : 1 ≤ p ^ 3 := one_le_pow₀ hp
  have hb : 2 * (1 + E) ^ 2 ≤ 8 * p ^ 3 := by
    nlinarith only [hEQ, hp', sq_nonneg (E - 1)]
  exact h.trans hb

theorem perturb_small_density [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : Mat d} (_hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      {x : Vec d} {l : ℤ} {G : Set (Vec d)}, MeasurableSet G → 0 < (volume G).toReal →
      G ⊆ rotCube R x l → ∀ {a : CoeffField d}, IsUniformlyElliptic (rotCube R x l) a →
      ∀ {K : Vec d → Mat d}, IsSkewW2Infty (rotCube R x l) K →
      ∀ {σ s δ : ℝ}, 0 < σ → 0 < s → s ≤ 1 / 4 → 0 < δ → δ ≤ 1 →
      homogErrorS s R x l a σ ≤ 1 →
      let B := (skewSize σ l (rotCube R x l) K).toReal
      B ≤ C⁻¹ → ∀ k ≤ l, ∀ z ∈ cellIndex d k l,
      let Q := rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k
      coarseJ Q (fun y ↦ a y + (K y - volumeAverageMat G K)) σ ≤
        (1 + δ + C * B) * coarseJ Q a σ + C * δ⁻¹ * B ^ 2 := by
  obtain ⟨C₀, hC₀, hsmall⟩ := perturb_cube_response_small hd
  let A := 1 + (d : ℝ) ^ 3 * Real.sqrt d
  let P := 8 * C₀ * A + 72 * C₀ * A ^ 2
  let T₀ := 1 + 8 * C₀ * A
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hT₀ : 1 ≤ T₀ := le_add_of_nonneg_right (by positivity)
  obtain ⟨C₁, hC₁, hcompose⟩ := perturb_compose_squared hP (show 0 ≤ 2 * A by positivity)
  let C := T₀ + C₁
  have hC : 1 ≤ C := hT₀.trans (le_add_of_nonneg_right hC₁)
  refine ⟨C, hC, ?_⟩
  intro R hR x l G hG hGvol hGU a ha K hK σ s δ hσ hs hs' hδ hδ' hE B hB k hk z hz Q
  let U := rotCube R x l
  let y := x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)
  let p := (3 : ℝ) ^ ((1 / 4 : ℝ) * ((l - k : ℤ) : ℝ))
  let r := (3 : ℝ) ^ (k - l)
  have hU := rotCube_isDomain hR x l
  have hQ := rotCube_isDomain hR y k
  have hsub : Q ⊆ U := perturb_subcube_subset R x hk hz
  have hB₀ : 0 ≤ B := ENNReal.toReal_nonneg
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hB₁ : B ≤ 1 := hB.trans ((inv_le_one₀ hCpos).2 hC)
  have hp : 1 ≤ p := Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num)
    (Int.cast_nonneg (sub_nonneg.2 hk)))
  have hr : 0 < r := zpow_pos three_pos _
  have hrp : r * p ^ 4 = 1 := by
    dsimp [r, p]
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos]
    have hzero : ((k - l : ℤ) : ℝ) + 1 / 4 * ((l - k : ℤ) : ℝ) * (4 : ℕ) = 0 := by
      push_cast
      ring
    rw [hzero, Real.rpow_zero]
  have hr₁ : r ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show k - l ≤ 0 by omega)
  obtain ⟨_, D, T, hD₀, hT₀', hD, hT, hDT⟩ := perturb_skewSize_bounds hU.1 hU.2.1 hK hσ l
  change _ = σ * B at hDT
  have hD' := perturb_derivative_le_on hU.1 hK hD
  have hD'Q : ∀ v ∈ Q, matrixDerivativeNorm (fderiv ℝ K v) ≤ D := fun v hv ↦ hD' v (hsub hv)
  have hKQ : IsSkewW2Infty Q K := by
    obtain ⟨N, hN⟩ := hK.2.2
    exact ⟨fun v hv ↦ hK.1 v (hsub hv), fun v hv ↦ hK.2.1 v (hsub hv), N, hN.mono hsub⟩
  have hQvol : 0 < (volume Q).toReal := by
    rw [show Q = rotCube R y k from rfl, volume_toReal_rotCube hR]
    positivity
  let HG := volumeAverageMat G K
  let HQ := volumeAverageMat Q K
  obtain ⟨hHG, hKG⟩ := perturb_centering (isOpenBoundedConvexDomain_rotCube hR x l).2.2
    hG hGvol hGU hK hD' (fun _ hv _ hw ↦ perturb_rotCube_dist_le hR hv hw)
  obtain ⟨hHQ, hKQnorm⟩ := perturb_centering (isOpenBoundedConvexDomain_rotCube hR y k).2.2
    hQ.1.measurableSet hQvol (Set.Subset.rfl) hKQ hD'Q
    (fun _ hv _ hw ↦ perturb_rotCube_dist_le hR hv hw)
  have hsD : (3 : ℝ) ^ l * D ≤ σ * B :=
    (le_add_of_nonneg_right (by positivity)).trans_eq hDT
  have hsD' : (3 : ℝ) ^ k * D ≤ r * (σ * B) := by
    rw [show (3 : ℝ) ^ k = r * (3 : ℝ) ^ l by
      dsimp [r]; rw [← zpow_add₀ three_pos.ne', sub_add_cancel], mul_assoc]
    exact mul_le_mul_of_nonneg_left hsD hr.le
  let M := A * (r * (σ * B))
  have hM : ∀ v ∈ Q, matrixNorm (K v - HQ) ≤ M := by
    intro v hv
    refine (matrixNorm_le_sq_mul_norm _).trans ((mul_le_mul_of_nonneg_left (hKQnorm v hv)
      (sq_nonneg _)).trans ?_)
    calc
      _ = ((d : ℝ) ^ 3 * Real.sqrt d) * ((3 : ℝ) ^ k * D) := by ring
      _ ≤ _ := mul_le_mul (by dsimp [A]; linarith) hsD' (by positivity) (by positivity)
  let H := HQ - HG
  have hH : matTranspose H = -H := by
    change (HQ - HG).transpose = _
    rw [Matrix.transpose_sub, show HQ.transpose = -HQ from hHQ,
      show HG.transpose = -HG from hHG]
    change (-HQ) - (-HG) = -(HQ - HG)
    abel
  have hH' : σ⁻¹ * matrixOperatorNorm H ≤ 2 * A * B := by
    obtain ⟨v, hv⟩ := hQ.2.2
    have hg := hKG v (hsub hv)
    have hq := hKQnorm v hv
    have hh : ‖H‖ ≤ ‖K v - HQ‖ + ‖K v - HG‖ := by
      rw [show H = (K v - HG) - (K v - HQ) by dsimp [H]; abel, add_comm]
      exact norm_sub_le _ _
    rw [← matrixNorm_eq_matrixOperatorNorm]
    have hm : matrixNorm H ≤ 2 * A * (σ * B) := by
      refine (matrixNorm_le_sq_mul_norm _).trans
        ((mul_le_mul_of_nonneg_left (hh.trans (add_le_add hq hg)) (sq_nonneg _)).trans ?_)
      have hscale : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) hk
      have hb₁ := mul_le_mul_of_nonneg_left hscale (show 0 ≤ (d : ℝ) * D * Real.sqrt d by positivity)
      have hb₂ := mul_le_mul_of_nonneg_left hsD
        (show 0 ≤ (d : ℝ) ^ 3 * Real.sqrt d by positivity)
      have hb₃ := mul_le_mul_of_nonneg_right
        (show (d : ℝ) ^ 3 * Real.sqrt d ≤ A by dsimp [A]; linarith)
        (show 0 ≤ σ * B by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hb₁ (sq_nonneg (d : ℝ)), hb₂, hb₃]
    calc
      _ ≤ σ⁻¹ * (2 * A * (σ * B)) := mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hσ.le)
      _ = _ := by field_simp
  let L := σ * (lowerEllipticity (3 / 8) (.finite 2) R y k a)⁻¹
  let g := σ⁻¹ * max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D)
  let w := σ⁻¹ * max ((3 : ℝ) ^ k * D) M
  have hL : L ≤ 8 * p ^ 3 := perturb_small_lambda_bound hR hk hz ha hs hs' hσ hE
  have hg : g ≤ A * (r * B) := by
    have H := perturb_scaled_derivatives hD₀ hT₀' hDT.le (k := k)
    change _ ≤ max (r ^ 2) r * (σ * B) at H
    have hrr : max (r ^ 2) r = r := max_eq_right (by
      nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le])
    rw [hrr] at H
    refine (mul_le_mul_of_nonneg_left H (inv_nonneg.2 hσ.le)).trans ?_
    have he : σ⁻¹ * (r * (σ * B)) = r * B := by field_simp
    rw [he]
    exact le_mul_of_one_le_left (by positivity) hA
  have hw : w ≤ A * (r * B) := by
    have hbound : (3 : ℝ) ^ k * D ≤ M :=
      hsD'.trans (le_mul_of_one_le_left (by positivity) hA)
    dsimp only [w]
    rw [max_eq_right hbound]
    have hf : σ⁻¹ * M = A * (r * B) := by dsimp [M]; field_simp
    rw [hf]
  have hg₀ : 0 ≤ g := by dsimp [g]; positivity
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hrp' : r * p ^ 3 ≤ 1 := by
    have hh := pow_le_pow_right₀ hp (show 3 ≤ (4 : ℕ) by decide)
    exact (mul_le_mul_of_nonneg_left hh hr.le).trans_eq hrp
  have hgL : g * L ≤ 8 * A * B := by
    have h := mul_le_mul hL hg hg₀ (by positivity : 0 ≤ 8 * p ^ 3)
    have he := mul_le_mul_of_nonneg_right hrp' (show 0 ≤ 8 * A * B by positivity)
    nlinarith only [h, he]
  have hgate : g * L ≤ C₀⁻¹ := by
    refine hgL.trans ?_
    rw [← one_div, le_div_iff₀ hC₀]
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 8 * A * C₀ by positivity)
    have h' : (8 * A * C₀) * C⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hCpos]
      dsimp only [C, T₀]
      nlinarith only [hC₁]
    nlinarith only [h, h']
  have hwL : w ^ 2 * L ≤ 8 * A ^ 2 * B ^ 2 := by
    have h := mul_le_mul hL (pow_le_pow_left₀ hw₀ hw 2) (sq_nonneg w)
      (by positivity : 0 ≤ 8 * p ^ 3)
    have he := mul_le_mul hr₁ hrp' (by positivity : 0 ≤ r * p ^ 3) zero_le_one
    nlinarith only [h, mul_le_mul_of_nonneg_right he (show 0 ≤ 8 * A ^ 2 * B ^ 2 by positivity)]
  have hgL₀ : 0 ≤ g * L := by
    obtain ⟨b, _, _, hL', _⟩ := exists_unitCube_coeffOn_rotCube hR (perturb_elliptic_restrict ha hsub)
    change 0 ≤ g * (σ * (lowerEllipticity (3 / 8) (.finite 2) R y k a)⁻¹)
    rw [hL']
    exact mul_nonneg hg₀ (mul_nonneg hσ.le (inv_nonneg.2
      (Algsuperdiff.Section24.Sensitivity.Provider.Lambda.unitCubeLambda_pos b
        (by norm_num) (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])).le))
  have hbg := pow_le_pow_left₀ hgL₀ hgL 2
  let b : CoeffField d := fun v ↦ a v + (K v - HQ)
  have hb := perturb_elliptic_add hQ.1.measurableSet (perturb_elliptic_restrict ha hsub) hKQ hHQ hM
  have hδ₀ : 0 < δ / 4 := by positivity
  have hδ₁ : δ / 4 ≤ 1 := by linarith
  have hbJ := hsmall hU.1 hK hR hsub (perturb_elliptic_restrict ha hsub) hHQ
    hD₀ hT₀' (show 0 ≤ M by positivity) hD hT hM hσ hδ₀ hδ₁ hgate
  have hJ : coarseJ Q b σ ≤ (1 + δ / 4 + P * B) * coarseJ Q a σ + P * (δ / 4)⁻¹ * B ^ 2 := by
    refine hbJ.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (coarseJ_nonneg Q a σ)) ?_)
    · have h := mul_le_mul_of_nonneg_left hgL hC₀.le
      dsimp [P]
      nlinarith only [h, show 0 ≤ 72 * C₀ * A ^ 2 * B by positivity]
    · have h := mul_le_mul_of_nonneg_left (add_le_add hwL hbg)
        (show 0 ≤ C₀ * (δ / 4)⁻¹ by positivity)
      dsimp [P]
      nlinarith only [h, show 0 ≤ 8 * C₀ * A * (δ / 4)⁻¹ * B ^ 2 by positivity]
  have hJ' := coarseJ_add_constant_skew_sq_le hR hb hH hσ hδ₀
  have hZ : coarseJ Q (fun v ↦ a v + (K v - HG)) σ ≤
      (1 + (2 * A) * B) ^ 2 * (1 + δ / 4) * coarseJ Q b σ +
        (1 + (δ / 4)⁻¹) * ((2 * A) * B) ^ 2 := by
    rw [show (fun v ↦ a v + (K v - HG)) = fun v ↦ b v + H from by
      funext v; dsimp [b, H]; abel]
    have hh : 0 ≤ σ⁻¹ * matrixOperatorNorm H :=
      mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg _)
    refine hJ'.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hH' 1) 2)
        (by positivity)) (coarseJ_nonneg Q b σ)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hH' 2) (by positivity)
  refine (hcompose hB₀ hB₁ hδ hδ' (coarseJ_nonneg Q a σ) hJ hZ).trans ?_
  have hCC : C₁ ≤ C := le_add_of_nonneg_left (zero_le_one.trans hT₀)
  exact add_le_add (mul_le_mul_of_nonneg_right (by gcongr) (coarseJ_nonneg ..))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity)) (sq_nonneg _))

/-- AZ Lemma 5.4(b.2). The bound holds with the printed Young parameter
for centering on any positive-measure Borel subset of the cube. -/
theorem homogErrorS_add_smooth_skew_sq_le [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : Mat d} (_hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      {x : Vec d} {l : ℤ} {G : Set (Vec d)}, MeasurableSet G → 0 < (volume G).toReal →
      G ⊆ rotCube R x l → ∀ {a : CoeffField d}, IsUniformlyElliptic (rotCube R x l) a →
      ∀ {K : Vec d → Mat d}, IsSkewW2Infty (rotCube R x l) K →
      ∀ {σ s δ : ℝ}, 0 < σ → 0 < s → s ≤ 1 / 4 → 0 < δ → δ ≤ 1 →
      homogErrorS s R x l a σ ≤ 1 →
      let B := (skewSize σ l (rotCube R x l) K).toReal
      B ≤ C⁻¹ →
      homogErrorS s R x l (fun y ↦ a y + (K y - volumeAverageMat G K)) σ ^ 2 ≤
        (1 + δ + C * B) * homogErrorS s R x l a σ ^ 2 + C * δ⁻¹ * B ^ 2 := by
  obtain ⟨C, hC, hmain⟩ := perturb_small_density hd
  refine ⟨C, hC, ?_⟩
  intro R hR x l G hG hGvol hGU a ha K hK σ s δ hσ hs hs' hδ hδ' hE B hB
  let U := rotCube R x l
  let b : CoeffField d := fun y ↦ a y + (K y - volumeAverageMat G K)
  have hU := rotCube_isDomain hR x l
  obtain ⟨_, D, _, _, _, hD, _, _⟩ := perturb_skewSize_bounds hU.1 hU.2.1 hK hσ l
  obtain ⟨hH, hM⟩ := perturb_center_matrixNorm_le (isOpenBoundedConvexDomain_rotCube hR x l).2.2
    hG hGvol hGU hK (perturb_derivative_le_on hU.1 hK hD)
    (fun _ hv _ hw ↦ perturb_rotCube_dist_le hR hv hw)
  have hb : IsUniformlyElliptic U b := perturb_elliptic_add hU.1.measurableSet ha hK hH hM
  let A (n : ℕ) := triadicSubcubes R x l (l - n)
  let w (n : ℕ) := (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ))
  have hw (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
      (Real.rpow_nonneg three_pos.le _)
  let P := 1 + δ + C * B
  let F := C * δ⁻¹ * B ^ 2
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB₀ : 0 ≤ B := ENNReal.toReal_nonneg
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let f (n : ℕ) := w n * sSup ((fun Q ↦ coarseJ Q a σ) '' A n)
  let g (n : ℕ) := w n * sSup ((fun Q ↦ coarseJ Q b σ) '' A n)
  have hf : HasSum f (homogErrorS s R x l a σ ^ 2) := hasSum_homogErrorS_sq hR ha hs hσ
  have hg : HasSum g (homogErrorS s R x l b σ ^ 2) := hasSum_homogErrorS_sq hR hb hs hσ
  have hm (n : ℕ) : g n ≤ P * f n + F * w n := by
    have hfin : (A n).Finite := by
      refine ((finite_cellIndex d (l - n) l).image
        (fun v ↦ rotCube R (x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (v i : ℝ)) (l - n))).subset ?_
      rintro Q ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    have hsup : sSup ((fun Q ↦ coarseJ Q b σ) '' A n) ≤
        P * sSup ((fun Q ↦ coarseJ Q a σ) '' A n) + F := by
      apply Real.sSup_le
      · rintro _ ⟨Q, hQ, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hQ
        exact (hmain hR hG hGvol hGU ha hK hσ hs hs' hδ hδ' hE hB (l - n) (by omega) z hz).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (le_csSup (hfin.image (fun Q ↦ coarseJ Q a σ)).bddAbove ⟨_, ⟨z, hz, rfl⟩, rfl⟩) hP) _)
      · exact add_nonneg (mul_nonneg hP (Real.sSup_nonneg
          fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q a σ)) hF
    calc
      _ ≤ w n * (P * sSup ((fun Q ↦ coarseJ Q a σ) '' A n) + F) :=
        mul_le_mul_of_nonneg_left hsup (hw n)
      _ = _ := by dsimp [f]; ring
  have hsum : HasSum (fun n ↦ P * f n + F * w n)
      (P * homogErrorS s R x l a σ ^ 2 + F) := by
    simpa only [mul_one] using (hf.mul_left P).add ((perturb_hasSum_discount hs).mul_left F)
  exact hg.tsum_eq.symm.le.trans ((hg.summable.tsum_le_tsum hm hsum.summable).trans_eq hsum.tsum_eq)

end AnomalousScaling
