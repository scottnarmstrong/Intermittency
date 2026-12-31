module

public import AnomalousScaling.Prelim.RegAB.Skew
public import AnomalousScaling.Prelim.Defs.Paths
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.ScaleGauges
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Perturb.Centering

/-!
# Centered coefficients for localized regularity

The perturbation bound of AZ (05:345) applied to the cutoff field on a
path cube. The two constant shifts are separately averaged, by linearity
of the matrix average.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem reg_cutoffBand_skew (ν : ℝ) (ω : ℤ → ShellField d) (j m : ℤ) (y : Vec d) :
    matTranspose (coeffField ν m ω y - coeffField ν j ω y) =
      -(coeffField ν m ω y - coeffField ν j ω y) := by
  ext i k
  change coeffField ν m ω y k i - coeffField ν j ω y k i =
    -(coeffField ν m ω y i k - coeffField ν j ω y i k)
  linarith only [coeffField_add_swap ν m ω y i k, coeffField_add_swap ν j ω y i k]

private theorem reg_avg_skew {U : Set (Vec d)} (hU : MeasurableSet U)
    {K : Vec d → Mat d} (hK : ∀ y ∈ U, matTranspose (K y) = -K y) :
    matTranspose (volumeAverageMat U K) = -volumeAverageMat U K := by
  ext i j
  change volumeAverage U (fun x ↦ K x j i) = -volumeAverage U (fun x ↦ K x i j)
  unfold volumeAverage
  rw [← mul_neg, ← integral_neg]
  refine congrArg ((volume U).toReal⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hU] with y hy
  exact congrFun (congrFun (hK y hy) i) j

/-- Adding the smooth skew perturbation to the cutoff field preserves uniform
ellipticity on the top cube. -/
theorem regularity_cutoff_add_skew_elliptic {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) (l : ℤ)
    {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) {K : Vec d → Mat d}
    (hK : IsSkewW2Infty (rotCube R z l) K) :
    IsUniformlyElliptic (rotCube R z l) (fun y ↦ coeffField ν m ω y + K y) := by
  let W := rotCube R z l
  let H := volumeAverageMat W K
  have hW := rotCube_isDomain hR z l
  have hV : 0 < (volume W).toReal :=
    ENNReal.toReal_pos (hW.1.measure_pos volume hW.2.2).ne' hW.2.1.measure_lt_top.ne
  obtain ⟨_, D, _, _, _, hD, _, _⟩ := perturb_skewSize_bounds hW.1 hW.2.1 hK zero_lt_one l
  obtain ⟨hH, hM⟩ := perturb_center_matrixNorm_le (isOpenBoundedConvexDomain_rotCube hR z l).2.2
    hW.1.measurableSet hV subset_rfl hK (perturb_derivative_le_on hW.1 hK hD)
    (fun _ hx _ hy ↦ perturb_rotCube_dist_le hR hx hy)
  have hc := perturb_elliptic_add hW.1.measurableSet
    (coeffField_isUniformlyElliptic hν m ω hW.2.1) hK hH hM
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hW.2.1.measure_lt_top.ne
  have h := hc.add_constant_skew hH
  convert h using 2
  abel

/-- Centering the cutoff and the added skew field gives the estimate used at a
good row. The comparator matrix in the same conclusion is skew. -/
theorem exists_regularity_pathError_add_skew (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (T : Finset ℤ) (x : Vec d) {j m : ℤ} {W : Set (Vec d)},
        rotCube R (pathCentre T j x) j ⊆ W → j ≤ m →
      ∀ {ν : ℝ}, 0 < ν → ∀ (ω : ℤ → ShellField d) (σbar : ℤ → ℝ), (∀ k, 0 < σbar k) →
      ∀ {K : Vec d → Mat d}, IsSkewW2Infty W K →
      ∀ {t₀ γ : ℝ}, γ ≤ 1 →
        σbar m ≤ 2 * (3 : ℝ) ^ (γ * ((m : ℝ) - j)) * σbar j →
        0 ≤ t₀ → t₀ ≤ C⁻¹ → skewSize (σbar m) m W K ≤ ENNReal.ofReal t₀ →
        let U := rotCube R (pathCentre T j x) j
        let H := volumeAverageMat U (fun y ↦ coeffField ν m ω y - coeffField ν j ω y) +
          volumeAverageMat U K
        matTranspose H = -H ∧ (pathError ν σbar T R ω x j m ≤ 1 →
          homogErrorS (1 / 32) R (pathCentre T j x) j
              (fun y ↦ coeffField ν m ω y + K y - H) (σbar j) ≤
            Real.sqrt 3 * pathError ν σbar T R ω x j m + C * t₀) := by
  obtain ⟨C, hC, hperturb⟩ := exists_regularity_centeredError_add_skew d hd
  refine ⟨C, hC, ?_⟩
  intro R hR T x j m W hUW hjm ν hν ω σbar hσ K hK t₀ γ hγ hratio ht₀ ht₀' hsize U H
  have hU := rotCube_isDomain hR (pathCentre T j x) j
  let J := volumeAverageMat U (fun y ↦ coeffField ν m ω y - coeffField ν j ω y)
  let F := volumeAverageMat U K
  have hJ : matTranspose J = -J := reg_avg_skew hU.1.measurableSet fun y _ ↦ reg_cutoffBand_skew ν ω j m y
  have hF : matTranspose F = -F := reg_avg_skew hU.1.measurableSet fun y hy ↦ hK.1 y (hUW hy)
  refine ⟨?_, fun he ↦ ?_⟩
  · change (J + F).transpose = -(J + F)
    rw [Matrix.transpose_add, show J.transpose = -J from hJ, show F.transpose = -F from hF, neg_add]
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have ha := coeffField_isUniformlyElliptic hν m ω hU.2.1
  have hJ' : matTranspose (-J) = -(-J) := by
    rw [show matTranspose (-J) = -matTranspose J from Matrix.transpose_neg J, hJ]
  have ha' : IsUniformlyElliptic U (fun y ↦ coeffField ν m ω y - J) := by
    simpa only [sub_eq_add_neg] using ha.add_constant_skew hJ'
  have he' : homogErrorS (1 / 32) R (pathCentre T j x) j
      (fun y ↦ coeffField ν m ω y - J) (σbar j) ≤ 1 := he
  have h := hperturb hR hUW hjm ha' hK (hσ j) (hσ m) hγ hratio ht₀ ht₀' hsize he'
  have hf : (fun y ↦ coeffField ν m ω y - J + (K y - F)) =
      (fun y ↦ coeffField ν m ω y + K y - H) := by
    funext y
    change coeffField ν m ω y - J + (K y - F) = coeffField ν m ω y + K y - (J + F)
    abel
  change _ ≤ Real.sqrt 3 * pathError ν σbar T R ω x j m + C * t₀
  rw [← hf]
  exact h

end AnomalousScaling.Prelim
