module

public import AnomalousScaling.Root.CountA.Threshold
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Perturb.SmoothSmall
import AnomalousScaling.Prelim.Pullback.Solution
import Mathlib.Tactic.Ring
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Root.Near.Cutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Transfer below the child scale

The squared small-perturbation estimate in `sections/07-root.tex:369–375`
fits inside the contribution to the threshold from the parent marked scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_threshold_arithmetic {C ε B t E e : ℝ} (hC : 1 ≤ C)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hB : 0 ≤ B)
    (ht : 0 < t) (hsize : B ≤ ε / (16 * C) * t)
    (hE : ε ≤ E) (hE' : E ≤ 2 * ε) (he : 0 ≤ e)
    (hsq : e ^ 2 ≤ (1 + t / 8 + C * B) * E ^ 2 + C * (t / 8)⁻¹ * B ^ 2) :
    e ≤ E + ε * t := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hCB : C * B ≤ ε / 16 * t := by
    refine (mul_le_mul_of_nonneg_left hsize hc.le).trans_eq ?_
    field_simp
  have hfac : 1 + t / 8 + C * B ≤ 1 + t / 4 := by
    have := mul_le_mul_of_nonneg_right hε' ht.le
    linarith only [hCB, this, ht.le]
  have hCBsq := pow_le_pow_left₀ (mul_nonneg hc.le hB) hCB 2
  have hcost : C * (t / 8)⁻¹ * B ^ 2 ≤ ε ^ 2 * t := by
    calc
      _ = (t / 8)⁻¹ / C * (C * B) ^ 2 := by field_simp
      _ ≤ (t / 8)⁻¹ / C * (ε / 16 * t) ^ 2 :=
        mul_le_mul_of_nonneg_left hCBsq (by positivity)
      _ = ε ^ 2 * t / (32 * C) := by field_simp; ring
      _ ≤ ε ^ 2 * t := div_le_self (by positivity) (by linarith only [hC])
  have hEsq := pow_le_pow_left₀ (hε.le.trans hE) hE' 2
  apply (sq_le_sq₀ he (add_nonneg (hε.le.trans hE) (mul_nonneg hε.le ht.le))).1
  refine hsq.trans ((add_le_add (mul_le_mul_of_nonneg_right hfac (sq_nonneg _)) hcost).trans ?_)
  have hEps := mul_le_mul_of_nonneg_right hEsq (show 0 ≤ t / 4 by positivity)
  have hcross := mul_le_mul_of_nonneg_right hE (show 0 ≤ 2 * ε * t by positivity)
  nlinarith only [hEps, hcross, sq_nonneg (ε * t)]

/-- A good row of the child's path stays good for the longer cutoff, provided
the cutoff difference is small at the scale of that row. -/
theorem exists_pathError_le_parentThreshold {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν ε₀ : ℝ}, 0 < ν → 0 < ε₀ → ε₀ ≤ 1 / 4 →
      ∀ {h : ℕ}, 8 ≤ h → ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (ω : ℤ → ShellField d) (σbar : ℤ → ℝ) (z : Vec d) {i l₁ l₀ c₀ : ℤ},
        i ≤ l₁ → (h : ℤ) ≤ l₀ - l₁ → l₀ ∈ T → l₀ ≤ c₀ → 0 < σbar i →
        let U := rotCube R (pathCentre T i z) i
        let K : Vec d → Mat d := fun y ↦ coeffField ν c₀ ω y - coeffField ν l₀ ω y
        (skewSize (σbar i) i U K).toReal ≤
          ε₀ / (16 * C) * (3 : ℝ) ^ (-((l₀ - i : ℤ) : ℝ) / 8) →
        pathError ν σbar T R ω z i l₀ ≤ countThreshold ε₀ h T l₁ i →
        pathError ν σbar T R ω z i c₀ ≤ countThreshold ε₀ h T l₀ i := by
  obtain ⟨C, hC, hperturb⟩ := homogErrorS_add_smooth_skew_sq_le (d := d) hd
  refine ⟨C, hC, ?_⟩
  intro ν ε₀ hν hε hε' h hh T hT R hR ω σbar z i l₁ l₀ c₀ hi hgap hl₀ _ hσ U K hsize hgood
  let t := (3 : ℝ) ^ (-((l₀ - i : ℤ) : ℝ) / 8)
  let a : CoeffField d := fun y ↦ coeffField ν l₀ ω y -
    volumeAverageMat U (fun x ↦ coeffField ν l₀ ω x - coeffField ν i ω x)
  let B := (skewSize (σbar i) i U K).toReal
  let E := countThreshold ε₀ h T l₁ i
  have hlt : l₁ < l₀ := by omega
  have ht : 0 < t := Real.rpow_pos_of_pos three_pos _
  have ht' : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by have : (0 : ℝ) ≤ ((l₀ - i : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ l₀ - i by omega)
        linarith only [this])
  have ⟨hE, hE'⟩ := countThreshold_bounds hε.le hh hT l₁ i
  have hU := rotCube_isDomain hR (pathCentre T i z) i
  have hconv := (isOpenBoundedConvexDomain_rotCube hR (pathCentre T i z) i).2.2
  have hK : IsSkewW2Infty U K := rootNear_isSkewW2Infty _ _ _ _ hconv hU.2.1
  have hvol : 0 < (volume U).toReal := by rw [volume_toReal_rotCube hR]; positivity
  have hskew (x : Vec d) (j k : Fin d) :
      coeffField ν l₀ ω x k j - coeffField ν i ω x k j =
        -(coeffField ν l₀ ω x j k - coeffField ν i ω x j k) := by
    linarith only [coeffField_add_swap ν l₀ ω x j k, coeffField_add_swap ν i ω x j k]
  have ha : IsUniformlyElliptic U a := by
    refine isUniformlyElliptic_rotCube_of_continuousOn hR hν
      ((continuous_coeffField ν l₀ ω).sub continuous_const).continuousOn fun y _ ↦ ?_
    ext j k
    unfold symmPart
    have hJ : volumeAverage U (fun x ↦ coeffField ν l₀ ω x k j - coeffField ν i ω x k j) =
        -volumeAverage U (fun x ↦ coeffField ν l₀ ω x j k - coeffField ν i ω x j k) := by
      rw [show (fun x ↦ coeffField ν l₀ ω x k j - coeffField ν i ω x k j) =
        (fun x ↦ -(coeffField ν l₀ ω x j k - coeffField ν i ω x j k)) from
        funext (fun x ↦ hskew x j k), volumeAverage, volumeAverage, integral_neg, mul_neg]
    change (coeffField ν l₀ ω y j k - _ + (coeffField ν l₀ ω y k j - _)) / 2 =
      ν * (1 : Mat d) j k
    change (coeffField ν l₀ ω y j k -
        volumeAverage U (fun x ↦ coeffField ν l₀ ω x j k - coeffField ν i ω x j k) +
      (coeffField ν l₀ ω y k j -
        volumeAverage U (fun x ↦ coeffField ν l₀ ω x k j - coeffField ν i ω x k j))) / 2 = _
    linarith only [hJ, coeffField_add_swap ν l₀ ω y j k]
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hB : B ≤ C⁻¹ := by
    refine hsize.trans ?_
    calc
      ε₀ / (16 * C) * t ≤ ε₀ / (16 * C) :=
        mul_le_of_le_one_right (by positivity) ht'
      _ ≤ C⁻¹ := by
        rw [div_le_iff₀ (by positivity : 0 < 16 * C)]
        rw [mul_comm 16, inv_mul_cancel_left₀ hc.ne']
        linarith only [hε']
  have he : pathError ν σbar T R ω z i l₀ ≤ 1 :=
    hgood.trans (hE'.trans (by linarith only [hε']))
  have he₀ := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) R
    (pathCentre T i z) i a (σbar i)
  have hpos : 0 < t / 8 := by positivity
  have ht8 : t / 8 ≤ 1 := by linarith only [ht']
  have hp := hperturb hR hU.1.measurableSet hvol (Set.Subset.rfl (s := U)) ha hK hσ
    (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num) hpos ht8 he hB
  have hfield : (fun y ↦ a y + (K y - volumeAverageMat U K)) =
      (fun y ↦ coeffField ν c₀ ω y -
        volumeAverageMat U (fun x ↦ coeffField ν c₀ ω x - coeffField ν i ω x)) := by
    have hiOn (l : ℤ) (j k : Fin d) : IntegrableOn (fun y ↦ coeffField ν l ω y j k) U :=
      (((continuous_coeffField ν l ω).matrix_elem j k).continuousOn.integrableOn_compact
        hU.2.1.isCompact_closure).mono_set subset_closure
    funext y j k
    simp only [a, K, Matrix.add_apply, Matrix.sub_apply, volumeAverageMat, volumeAverage]
    rw [integral_sub (hiOn l₀ j k) (hiOn i j k), integral_sub (hiOn c₀ j k) (hiOn l₀ j k),
      integral_sub (hiOn c₀ j k) (hiOn i j k)]
    ring
  rw [hfield] at hp
  have hp' : pathError ν σbar T R ω z i c₀ ^ 2 ≤
      (1 + t / 8 + C * B) * E ^ 2 + C * (t / 8)⁻¹ * B ^ 2 :=
    hp.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he₀ hgood 2) (show 0 ≤ 1 + t / 8 + C * B from
        add_nonneg (by positivity) (mul_nonneg hc.le ENNReal.toReal_nonneg))) _)
  have hpar₀ := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) R (pathCentre T i z) i
    (fun y ↦ coeffField ν c₀ ω y -
      volumeAverageMat U (fun x ↦ coeffField ν c₀ ω x - coeffField ν i ω x)) (σbar i)
  exact (countA_threshold_arithmetic hC hε hε' ENNReal.toReal_nonneg ht hsize
    hE hE' hpar₀ hp').trans (countThreshold_add_parent_le hε.le hl₀ hgap hlt hi)

end AnomalousScaling.Root
