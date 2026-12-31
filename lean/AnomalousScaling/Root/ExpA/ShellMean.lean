module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Root.Near.Family
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Bounds for shell averages and their differences -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem expA_closedBall_cover (d : ℕ) (A : ℝ) :
    ∃ n : ℕ, ∀ (p : Vec d) (j k : ℤ), j ≤ k → ∃ z : Fin n → Vec d,
      Metric.closedBall p (A * (3 : ℝ) ^ j) ⊆ ⋃ a, closure (cube (z a) k) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (A + 1)
  let Z := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N
  refine ⟨Z.card, fun p j k hjk ↦ ?_⟩
  let z (w : Fin d → ℤ) := p + (3 : ℝ) ^ j • fun a ↦ (w a : ℝ)
  refine ⟨fun i ↦ z (Z.equivFin.symm i).1, fun x hx ↦ ?_⟩
  have hj : 0 < (3 : ℝ) ^ j := zpow_pos three_pos _
  let w (a : Fin d) : ℤ := round ((x a - p a) / (3 : ℝ) ^ j)
  have hr a := abs_sub_round ((x a - p a) / (3 : ℝ) ^ j)
  have hx' : ‖x - p‖ ≤ A * (3 : ℝ) ^ j := Metric.mem_closedBall.1 hx
  have hw : w ∈ Z := by
    refine Fintype.mem_piFinset.2 fun a ↦ Finset.mem_Icc.2 ?_
    have hb : |(x a - p a) / (3 : ℝ) ^ j| ≤ A := by
      rw [abs_div, abs_of_pos hj, div_le_iff₀ hj]
      exact (norm_le_pi_norm (x - p) a).trans hx'
    have h₁ := abs_le.1 hb
    have h₂ := abs_le.1 (hr a)
    have hlow : -(N : ℝ) ≤ (w a : ℝ) := by dsimp only [w]; linarith only [h₁.1, h₂.2, hN]
    have hhigh : (w a : ℝ) ≤ N := by dsimp only [w]; linarith only [h₁.2, h₂.1, hN]
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
  refine Set.mem_iUnion.2 ⟨Z.equivFin ⟨w, hw⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hball : cube (z w) k = Metric.ball (z w) ((3 : ℝ) ^ k / 2) := by
    ext y
    rw [Metric.mem_ball, dist_eq_norm, mem_cube_iff_norm_sub_lt]
  rw [hball, closure_ball _ (by positivity), Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
  change |x a - z w a| ≤ _
  rw [show x a - z w a = (3 : ℝ) ^ j * ((x a - p a) / (3 : ℝ) ^ j - w a) by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring, abs_mul, abs_of_pos hj]
  refine (mul_le_mul_of_nonneg_left (hr a) hj.le).trans ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hjk) zero_le_two

/-- At every scale k ≥ j, the normalized shell size on a box of radius A 3^j has uniformly
Gaussian moment growth, with the constant depending on d and A. -/
theorem eLpNorm_shellSize_box_le (d : ℕ) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (p : Vec d) (j k : ℤ), j ≤ k →
      ∀ q : ℝ, 1 ≤ q →
        eLpNorm (fun ω : ℤ → ShellField d ↦
          shellSize M.gamma k (Metric.closedBall p (A * (3 : ℝ) ^ j)) (ω k))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
  obtain ⟨Cs, hCs, hs⟩ := eLpNorm_shellSize_le
  obtain ⟨n, hn⟩ := expA_closedBall_cover d A
  refine ⟨Cs * (1 + Real.sqrt (Real.log (1 + n))), ?_, ?_⟩
  · exact le_mul_of_one_le_right (zero_le_one.trans hCs)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) |>.trans' hCs
  intro M p j k hjk q hq
  obtain ⟨z, hz⟩ := hn p j k hjk
  refine (hs d M k _ n z hz q hq).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hCs)
  rw [add_mul, one_mul]
  exact add_le_add_right (le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq)) _

private noncomputable def expA_operator (d : ℕ) :
    Mat d →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
      map_add' := map_add _
      map_smul' := fun c A ↦ map_smul _ c A }

private theorem expA_norm_average_sub_le {Q : Set (Vec d)} (hQ : (volume Q).toReal ≠ 0)
    {f : Vec d → Mat d} (hf : IntegrableOn f Q volume) (a : Mat d) {M : ℝ}
    (h : ∀ y ∈ Q, matrixOperatorNorm (f y - a) ≤ M) :
    matrixOperatorNorm (volumeAverageMat Q f - a) ≤ M := by
  have hQf : volume Q ≠ ∞ := fun he ↦ hQ (he ▸ ENNReal.toReal_top)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQf
  have hvol : 0 < (volume Q).toReal := lt_of_le_of_ne (by positivity) hQ.symm
  have havg : volumeAverageMat Q f = (volume Q).toReal⁻¹ • ∫ x in Q, f x := by
    ext i j
    exact congrArg ((volume Q).toReal⁻¹ * ·)
      (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).integral_comp_comm hf)
  have he : volumeAverageMat Q f - a = (volume Q).toReal⁻¹ • ∫ x in Q, (f x - a) := by
    rw [integral_sub hf (integrable_const a), setIntegral_const, smul_sub, measureReal_def,
      inv_smul_smul₀ hQ, havg]
  let L := expA_operator d
  change ‖L (volumeAverageMat Q f - a)‖ ≤ M
  rw [he, map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hvol.le, inv_mul_le_iff₀ hvol,
    mul_comm ((volume Q).toReal)]
  have hs : IntegrableOn (fun x ↦ f x - a) Q volume := hf.sub (integrable_const a)
  exact (congrArg norm (L.integral_comp_comm hs)).symm.trans_le
    (norm_setIntegral_le_of_norm_le_const hQf.lt_top h)

private theorem expA_shellSize_finite (γ : ℝ) (k : ℤ) {S : Set (Vec d)}
    (hS : IsCompact S) (j : ShellField d) : shellSize γ k S j ≠ ∞ := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn (AnomalousScaling.Root.rootContinuous_shellWeight k j).continuousOn
  have h := iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hA y hy))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

private theorem expA_shellWeight_le_size (γ : ℝ) (k : ℤ) {S : Set (Vec d)}
    (hS : IsCompact S) (j : ShellField d) {x : Vec d} (hx : x ∈ S) :
    shellWeight k j x ≤ (3 : ℝ) ^ (γ * k) * (shellSize γ k S j).toReal := by
  have h₀ : 0 < (3 : ℝ) ^ (-γ * (k : ℝ)) := Real.rpow_pos_of_pos three_pos _
  have h := ENNReal.toReal_mono (expA_shellSize_finite γ k hS j) (show
      ENNReal.ofReal ((3 : ℝ) ^ (-γ * (k : ℝ))) * ENNReal.ofReal (shellWeight k j x) ≤
        shellSize γ k S j from by
          rw [shellSize, neg_mul]
          exact mul_le_mul_right
            (le_iSup₂_of_le (f := fun y (_ : y ∈ S) ↦ ENNReal.ofReal (shellWeight k j y)) x hx le_rfl) _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h₀.le, ENNReal.toReal_ofReal (by
    unfold shellWeight
    exact add_nonneg (add_nonneg (matrixOperatorNorm_nonneg _) (mul_nonneg
      (zpow_nonneg zero_le_three _) (matrixDerivativeNorm_nonneg _))) (mul_nonneg
      (zpow_nonneg zero_le_three _) (matrixSecondDerivativeNorm_nonneg _)))] at h
  rw [neg_mul, Real.rpow_neg zero_le_three, inv_mul_le_iff₀ (Real.rpow_pos_of_pos three_pos _)] at h
  exact h

private theorem expA_shell_oscillation (j : ShellField d) {S : Set (Vec d)} (hS : Convex ℝ S)
    {M : ℝ} (hM : ∀ z ∈ S, matrixDerivativeNorm (ShellField.deriv j z) ≤ M)
    {v w : Vec d} (hv : v ∈ S) (hw : w ∈ S) :
    matrixOperatorNorm (j v - j w) ≤ M * vecNorm (v - w) := by
  let L := expA_operator d
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, w + t • (v - w) ∈ S :=
    fun t ht ↦ hS.add_smul_sub_mem hw hv ht
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ L (j (w + t • (v - w))))
      (L (ShellField.deriv j (w + t • (v - w)) (v - w))) (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ w + s • (v - w)) (v - w) t := by
      simpa using ((hasDerivAt_id t).smul_const (v - w)).const_add w
    exact (L.hasFDerivAt.comp_hasDerivAt t
      ((j.hasFDerivAt _).comp_hasDerivAt t hpath)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖L (ShellField.deriv j (w + t • (v - w)) (v - w))‖ ≤ M * vecNorm (v - w) :=
    fun t ht ↦
      (Provider.Stream.matrixOperatorNorm_apply_le_matrixDerivativeNorm_mul_vecNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM _ (hmem t ⟨ht.1, ht.2.le⟩)) (vecNorm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  change ‖L (j v - j w)‖ ≤ _
  rwa [map_sub]

/-- The norm of one shell average is bounded by the value part of the shell size. -/
theorem norm_shell_average_le {Q S : Set (Vec d)} (hQ : (volume Q).toReal ≠ 0)
    (hQS : Q ⊆ S) (hS : IsCompact S) (γ : ℝ) (k : ℤ) (j : ShellField d) :
    matrixOperatorNorm (volumeAverageMat Q (fun x ↦ j x)) ≤
      (3 : ℝ) ^ (γ * k) * (shellSize γ k S j).toReal := by
  have hint := (j.1.1.continuous.continuousOn.integrableOn_compact (μ := volume) hS).mono_set hQS
  simpa only [sub_zero] using expA_norm_average_sub_le hQ hint 0 fun x hx ↦ by
    rw [sub_zero]
    refine le_trans ?_ (expA_shellWeight_le_size γ k hS j (hQS hx))
    unfold shellWeight
    exact (le_add_of_nonneg_right (mul_nonneg (zpow_nonneg zero_le_three _)
      (matrixDerivativeNorm_nonneg _))).trans (le_add_of_nonneg_right
        (mul_nonneg (zpow_nonneg zero_le_three _) (matrixSecondDerivativeNorm_nonneg _)))

/-- In a common box, subtracting two averages gains a derivative of the shell. -/
theorem norm_shell_average_diff_le {Q G : Set (Vec d)} (hQ : (volume Q).toReal ≠ 0)
    (hG : (volume G).toReal ≠ 0) {p : Vec d} {r : ℝ} (hr : 0 ≤ r)
    (hQS : Q ⊆ Metric.closedBall p r) (hGS : G ⊆ Metric.closedBall p r)
    (γ : ℝ) (k : ℤ) (j : ShellField d) :
    matrixOperatorNorm (volumeAverageMat Q (fun x ↦ j x) - volumeAverageMat G (fun x ↦ j x)) ≤
      2 * (Real.sqrt d * r) * ((3 : ℝ) ^ (γ * k) / (3 : ℝ) ^ k) *
        (shellSize γ k (Metric.closedBall p r) j).toReal := by
  let S := Metric.closedBall p r
  let D := (3 : ℝ) ^ (γ * k) * (shellSize γ k S j).toReal / (3 : ℝ) ^ k
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hp : p ∈ S := Metric.mem_closedBall_self hr
  have hD (x : Vec d) (hx : x ∈ S) : matrixDerivativeNorm (ShellField.deriv j x) ≤ D := by
    apply (le_div_iff₀ (zpow_pos three_pos _)).2
    rw [mul_comm]
    refine le_trans ?_ (expA_shellWeight_le_size γ k (isCompact_closedBall _ _) j hx)
    unfold shellWeight
    exact (le_add_of_nonneg_left (matrixOperatorNorm_nonneg _)).trans (le_add_of_nonneg_right
      (mul_nonneg (zpow_nonneg zero_le_three _) (matrixSecondDerivativeNorm_nonneg _)))
  have hosc (x : Vec d) (hx : x ∈ S) : matrixOperatorNorm (j x - j p) ≤ D * (Real.sqrt d * r) :=
    (expA_shell_oscillation j (convex_closedBall _ _) hD hx hp).trans
      (mul_le_mul_of_nonneg_left ((Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hx) (Real.sqrt_nonneg _))) hD0)
  have hint := j.1.1.continuous.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall p r)
  have h₁ := expA_norm_average_sub_le hQ (hint.mono_set hQS) (j p) fun x hx ↦ hosc x (hQS hx)
  have h₂ := expA_norm_average_sub_le hG (hint.mono_set hGS) (j p) fun x hx ↦ hosc x (hGS hx)
  let L := expA_operator d
  change ‖L (_ - _)‖ ≤ _
  rw [show volumeAverageMat Q (fun x ↦ j x) - volumeAverageMat G (fun x ↦ j x) =
    (volumeAverageMat Q (fun x ↦ j x) - j p) - (volumeAverageMat G (fun x ↦ j x) - j p) by abel,
    map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp only [D, S]; ring))

end AnomalousScaling.Root
