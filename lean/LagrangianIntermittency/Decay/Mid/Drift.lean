module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The drift of the shells above a cell scale (Proposition 4.8, Step 4)

`sections/12-decay.tex:40-44`. On a cube `V` of scale `k`, the field `h = k_m - k_k` is the sum of
the shells `k < j ≤ m`. Its derivative, and its distance to the average `(h)_V`, are controlled by
`W = ∑_{k<j≤m} 3^{-(1-γ)(j-k)} M_j(V)`, where `M_j(V)` is the size of the shell `j_j` on `V`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- `W = ∑_{k<j≤m} 3^{-(1-γ)(j-k)} M_j(S)`, the weighted size of the shells above the scale `k`. -/
@[expose] noncomputable def lldec2b_weight (γ : ℝ) (k m : ℤ) (S : Set (Vec d))
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ j ∈ Finset.Ioc k m,
    ENNReal.ofReal ((3 : ℝ) ^ (-(1 - γ) * ((j : ℝ) - k))) * Root.shellSize γ j S (ω j)

/-- `W` is measurable in the shells. -/
theorem lldec2b_measurable_weight (γ : ℝ) (k m : ℤ) (S : Set (Vec d)) :
    Measurable (lldec2b_weight γ k m S) :=
  Finset.measurable_sum _ fun j _ ↦
    ((Root.measurable_shellSize γ j S).comp (measurable_pi_apply j)).const_mul _

private theorem lldec2b_hasFDerivAt_entry (j : ShellField d) (z : Vec d) (a b : Fin d) :
    HasFDerivAt (fun z ↦ j z a b)
      ((ContinuousLinearMap.proj b).comp
        ((ContinuousLinearMap.proj a).comp (ShellField.deriv j z))) z :=
  hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 (ShellField.hasFDerivAt j z) a) b

/-- One entry of one derivative of one shell, in terms of its size on a set. -/
private theorem lldec2b_entry_le (γ : ℝ) (j : ℤ) {S : Set (Vec d)} {z : Vec d} (hz : z ∈ S)
    (ξ : ShellField d) (a b n : Fin d) :
    ENNReal.ofReal |(ShellField.deriv ξ z (basisVec n)) a b| ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((γ - 1) * j)) * Root.shellSize γ j S ξ := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ j := zpow_pos three_pos _
  have hn : vecNorm (basisVec n : Vec d) ≤ 1 := by
    simp [vecNorm, basisVec]
  have h1 : |(ShellField.deriv ξ z (basisVec n)) a b| ≤
      ShellField.matrixDerivativeNorm (ShellField.deriv ξ z) :=
    (abs_entry_le_matrixOperatorNorm _ a b).trans
      (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ hn)
  have h2 : (3 : ℝ) ^ j * |(ShellField.deriv ξ z (basisVec n)) a b| ≤
      Root.shellWeight j ξ z := by
    refine (mul_le_mul_of_nonneg_left h1 h3.le).trans ?_
    have a0 : 0 ≤ matrixOperatorNorm (ξ z) := by
      unfold matrixOperatorNorm
      exact norm_nonneg _
    have a2 : 0 ≤ (3 : ℝ) ^ (2 * j) *
        ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv ξ z) :=
      mul_nonneg (zpow_nonneg zero_le_three _)
        (ShellField.matrixSecondDerivativeNorm_nonneg _)
    unfold Root.shellWeight
    linarith
  have e : (3 : ℝ) ^ ((γ - 1) * j) * (3 : ℝ) ^ (-(γ * j)) * (3 : ℝ) ^ j = 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
      show (γ - 1) * j + -(γ * j) + (j : ℝ) = 0 by ring, Real.rpow_zero]
  have h4 : |(ShellField.deriv ξ z (basisVec n)) a b| ≤
      (3 : ℝ) ^ ((γ - 1) * j) * ((3 : ℝ) ^ (-(γ * j)) * Root.shellWeight j ξ z) := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg zero_le_three _)) (Real.rpow_nonneg zero_le_three _))
    linear_combination (-|(ShellField.deriv ξ z (basisVec n)) a b|) * e
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
    ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
  exact mul_le_mul_right (mul_le_mul_right (le_iSup₂ (f := fun x (_ : x ∈ S) ↦
    ENNReal.ofReal (Root.shellWeight j ξ x)) z hz) _) _

/-- On the event `W ≤ ζ`: `∑_{k<j≤m} |∂_n (j_j)_{ab}| ≤ 3^{(γ-1)k} ζ` on `S`. -/
private theorem lldec2b_sum_entry_le (γ : ℝ) (k m : ℤ) {S : Set (Vec d)} {z : Vec d}
    (hz : z ∈ S) {ω : ℤ → ShellField d} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hW : lldec2b_weight γ k m S ω ≤ ENNReal.ofReal ζ) (a b n : Fin d) :
    ∑ j ∈ Finset.Ioc k m, |(ShellField.deriv (ω j) z (basisVec n)) a b| ≤
      (3 : ℝ) ^ ((γ - 1) * k) * ζ := by
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ ((γ - 1) * k) := Real.rpow_nonneg zero_le_three _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h3 hζ),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, ENNReal.ofReal_mul h3]
  refine le_trans ?_ (mul_le_mul_right hW _)
  rw [lldec2b_weight, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ (lldec2b_entry_le γ j hz (ω j) a b n).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul h3, ← Real.rpow_add three_pos]
  congr 3
  ring

/-- **The drift on a cell** (12:42-44). The field `h = ∑_{k<j≤m} j_j`, which is `a_m - a_k` on
`LowerTailGood`, is `C¹` and antisymmetric, and on a cube `V = x + □_k` with `W(V) ≤ ζ` one has
`|h - (h)_V| ≤ d 3^{γk} ζ` and `|∇h| ≤ 3^{-k} 3^{γk} ζ` entrywise on `V`. -/
theorem lldec2b_drift (ν γ : ℝ) {k m : ℤ} (hkm : k ≤ m) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) :
    let h : Vec d → Mat d := fun z ↦ ∑ j ∈ Finset.Ioc k m, ω j z
    (∀ a b, ContDiff ℝ 1 fun z ↦ h z a b) ∧ (∀ z, matTranspose (h z) = -h z) ∧
      ∀ (x : Vec d) (ζ : ℝ), 0 ≤ ζ → lldec2b_weight γ k m (cube x k) ω ≤ ENNReal.ofReal ζ →
        (∀ z ∈ cube x k, ∀ a b,
          |h z a b - Root.rootCutoffShift ν 1 x k m ω a b| ≤ d * (3 : ℝ) ^ (γ * k) * ζ) ∧
        ∀ z ∈ cube x k, ∀ a b n,
          |fderiv ℝ (fun z ↦ h z a b) z (basisVec n)| ≤
            (3 : ℝ) ^ (-k) * ((3 : ℝ) ^ (γ * k) * ζ) := by
  intro h
  have hh (z : Vec d) : h z = coeffField ν m ω z - coeffField ν k ω z :=
    (LocalStability.coeffField_sub_coeffField hω hkm).symm
  have happ (a b : Fin d) (z : Vec d) : h z a b = ∑ j ∈ Finset.Ioc k m, ω j z a b := by
    simp only [h, Matrix.sum_apply]
  have hc (a b : Fin d) : ContDiff ℝ 1 fun z ↦ h z a b := by
    simp only [happ]
    exact ContDiff.sum fun j _ ↦ contDiff_pi.1 (contDiff_pi.1
      ((ShellField.contDiff_two (ω j)).of_le one_le_two) a) b
  have hder (a b n : Fin d) (z : Vec d) : fderiv ℝ (fun z ↦ h z a b) z (basisVec n) =
      ∑ j ∈ Finset.Ioc k m, (ShellField.deriv (ω j) z (basisVec n)) a b := by
    simp only [happ]
    rw [(HasFDerivAt.fun_sum fun j _ ↦ lldec2b_hasFDerivAt_entry (ω j) z a b).fderiv,
      _root_.sum_apply]
    rfl
  refine ⟨hc, fun z ↦ ?_, fun x ζ hζ hW ↦ ?_⟩
  · ext a b
    change h z b a = -(h z a b)
    simp only [happ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (ω j).skew_entry z b a
  set B := (3 : ℝ) ^ ((γ - 1) * k) * ζ with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg zero_le_three _) hζ
  have hbound (z : Vec d) (hz : z ∈ cube x k) (a b n : Fin d) :
      |fderiv ℝ (fun z ↦ h z a b) z (basisVec n)| ≤ B := by
    rw [hder]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (lldec2b_sum_entry_le γ k m hz hζ hW a b n)
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have e3 : B = (3 : ℝ) ^ (-k) * ((3 : ℝ) ^ (γ * k) * ζ) := by
    rw [hB, ← mul_assoc, ← Real.rpow_intCast, ← Real.rpow_add three_pos]
    congr 2
    push_cast
    ring
  have hconv : Convex ℝ (cube x k) := by
    have e : cube x k = Metric.ball x ((3 : ℝ) ^ k / 2) := by
      ext y
      rw [Metric.mem_ball, dist_eq_norm]
      exact mem_cube_iff_norm_sub_lt
    rw [e]
    exact convex_ball _ _
  have hosc (a b : Fin d) {z w : Vec d} (hz : z ∈ cube x k) (hw : w ∈ cube x k) :
      |h z a b - h w a b| ≤ d * (3 : ℝ) ^ (γ * k) * ζ := by
    have hop (y : Vec d) (hy : y ∈ cube x k) :
        ‖fderiv ℝ (fun z ↦ h z a b) y‖ ≤ d * B := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hB0)
        fun v ↦ ?_
      set L := fderiv ℝ (fun z ↦ h z a b) y with hL
      have ev : L v = ∑ n, v n * L (basisVec n) := by
        conv_lhs => rw [pi_eq_sum_univ' v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        congr 2
      rw [ev]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖v‖ * B)
        fun n _ ↦ ?_).trans_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v n) (hbound y hy a b n) (norm_nonneg _)
          (norm_nonneg _)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    have hm := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hc a b).differentiable one_ne_zero y) hop hw hz
    rw [Real.norm_eq_abs] at hm
    have hzw : ‖z - w‖ ≤ (3 : ℝ) ^ k := by
      have a1 := mem_cube_iff_norm_sub_lt.1 hz
      have a2 := mem_cube_iff_norm_sub_lt.1 hw
      have := norm_sub_le_norm_sub_add_norm_sub z x w
      rw [norm_sub_rev x w] at this
      linarith
    refine hm.trans ((mul_le_mul_of_nonneg_left hzw (mul_nonneg (Nat.cast_nonneg _) hB0)).trans_eq
      ?_)
    rw [e3, zpow_neg]
    field_simp
  refine ⟨fun z hz a b ↦ ?_, fun z hz a b n ↦ (hbound z hz a b n).trans_eq e3⟩
  have hV : IsOpenBoundedConvexDomain (cube x k) := (compare_cube_domain x k).1
  have hfin : volume (cube x k) < ⊤ := hV.isBoundedDomain.isBounded.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (cube x k)) := isFiniteMeasure_restrict.2 hfin.ne
  have hpos : 0 < volume (cube x k) := hV.isOpen.measure_pos volume ⟨z, hz⟩
  have hvol : 0 < (volume (cube x k)).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hint : IntegrableOn (fun w ↦ h w a b) (cube x k) :=
    ((hc a b).continuous.continuousOn.integrableOn_compact
      hV.isBoundedDomain.isBounded.isCompact_closure).mono_set subset_closure
  have es : Root.rootCutoffShift ν 1 x k m ω a b =
      (volume (cube x k)).toReal⁻¹ * ∫ w in cube x k, h w a b := by
    simp only [Root.rootCutoffShift, ite_eq_left hkm, compare_rotCube_one, hh]
    rfl
  have e : h z a b - Root.rootCutoffShift ν 1 x k m ω a b =
      (volume (cube x k)).toReal⁻¹ * ∫ w in cube x k, (h z a b - h w a b) := by
    rw [es, integral_sub (integrable_const _) hint, setIntegral_const, smul_eq_mul,
      Measure.real, mul_sub, inv_mul_cancel_left₀ hvol.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hvol), inv_mul_le_iff₀ hvol]
  refine (Real.norm_eq_abs _).symm.trans_le ((norm_setIntegral_le_of_norm_le_const hfin
    fun w hw ↦ ?_).trans_eq (mul_comm _ _))
  exact (Real.norm_eq_abs _).trans_le (hosc a b hz hw)

end LagrangianIntermittency.Decay
