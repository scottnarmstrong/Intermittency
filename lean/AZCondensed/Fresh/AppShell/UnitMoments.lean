module

public import AZCondensed.Fresh.AppShell.PointLaw
public import AZCondensed.Fresh.AppShell.KernelTest
import AZCondensed.Fresh.AppShell.Mollification
public import AZCondensed.Fresh.Sums.Kernel
public import AZCondensed.Prelim.AffineFit.ShellMoment
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The unit-shell value estimate obtained from its mollifier representation. -/

public section

open MeasureTheory Homogenization Set
open Homogenization.Book.Ch02
open AZCondensed.Fresh.RealMoment AZCondensed.Fresh.Sums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

theorem shell_grad_div_entry_eq (j : ShellField d) (i k : Fin d) (y : Vec d) :
    shellGradDiv j y i k =
      ∑ l : Fin d, euclideanCoordSecondDeriv l i
        (fun t ↦ matVecMul (j t) (Pi.single k 1) l) y := by
  unfold shellGradDiv
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hforce : (fun t ↦ matVecMul (j t) (Pi.single k 1) l) = fun t ↦ j t l k := by
    funext t
    change ((j t).mulVec (Pi.single k 1)) l = _
    rw [Matrix.mulVec_single_one]
    rfl
  let L : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ l k).toContinuousLinearMap
  have he (v : Fin d) : basisVec v = (Pi.single v 1 : Vec d) := by
    ext a
    simp [basisVec_apply, Pi.single_apply, eq_comm]
  have hder : euclideanCoordDeriv l (fun t ↦ j t l k) = fun t ↦ j.deriv t (basisVec l) l k := by
    funext t
    change fderiv ℝ (fun s ↦ L (j s)) t (basisVec l) = _
    exact congrArg (fun A : Vec d →L[ℝ] ℝ ↦ A (basisVec l))
      (L.hasFDerivAt.comp t (j.hasFDerivAt t)).fderiv
  let P : ShellField.MatrixDerivative d →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.apply ℝ (Mat d) (basisVec l))
  rw [hforce]
  change _ = euclideanCoordDeriv i (euclideanCoordDeriv l (fun t ↦ j t l k)) y
  rw [hder]
  change _ = fderiv ℝ (fun t ↦ P (j.deriv t)) y (basisVec i)
  have hh := congrArg (fun A : Vec d →L[ℝ] ℝ ↦ A (basisVec i))
    (P.hasFDerivAt.comp y (j.deriv_hasFDerivAt y)).fderiv
  conv_lhs => rw [← he i, ← he l]
  exact hh.symm

private theorem shell_zero_normalized_sup_nonneg (γ : ℝ) (x : Vec d) (j : ShellField d) :
    0 ≤ Prelim.shellNormalizedSup γ 0 x 0 j := by
  unfold Prelim.shellNormalizedSup
  refine mul_nonneg (by positivity) (Real.iSup_nonneg fun _ ↦ ?_)
  exact add_nonneg
    (add_nonneg (matrixOperatorNorm_nonneg _) (mul_nonneg (by positivity)
      (ShellField.matrixDerivativeNorm_nonneg _)))
    (mul_nonneg (by positivity) (ShellField.matrixSecondDerivativeNorm_nonneg _))

private theorem shell_correction_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (j : ShellField d) (x : Vec d) (i k : Fin d) (b : ℝ), 0 < b → b ≤ 1 →
      let ψ := radialMollifierPrimitive (radialKernelScaled d (1 / 16))
      let F := fun y ↦ shellGradDiv j y i k
      |∫ r in (0 : ℝ)..b, r * ∫ v : Vec d, F (x - r • v) * ψ (toEuc v)| ≤
        C * Prelim.shellNormalizedSup γ 0 x 0 j := by
  obtain ⟨C, hC, hbound⟩ := radial_kernel_convolution_bound d hd
  refine ⟨C, hC, ?_⟩
  intro γ j x i k b hb hb1 ψ F
  let A := Prelim.shellNormalizedSup γ 0 x 0 j
  have hA := shell_zero_normalized_sup_nonneg γ x j
  rw [← Real.norm_eq_abs]
  have h (r : ℝ) (hr : r ∈ Set.uIoc (0 : ℝ) b) :
      ‖r * ∫ v : Vec d, F (x - r • v) * ψ (toEuc v)‖ ≤ C * A := by
    rw [uIoc_of_le hb.le] at hr
    have h0 := hr.1
    let P := mollifierDilate ψ r
    let W (v : EuclideanSpace ℝ (Fin d)) := P v • shellGradDiv j (x - WithLp.ofLp v)
    obtain ⟨_, _, hW, _, _, hB, _, _⟩ := hbound γ j r h0 (hr.2.trans hb1) x
    change Integrable W volume at hW
    change r * matrixOperatorNorm (∫ v, W v) ≤ C * r * A at hB
    let L : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
    have hpair : (∫ v : Vec d, F (x - r • v) * ψ (toEuc v)) = L (∫ v, W v) := by
      refine (integral_shell_dilated_kernel ψ F x h0).symm.trans ?_
      refine Eq.trans ?_ (L.integral_comp_comm hW)
      have htrans : (∫ y : Vec d, L (W (toEuc (x - y)))) = ∫ v, L (W v) := by
        let g (y : Vec d) := L (W (toEuc y))
        have hh := (integral_sub_right_eq_self (fun y ↦ g (-y)) x).trans (integral_neg_eq_self g volume)
        have hLp := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
          (MeasurableEquiv.toLp 2 (Vec d)).measurableEmbedding (fun v ↦ L (W v))
        have hshift : (∫ y : Vec d, L (W (toEuc (x - y)))) = ∫ y, g y := by
          simpa only [g, neg_sub] using hh
        exact hshift.trans hLp
      refine Eq.trans ?_ htrans
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        change F y * P (toEuc (x - y)) = L (P (toEuc (x - y)) • shellGradDiv j (x - (x - y)))
        simp only [sub_sub_cancel, map_smul, F, L, smul_eq_mul]
        exact mul_comm _ _
    rw [hpair, norm_mul, Real.norm_of_nonneg h0.le]
    change r * ‖(∫ v, W v) i k‖ ≤ C * A
    rw [Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left (abs_entry_le_matrixOperatorNorm _ i k) h0.le).trans hB).trans
      (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hr.2.trans hb1) hC.le) hA)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [sub_zero, abs_of_pos hb] at hnorm
  exact hnorm.trans (by nlinarith only [mul_nonneg (mul_nonneg hC.le hA) (sub_nonneg.2 hb1)])

theorem shell_unit_sup_memLp (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (x : Vec d) (q : ℝ), 1 ≤ q →
      MemLp (fun w : ℤ → ShellField d ↦ Prelim.shellNormalizedSup γ 0 x 0 (w 0))
        (ENNReal.ofReal q) M.P.toMeasure ∧
        eLpNorm (fun w : ℤ → ShellField d ↦ Prelim.shellNormalizedSup γ 0 x 0 (w 0))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
  obtain ⟨C, hC, hm⟩ := Prelim.shellNormalizedSup_unit_moment d
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM x q hq
  let X (w : ℤ → ShellField d) := Prelim.shellNormalizedSup γ 0 x 0 (w 0)
  have hX0 (w : ℤ → ShellField d) : 0 ≤ X w := shell_zero_normalized_sup_nonneg γ x (w 0)
  have hXm : AEStronglyMeasurable X M.P.toMeasure := by
    have h := (hm M γ cstar hM 0 x 1 le_rfl).1
    change Integrable (fun w ↦ (X w) ^ (1 : ℝ)) M.P.toMeasure at h
    simpa only [Real.rpow_one] using h.aestronglyMeasurable
  obtain ⟨hi, hle⟩ := hm M γ cstar hM 0 x q hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hX : MemLp X (ENNReal.ofReal q) M.P.toMeasure := by
    apply (integrable_norm_rpow_iff hXm hp0 ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hX0 _)] using hi
  refine ⟨hX, ?_⟩
  rw [← ofReal_lpNorm hX, lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hXm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hX0 _), ← one_div] using hle

variable [NeZero d]

/-- The order-zero value estimate in the unit-shell case, entry by entry. -/
theorem one_shell_tensor_at_unit_entry_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m : ℕ) (x : cube z (m : ℤ))
        (b : ℝ), 0 < b → b ≤ 1 → euclideanBall x.1 (b * (3 / 32)) ⊆ cube z (m : ℤ) →
      ∀
        (i k : Fin d) (q : ℝ), 1 ≤ q →
      let X := fun (w : ℤ → ShellField d) ↦ oneShellTensorAt z (m : ℤ) (w 0) x i k
      MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
        eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal ((C * lpNorm (mollifierDilate (radialKernelScaled d (1 / 16)) b) 2 volume + A) * Real.sqrt q) := by
  obtain ⟨C, hC, htest⟩ := one_shell_tensor_kernel_test_moment d hd
  obtain ⟨B, hB, hcorr⟩ := shell_correction_bound d (by omega)
  obtain ⟨A, hA, hs⟩ := shell_unit_sup_memLp d
  refine ⟨C, B * A, hC, mul_pos hB hA, ?_⟩
  intro M γ cstar hM z m x b hb hb1 hx i k q hq X
  let φ := radialKernelScaled d (1 / 16)
  let ψ := radialMollifierPrimitive φ
  let K := mollifierDilate φ b
  have hK : K = radialKernelScaled d (b * (1 / 16)) := by
    funext y
    simp only [K, φ, mollifierDilate, radialKernelScaled_apply, zpow_neg, zpow_natCast,
      mul_pow, mul_inv_rev, smul_smul]
    ring
  have hφ : MemLp K 2 volume := hK ▸
    (radialKernelScaled_continuous d).memLp_of_hasCompactSupport
      (radialKernelScaled_hasCompactSupport d (by positivity : 0 < b * (1 / 16 : ℝ)))
  let μ := M.P.toMeasure
  let p := ENNReal.ofReal q
  let Y (w : ℤ → ShellField d) := ∫ y in cube z (m : ℤ),
    K (toEuc (x.1 - y)) * oneShellTensor z (m : ℤ) (w 0) y i k
  let Z (w : ℤ → ShellField d) := X w - Y w
  let W (w : ℤ → ShellField d) := Prelim.shellNormalizedSup γ 0 x.1 0 (w 0)
  obtain ⟨hY, hYb⟩ := htest M γ cstar hM z m K hφ x.1 i k q hq
  obtain ⟨hW, hWb⟩ := hs M γ cstar hM x.1 q hq
  have hZm : AEStronglyMeasurable Z μ := by
    have hXm : AEStronglyMeasurable X μ := ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp
      ((measurable_one_shell_tensor_at z (m : ℤ) x).comp (ShellField.measurable_shellCoordinate 0)))).aestronglyMeasurable
    exact hXm.sub hY.aestronglyMeasurable
  have hZb (w : ℤ → ShellField d) : ‖Z w‖ ≤ B * W w := by
    rw [Real.norm_eq_abs]
    have h := one_shell_tensor_at_eq_mollification z (m : ℤ) (w 0) x i k hb hx
    dsimp only at h
    simp_rw [← shell_grad_div_entry_eq, mul_comm (oneShellTensor z (m : ℤ) (w 0) _ i k)] at h
    change X w = Y w + (∫ r in (0 : ℝ)..b, r * ∫ v : Vec d,
      shellGradDiv (w 0) (x.1 - r • v) i k * ψ (toEuc v)) at h
    change |X w - Y w| ≤ _
    rw [h, add_sub_cancel_left]
    exact hcorr γ (w 0) x.1 i k b hb hb1
  have hZ : MemLp Z p μ := (hW.const_mul B).mono' hZm (.of_forall hZb)
  have hX : X = Y + Z := by
    funext w
    change X w = Y w + (X w - Y w)
    abel
  have hp : 1 ≤ p := by simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hZnorm : eLpNorm Z p μ ≤ ENNReal.ofReal B * ENNReal.ofReal (A * Real.sqrt q) := by
    refine (eLpNorm_mono_real hZm hZb).trans ?_
    change eLpNorm (B • W) p μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hB.le]
    exact mul_le_mul_right hWb _
  rw [hX]
  refine ⟨hY.add hZ, ?_⟩
  refine (eLpNorm_add_le hp).trans ((add_le_add hYb hZnorm).trans_eq ?_)
  rw [← ofReal_lpNorm hφ, ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.sqrt_nonneg q)), ← ENNReal.ofReal_mul hB.le,
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg q)) lpNorm_nonneg)
      (mul_nonneg hB.le (mul_nonneg hA.le (Real.sqrt_nonneg q)))]
  congr 1
  ring

end AZCondensed
