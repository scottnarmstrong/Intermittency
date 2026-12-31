module

public import AZCondensed.Fresh.AppShell.DerivativeField
public import AZCondensed.Fresh.AppShell.UnitMoments
import AZCondensed.Fresh.AppShell.Mollification
import AZCondensed.Fresh.AppShell.NormMoment
import AZCondensed.Fresh.Sums.Kernel
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Unit-shell moments of the differentiated mollifier representation. -/

public section

open MeasureTheory Homogenization Set Filter InnerProductSpace
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open AZCondensed.Fresh.RealMoment AZCondensed.Fresh.Sums
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal ContDiff Topology Gradient Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

noncomputable section

local instance (d : ℕ) : ContinuousENorm (ShellField.MatrixDerivative d) :=
  SeminormedAddGroup.toContinuousENorm

private theorem shell_derivative_correction_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (j : ShellField d) (x v : Vec d), vecNorm v ≤ 1 →
      ∀ i k : Fin d,
      let ψ := radialMollifierPrimitive (radialKernelScaled d (1 / 16))
      let F := fun y ↦ shellGradDiv j y i k
      |∫ r in (0 : ℝ)..1, ∫ w : Vec d, F (x - r • w) * fderiv ℝ ψ (toEuc w) (toEuc v)| ≤
        C * Prelim.shellNormalizedSup γ 0 x 0 j := by
  obtain ⟨C, hC, hbound⟩ := radial_kernel_convolution_bound d hd
  refine ⟨C, hC, ?_⟩
  intro γ j x v hv i k ψ F
  let : CompleteSpace (Mat d) := inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
  let φ := radialKernelScaled d (1 / 16)
  have hφ : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
  have hφs : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
    (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hψ := shell_primitive_contDiff φ hφ
    (radial_mollifier_differentiation hd φ hφ hφs
      (fun _ _ h ↦ radialKernelScaled_radial d h)
      (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))).1
  let A := Prelim.shellNormalizedSup γ 0 x 0 j
  let K (w : EuclideanSpace ℝ (Fin d)) := fderiv ℝ ψ w (toEuc v)
  rw [← Real.norm_eq_abs]
  have h (r : ℝ) (hr : r ∈ Set.uIoc (0 : ℝ) 1) :
      ‖∫ w : Vec d, F (x - r • w) * K (toEuc w)‖ ≤ C * A := by
    rw [uIoc_of_le zero_le_one] at hr
    let P := mollifierDilate ψ r
    let W (w : EuclideanSpace ℝ (Fin d)) : ShellField.MatrixDerivative d :=
      ((innerSL ℝ (∇ P w)).comp (toEuc (d := d)).toContinuousLinearMap).smulRight
        (shellGradDiv j (x - WithLp.ofLp w))
    obtain ⟨_, _, _, hW, _, _, _, hB⟩ := hbound γ j r hr.1 hr.2 x
    change Integrable W volume at hW
    change r * ShellField.matrixDerivativeNorm (∫ w, W w) ≤ C * A at hB
    let L : ShellField.MatrixDerivative d →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ (Mat d) v)
    have hp (w : EuclideanSpace ℝ (Fin d)) : r * fderiv ℝ P w (toEuc v) =
        r ^ (-(d : ℤ)) * K (r⁻¹ • w) := by
      have hp₀ := ((hψ.differentiable (by simp) _).hasFDerivAt.comp w
        ((hasFDerivAt_id w).const_smul r⁻¹)).const_mul (r ^ (-(d : ℤ)))
      have hf := congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ T (toEuc v)) hp₀.fderiv
      change fderiv ℝ P w (toEuc v) = _ at hf
      rw [hf]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, map_smul,
        Pi.smul_apply, id_eq, K]
      change r * (r ^ (-(d : ℤ)) * (r⁻¹ * fderiv ℝ ψ (r⁻¹ • w) (toEuc v))) = _
      rw [mul_left_comm r, ← mul_assoc r, mul_inv_cancel₀ hr.1.ne', one_mul]
    have hl (w : EuclideanSpace ℝ (Fin d)) : r * L (W w) =
        F (x - WithLp.ofLp w) * mollifierDilate K r w := by
      have he : L (W w) = fderiv ℝ P w (toEuc v) * F (x - WithLp.ofLp w) := by
        change ⟪∇ P w, toEuc v⟫_ℝ * F (x - WithLp.ofLp w) = _
        rw [inner_gradient_left]
      rw [he, ← mul_assoc, hp]
      simp only [mollifierDilate]
      ring
    have hchange : (∫ w : Vec d, F (x - r • w) * K (toEuc w)) = r * L (∫ w, W w) := by
      refine (integral_shell_dilated_kernel K F x hr.1).symm.trans ?_
      let E := ContinuousLinearMap.apply ℝ (Mat d) v
      let P₀ := (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
      have hWv : Integrable (fun w ↦ W w v) volume := E.integrable_comp hW
      have hEval : (∫ w, L (W w)) = L (∫ w, W w) :=
        (P₀.integral_comp_comm hWv).trans (congrArg P₀ (ContinuousLinearMap.integral_apply hW v).symm)
      refine Eq.trans ?_ (congrArg (r * ·) hEval)
      rw [← integral_const_mul]
      have hpres := (PiLp.volume_preserving_toLp (Fin d)).comp (volume.measurePreserving_sub_left x)
      have H := hpres.integral_comp ((MeasurableEquiv.toLp 2 (Vec d)).measurableEmbedding.comp
        (MeasurableEquiv.subLeft x).measurableEmbedding) (fun w : EuclideanSpace ℝ (Fin d) ↦ r * L (W w))
      refine Eq.trans ?_ H
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        change _ = r * L (W (toEuc (x - y)))
        rw [hl]
        change F y * _ = F (x - (x - y)) * _
        rw [sub_sub_cancel]

    rw [hchange, norm_mul, Real.norm_of_nonneg hr.1.le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ?_ hr.1.le).trans hB
    exact (abs_entry_le_matrixOperatorNorm ((∫ w, W w) v) i k).trans
      (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ v hv)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const h

private theorem shell_shifted_derivative_integral {F : Vec d → ℝ} (hF : Continuous F)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 16)) (x v : Vec d) :
    let E := (toEuc (d := d)).toContinuousLinearMap
    ((∫ r in (0 : ℝ)..1, ∫ w : Vec d, F (x - r • w) • (fderiv ℝ ψ (toEuc w)).comp E) v) =
      ∫ r in (0 : ℝ)..1, ∫ w : Vec d, F (x - r • w) * fderiv ℝ ψ (toEuc w) (toEuc v) := by
  intro E
  let J (w : Vec d) := (fderiv ℝ ψ (toEuc w)).comp E
  let D (r : ℝ) := ∫ w : Vec d, F (x - r • w) • J w
  let J₀ (w : EuclideanSpace ℝ (Fin d)) := (fderiv ℝ ψ w).comp E
  have hJ₀ : Continuous J₀ := (hψ.continuous_fderiv (by simp)).clm_comp continuous_const
  have hJ₀s : tsupport J₀ ⊆ Metric.closedBall 0 (1 / 16) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro w hw
    apply hψs
    by_contra hn
    exact hw (by simp [J₀, fderiv_of_notMem_tsupport ℝ hn])
  have hJ : Continuous J := hJ₀.comp toEuc.continuous
  have hD₀ : Continuous (fun p : Vec d × ℝ ↦ ∫ w : Vec d, F (p.1 - p.2 • w) • J w) :=
    continuous_shell_shifted_integral hF hJ₀ hJ₀s
  have hi (r : ℝ) : Integrable (fun w : Vec d ↦ F (x - r • w) • J w) volume := by
    refine ((hF.comp (continuous_const.sub (continuous_const_smul r))).smul hJ).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) 1) ?_
    intro w hw
    have hz : toEuc w ∉ tsupport ψ := by
      intro hs
      have hs' := Metric.mem_closedBall.1 (hψs hs)
      rw [dist_zero_right] at hs'
      apply hw
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_norm_toEuc w).trans (hs'.trans (by norm_num))
    change F (x - r • w) • J w = 0
    simp [J, fderiv_of_notMem_tsupport ℝ hz]
  have hE (r : ℝ) : D r v = ∫ w : Vec d, F (x - r • w) * fderiv ℝ ψ (toEuc w) (toEuc v) :=
    (ContinuousLinearMap.integral_apply (hi r) v).trans (integral_congr_ae (.of_forall fun _ ↦ rfl))
  change (∫ r in (0 : ℝ)..1, D r) v = _
  have hDc : Continuous D := hD₀.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact (ContinuousLinearMap.integral_apply ((hDc.intervalIntegrable 0 1).1) v).trans
    (integral_congr_ae (.of_forall hE))

variable [NeZero d]

private theorem shell_derivative_entry_rep (z : Vec d) (m : ℤ) (j : ShellField d)
    (x v : Vec d) (hx : euclideanBall x (1 / 8) ⊆ cube z m) (i k : Fin d) :
    let Q := cube z m
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    let V := fun y ↦ oneShellTensor z m j y i k
    let F := fun y ↦ shellGradDiv j y i k
    oneShellTensorDerivative z m j x v i k =
      (∫ y in Q, fderiv ℝ φ (toEuc (x - y)) (toEuc v) * V y) +
      ∫ r in (0 : ℝ)..1, ∫ w : Vec d, F (x - r • w) * fderiv ℝ ψ (toEuc w) (toEuc v) := by
  intro Q φ ψ V F
  have H := (one_shell_tensor_at_representation z m j x i k hx).2.1.fderiv
  simp_rw [← shell_grad_div_entry_eq] at H
  rw [one_shell_tensor_derivative_apply z m j x v hx i k, H, add_apply]
  congr 1
  · let J (y : Vec d) := V y • (fderiv ℝ φ (toEuc (x - y))).comp (toEuc (d := d)).toContinuousLinearMap
    change (∫ y in Q, J y) v = _
    have hQ := (Model.cube_isDomain z m).2.1
    let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
    have hV : IntegrableOn V Q :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
        (Lp.memLp (hilbertVectorL2ToVectorL2
          (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single k 1)))))).integrable one_le_two
    let W (y : Vec d) := (fderiv ℝ φ (toEuc (x - y))).comp (toEuc (d := d)).toContinuousLinearMap
    have hW : Continuous W := ((radialKernelScaled_contDiff d (ε := 1 / 16) (n := 2)).continuous_fderiv
      (by norm_num)).comp (toEuc.continuous.comp (continuous_const.sub continuous_id)) |>.clm_comp continuous_const
    obtain ⟨B, hB⟩ := hQ.isCompact_closure.exists_bound_of_continuousOn hW.continuousOn
    have hJ : IntegrableOn J Q := (hV.norm.const_mul B).mono'
      (hV.aestronglyMeasurable.smul hW.aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem (Model.cube_isDomain z m).1.measurableSet] with y hy
        rw [show J y = V y • W y from rfl, norm_smul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB y (subset_closure hy)) (norm_nonneg _))
    refine (ContinuousLinearMap.integral_apply hJ v).trans ?_
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  · have hφ : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
    have hφs : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
      (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
        (Metric.closedBall_subset_ball (by norm_num))
    have hψ := shell_primitive_contDiff φ hφ
      (radial_mollifier_differentiation (Nat.pos_of_ne_zero (NeZero.ne d)) φ hφ hφs
        (fun _ _ h ↦ radialKernelScaled_radial d h)
        (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))).1
    have hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 16) := shell_primitive_support (by norm_num) φ
      (fun w hw ↦ radialKernelScaled_eq_zero_of_le_norm d (by norm_num) hw)
    have hF : Continuous F := by
      simpa only [F, shell_grad_div_entry_eq] using continuous_shell_grad_div_column j (Pi.single k 1) i
    exact shell_shifted_derivative_integral hF hψ hψs x v

/-- Each coordinate of the unit-shell spatial derivative obeys the Gaussian moment bound. -/
theorem one_shell_tensor_at_unit_derivative_entry_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m : ℕ) (x : Vec d), euclideanBall x (1 / 8) ⊆ cube z (m : ℤ) →
      ∀ (l i k : Fin d) (q : ℝ), 1 ≤ q →
      let X := fun w : ℤ → ShellField d ↦ oneShellTensorDerivative z (m : ℤ) (w 0) x (Pi.single l 1) i k
      MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
        eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
  obtain ⟨C, hC, htest⟩ := one_shell_tensor_kernel_test_moment d hd
  obtain ⟨B, hB, hcorr⟩ := shell_derivative_correction_bound d (by omega)
  obtain ⟨A, hA, hs⟩ := shell_unit_sup_memLp d
  let φ := radialKernelScaled d (1 / 16)
  let ψ := radialMollifierPrimitive φ
  let K (l : Fin d) (v : EuclideanSpace ℝ (Fin d)) := fderiv ℝ φ v (toEuc (Pi.single l 1))
  have hK (l : Fin d) : MemLp (K l) 2 volume := by
    have hc : Continuous (K l) := (radialKernelScaled_contDiff d (ε := 1 / 16) (n := 2)).continuous_fderiv
      (by norm_num) |>.clm_apply continuous_const
    have hcs := (radialKernelScaled_hasCompactSupport d (by norm_num : (0 : ℝ) < 1 / 16)).fderiv ℝ
    apply hc.memLp_of_hasCompactSupport
    refine hcs.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro w hw hw'
    apply hw
    change fderiv ℝ (radialKernelScaled d (1 / 16)) w (toEuc (Pi.single l 1)) = 0
    rw [hw', zero_apply]
  let F := ∑ l : Fin d, lpNorm (K l) 2 volume
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
  refine ⟨C * F + B * A, add_pos_of_nonneg_of_pos (mul_nonneg hC.le hF) (mul_pos hB hA), ?_⟩
  intro M γ cstar hM z m x hx l i k q hq X
  let μ := M.P.toMeasure
  let p := ENNReal.ofReal q
  let Y (w : ℤ → ShellField d) := ∫ y in cube z (m : ℤ),
    K l (toEuc (x - y)) * oneShellTensor z (m : ℤ) (w 0) y i k
  let Z (w : ℤ → ShellField d) := X w - Y w
  let W (w : ℤ → ShellField d) := Prelim.shellNormalizedSup γ 0 x 0 (w 0)
  obtain ⟨hY, hYb⟩ := htest M γ cstar hM z m (K l) (hK l) x i k q hq
  obtain ⟨hW, hWb⟩ := hs M γ cstar hM x q hq
  have hZm : AEStronglyMeasurable Z μ := by
    let : MeasurableSpace (ShellField.MatrixDerivative d) := borel _
    let : BorelSpace (ShellField.MatrixDerivative d) := ⟨rfl⟩
    let L : ShellField.MatrixDerivative d →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap.comp
        (ContinuousLinearMap.apply ℝ (Mat d) (Pi.single l 1))
    have hXm : AEStronglyMeasurable X μ := (L.continuous.measurable.comp
      ((measurable_one_shell_tensor_derivative z (m : ℤ) x hx).comp
        (ShellField.measurable_shellCoordinate 0))).aestronglyMeasurable
    exact hXm.sub hY.aestronglyMeasurable
  have hvec : vecNorm (Pi.single l (1 : ℝ)) ≤ 1 := by
    rw [vecNorm, PiLp.toLp_single, PiLp.norm_single]
    norm_num
  have hZb (w : ℤ → ShellField d) : ‖Z w‖ ≤ B * W w := by
    rw [Real.norm_eq_abs]
    have h := shell_derivative_entry_rep z (m : ℤ) (w 0) x (Pi.single l 1) hx i k
    change X w = Y w + (∫ r in (0 : ℝ)..1, ∫ v : Vec d,
      shellGradDiv (w 0) (x - r • v) i k * fderiv ℝ ψ (toEuc v) (toEuc (Pi.single l 1))) at h
    change |X w - Y w| ≤ _
    rw [h, add_sub_cancel_left]
    exact hcorr γ (w 0) x (Pi.single l 1) hvec i k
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
  refine (eLpNorm_add_le hp).trans ((add_le_add hYb hZnorm).trans ?_)
  rw [← ofReal_lpNorm (hK l), ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.sqrt_nonneg q)),
    ← ENNReal.ofReal_mul hB.le,
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg q)) lpNorm_nonneg)
      (mul_nonneg hB.le (mul_nonneg hA.le (Real.sqrt_nonneg q)))]
  apply ENNReal.ofReal_le_ofReal
  have hf := Finset.single_le_sum (f := fun l ↦ lpNorm (K l) 2 volume) (fun _ _ ↦ lpNorm_nonneg) (Finset.mem_univ l)
  nlinarith only [mul_le_mul_of_nonneg_left hf (mul_nonneg hC.le (Real.sqrt_nonneg q))]

end

end AZCondensed
