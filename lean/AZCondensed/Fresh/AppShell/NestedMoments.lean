module

public import AZCondensed.Fresh.AppShell.Nested
public import AZCondensed.Fresh.AppShell.PointLaw
public import AZCondensed.Fresh.AppShell.KernelTest
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Fresh.AppShell.NormMoment
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Reproduce a nested-domain harmonic difference by a deterministic radial test. -/

public section

open MeasureTheory Homogenization Set Filter
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open DivergenceFormProcess.Form Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem nested_shell_column_memLp (z : Vec d) (m : ℤ) (j : ShellField d)
    (i k : Fin d) : MemLp (fun y ↦ oneShellTensor z m j y i k) 2 (volume.restrict (cube z m)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
    (Lp.memLp (hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single k 1)))))

private theorem nested_shell_entry_mollifier (z : Vec d) (m M : ℤ)
    (hQ : cube z m ⊆ cube (0 : Vec d) M) (j : ShellField d)
    (x : cube z m) (hx : ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x.1 - a))
    (i k : Fin d) :
    let r := (3 : ℝ) ^ m / 16
    let K := fun y : Vec d ↦ radialKernelScaled d r (toEuc (x.1 - y))
    oneShellTensorAt 0 M j ⟨x.1, hQ x.2⟩ i k - oneShellTensorAt z m j x i k =
      (∫ y in cube 0 M, K y * oneShellTensor 0 M j y i k) -
      (∫ y in cube z m, K y * oneShellTensor z m j y i k) := by
  intro r K
  let Q := cube z m
  let Q' := cube (0 : Vec d) M
  let B := euclideanBall x.1 ((3 : ℝ) ^ m / 8)
  let P (y : Vec d) := oneShellTensor 0 M j y i k - oneShellTensor z m j y i k
  have hr : 0 < r := by dsimp [r]; positivity
  have hB := isOpen_euclideanBall x.1 ((3 : ℝ) ^ m / 8)
  have hQm := (Model.cube_isDomain z m).1.measurableSet
  have hQ'm := (Model.cube_isDomain (0 : Vec d) M).1.measurableSet
  have hsplit (A : Mat d) : matVecMul A (Pi.single k 1) i = A i k := by
    change (A.mulVec (Pi.single k 1)) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  obtain ⟨hBQ, hh⟩ := one_shell_tensor_nested_harmonic z m M hQ j x hx
  have hw : IsWeaklyHarmonicOn Q P := by simpa only [P, hsplit] using (hh (Pi.single k 1) i).1
  have hP : MemLp P 2 (volume.restrict Q) :=
    ((nested_shell_column_memLp 0 M j i k).mono_measure (Measure.restrict_mono hQ le_rfl)).sub
      (nested_shell_column_memLp z m j i k)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  let f := Q.indicator P
  have hf : LocallyIntegrable f volume :=
    ((integrable_indicator_iff hQm).2 (hP.integrable one_le_two)).locallyIntegrable
  have hfw : IsWeaklyHarmonicOn Q f := by
    intro φ hφ hc hs
    exact (setIntegral_congr_fun hQm (fun t ht ↦
      congrArg (· * euclideanCoordLaplacian φ t) (Set.indicator_of_mem ht P))).trans
      (hw φ hφ hc hs)
  have hclosed (y : Vec d) (hy : y ∈ B) : euclideanClosedBall y r ⊆ Q := by
    intro t ht
    apply shellInterior_closedBall_subset z m x hx
      (r := (3 : ℝ) ^ m * (3 / 16)) (by positivity)
      (by linarith only [zpow_pos (by norm_num : (0 : ℝ) < 3) m])
    have hty : dist (toEuc t) (toEuc y) ≤ r := by
      rw [dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) hr.le).1
      rw [norm_sq_toEuc_sub]
      exact ht
    have hyx := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff y x.1 (by positivity)).2 hy)
    have htx := (dist_triangle (toEuc t) (toEuc y) (toEuc x.1)).trans
      (add_le_add hty hyx.le)
    change euclideanSqDist t x.1 ≤ ((3 : ℝ) ^ m * (3 / 16)) ^ 2
    rw [← norm_sq_toEuc_sub, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (by dsimp [r] at *; linarith) 2
  obtain ⟨G, hG, hGe, hGlap⟩ : ∃ G : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∀ᵐ y ∂volume, y ∈ B → G y = f y) ∧ ∀ y ∈ B, euclideanCoordLaplacian G y = 0 := by
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, d = l + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
    exact exists_contDiff_ae_eq_of_isWeaklyHarmonicOn hB hr hclosed hf hfw
  let A (w : Vec d) (l : ℤ) (y : Vec d) :=
    shrinkingAverageLimit (fun t ↦ oneShellTensor w l j t i k) y
  have hAc (w : Vec d) (l : ℤ) : ContinuousOn (A w l) (cube w l) :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_apply k).comp
      ((continuous_apply i).comp (one_shell_tensor_at_continuous_ae_eq w l j).1))
  have hAe (w : Vec d) (l : ℤ) : A w l =ᵐ[volume.restrict (cube w l)]
      (fun y ↦ oneShellTensor w l j y i k) := by
    filter_upwards [(one_shell_tensor_at_continuous_ae_eq w l j).2,
      ae_restrict_mem (Model.cube_isDomain w l).1.measurableSet] with y hy hyQ
    exact congrFun (congrFun (hy hyQ) i) k
  have hGP : G =ᵐ[volume.restrict B] P := by
    filter_upwards [ae_restrict_of_ae hGe, ae_restrict_mem hB.measurableSet] with y hy hyB
    exact (hy hyB).trans (Set.indicator_of_mem (hBQ hyB) P)
  have hPA : P =ᵐ[volume.restrict B] fun y ↦ A 0 M y - A z m y :=
    by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hBQ.trans hQ) (hAe 0 M),
        ae_restrict_of_ae_restrict_of_subset hBQ (hAe z m)] with y h₁ h₂
      exact congrArg₂ (· - ·) h₁.symm h₂.symm
  have hGx := eqOn_of_continuousOn_of_ae_eq hB hG.continuous.continuousOn
    (((hAc 0 M).mono (hBQ.trans hQ)).sub ((hAc z m).mono hBQ))
    (hGP.trans hPA) (center_mem_euclideanBall x.1 (by positivity))
  change G x.1 = oneShellTensorAt 0 M j ⟨x.1, hQ x.2⟩ i k - oneShellTensorAt z m j x i k at hGx
  rw [← hGx]
  have hG₂ : ContDiff ℝ 2 G := hG.of_le (by norm_cast)
  have heuc := harmonicOnNhd_comp_toEuc_symm hG₂ hB hGlap
  have hball : Metric.ball (toEuc x.1) r ⊆ toEuc.symm ⁻¹' B := by
    intro y hy
    apply (mem_euclideanBall_toEuc_iff _ _ (by positivity)).1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Metric.ball_subset_ball (by dsimp [r]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) m]) hy
  have hR := reproducing_of_radial (hG₂.comp (toEuc (d := d)).symm.contDiff)
    (heuc.mono hball) (radialKernelScaled_continuous d) (radialKernelScaled_hasCompactSupport d hr)
    (fun h ↦ radialKernelScaled_radial d h) le_rfl
    (fun v hv ↦ radialKernelScaled_eq_zero_of_le_norm d hr hv) (radialKernelScaled_integral_eq_one d hr)
  have hwhole : (∫ y, K y * G y) = G x.1 := by
    rw [← (measurePreserving_toEuc d).integral_comp (measurableEmbedding_toEuc d)] at hR
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, K, map_sub,
      show ∀ y : Vec d, radialKernelScaled d r (toEuc x.1 - toEuc y) =
          radialKernelScaled d r (toEuc y - toEuc x.1) from fun y ↦
        radialKernelScaled_radial d (norm_sub_rev (toEuc x.1) (toEuc y))] using hR
  have hK (y : Vec d) (hy : y ∉ B) : K y = 0 := by
    apply radialKernelScaled_eq_zero_of_le_norm d hr
    rw [map_sub, ← dist_eq_norm, dist_comm]
    apply le_of_not_gt
    intro h
    apply hy
    exact (mem_euclideanBall_toEuc_iff _ _ (by positivity)).1
      (Metric.ball_subset_ball (by dsimp [r]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) m]) h)
  rw [← hwhole, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
    (fun y hy ↦ by rw [hK y hy, zero_mul])]
  rw [integral_congr_ae (hGP.mono fun y hy ↦ congrArg (K y * ·) hy)]
  have hset (U : Set (Vec d)) (hU : MeasurableSet U) (hBU : B ⊆ U) (V : Vec d → ℝ) :
      (∫ y in B, K y * V y) = ∫ y in U, K y * V y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (fun y hy ↦ by rw [hK y hy, zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (fun y hy ↦ by rw [hK y (fun h ↦ hy (hBU h)), zero_mul])]
  have hLpK : MemLp K 2 volume :=
    (radialKernelScaled_continuous d |>.memLp_of_hasCompactSupport (radialKernelScaled_hasCompactSupport d hr))
      |>.comp_measurePreserving ((measurePreserving_toEuc d).comp (volume.measurePreserving_sub_left x.1))
  have hleft := (hLpK.restrict B).integrable_mul
    ((nested_shell_column_memLp 0 M j i k).mono_measure (Measure.restrict_mono (hBQ.trans hQ) le_rfl))
  have hright := (hLpK.restrict B).integrable_mul
    ((nested_shell_column_memLp z m j i k).mono_measure (Measure.restrict_mono hBQ le_rfl))
  simp_rw [P, mul_sub]
  change (∫ y in B, (K * (fun y ↦ oneShellTensor 0 M j y i k)) y -
      (K * (fun y ↦ oneShellTensor z m j y i k)) y) = _
  refine (integral_sub hleft hright).trans ?_
  exact congrArg₂ (· - ·) (hset Q' hQ'm (hBQ.trans hQ) (fun y ↦ oneShellTensor 0 M j y i k))
    (hset Q hQm hBQ (fun y ↦ oneShellTensor z m j y i k))

private theorem shell_scaled_kernel_L2 (d : ℕ) {r : ℝ} (hr : 0 < r) :
    lpNorm (radialKernelScaled d r) 2 volume =
      r ^ (-(d : ℝ) / 2) * lpNorm (radialKernel d) 2 volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ := radialKernel d
  let ψ := radialKernelScaled d r
  have hφ : Continuous φ := (radialKernel_contDiff d (n := 0)).continuous
  have hψ : Continuous ψ := radialKernelScaled_continuous d
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hφ.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hψ.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  have he (y : E) : ‖ψ y‖ ^ 2 = ((r ^ d)⁻¹) ^ 2 * ‖φ (r⁻¹ • y)‖ ^ 2 := by
    rw [show ψ = radialKernelScaled d r from rfl, radialKernelScaled_apply, norm_mul, Real.norm_of_nonneg (by positivity), mul_pow]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : E ↦ ‖φ y‖ ^ 2) hr.le, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  have hc : ((r ^ d)⁻¹) ^ 2 * r ^ d = (r ^ d)⁻¹ := by
    rw [pow_two, mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hr.ne'), mul_one]
  rw [hc, Real.mul_rpow (by positivity) (integral_nonneg (fun _ ↦ sq_nonneg _)),
    ← Real.rpow_natCast, Real.inv_rpow (by positivity), ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
  congr 2
  ring

private theorem nested_shell_cube_scale_le (z w : Vec d) (m M : ℤ) (hQ : cube z m ⊆ cube w M) : m ≤ M := by
  have h := ENNReal.toReal_mono ((Model.cube_isDomain w M).2.1.measure_lt_top (μ := volume)).ne
    (measure_mono (μ := volume) hQ)
  change (volume (cube z m)).toReal ≤ (volume (cube w M)).toReal at h
  rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal] at h
  have hd : d ≠ 0 := NeZero.ne d
  by_contra hn
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ (by norm_num) (lt_of_not_ge hn))
    (by positivity) hd)

/-- Lemma 4.2 (nested unit estimate). The difference of the two zero-shell responses has the
volume-decay moment bound. -/
theorem eLpNorm_one_shell_tensor_nested_unit_le :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ), 0 ≤ m →
    ∀ x : cube z m,
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x.1 - a)) →
    ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N) (q : ℝ), 1 ≤ q →
    let T := fun w : ℤ → ShellField d ↦
      oneShellTensorAt 0 N (w 0) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (w 0) x
    MemLp (fun w ↦ matrixOperatorNorm (T w)) (ENNReal.ofReal q) M.P.toMeasure ∧
      eLpNorm (fun w ↦ matrixOperatorNorm (T w)) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, one_pos, fun γ cstar M _ ↦ (hd M.shellPrefix.dimension).elim⟩
  obtain ⟨C, hC, htest⟩ := one_shell_tensor_kernel_test_moment d hd
  let L : ℝ := (16 : ℝ) ^ ((d : ℝ) / 2) * lpNorm (radialKernel d) 2 volume
  have hL : 0 ≤ L := mul_nonneg (by positivity) lpNorm_nonneg
  refine ⟨(d : ℝ) ^ 2 * (2 * C * (L + 1)), by positivity, ?_⟩
  intro γ cstar M hM _ z m hm x hx N hQ q hq T
  have hN := hm.trans (nested_shell_cube_scale_le z 0 m N hQ)
  let r := (3 : ℝ) ^ m / 16
  let K := radialKernelScaled d r
  have hr : 0 < r := by dsimp [r]; positivity
  have hK : MemLp K 2 volume := (radialKernelScaled_continuous d).memLp_of_hasCompactSupport
    (radialKernelScaled_hasCompactSupport d hr)
  let D := (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hKr : lpNorm K 2 volume = L * D := by
    rw [show K = radialKernelScaled d r from rfl, shell_scaled_kernel_L2 d hr, show r = _ from rfl,
      Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 16), ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
    rw [show (m : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) * (m : ℝ) / 2 by ring,
      show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
    dsimp only [L, D]
    ring
  have htest' (w : Vec d) (l : ℤ) (hl : 0 ≤ l) (i k : Fin d) :
      let X := fun s : ℤ → ShellField d ↦ ∫ y in cube w l,
        K (toEuc (x.1 - y)) * oneShellTensor w l (s 0) y i k
      MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
      eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q * (L * D)) := by
    lift l to ℕ using hl
    have h := htest M γ cstar hM w l K hK x.1 i k q hq
    simpa only [← ofReal_lpNorm hK, hKr, ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.sqrt_nonneg q))] using h
  have hp : 1 ≤ ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hmT : Measurable T := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    let L (w : Vec d) (l : ℤ) (y : cube w l) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
        ((measurable_one_shell_tensor_at w l y).comp (ShellField.measurable_shellCoordinate 0)))
    exact (L 0 N ⟨x.1, hQ x.2⟩).sub (L z m x)
  obtain ⟨hMlp, hMb⟩ := shell_matrix_operator_moment_of_entries hp hmT
    (B := (2 * C * (L + 1)) * Real.sqrt q * D) (fun i k ↦ by
      have he : (fun w ↦ T w i k) = (fun s : ℤ → ShellField d ↦ ∫ y in cube 0 N,
          K (toEuc (x.1 - y)) * oneShellTensor 0 N (s 0) y i k) -
          (fun s : ℤ → ShellField d ↦ ∫ y in cube z m,
          K (toEuc (x.1 - y)) * oneShellTensor z m (s 0) y i k) :=
        funext fun s ↦ nested_shell_entry_mollifier z m N hQ (s 0) x hx i k
      rw [he]
      obtain ⟨hA, hAb⟩ := htest' 0 N hN i k
      obtain ⟨hB, hBb⟩ := htest' z m hm i k
      refine ⟨hA.sub hB, ?_⟩
      refine ((eLpNorm_sub_le hp).trans (add_le_add hAb hBb)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg q)) hD]))
  refine ⟨hMlp, hMb.trans_eq ?_⟩
  congr 1
  dsimp only [D]
  ring

end AZCondensed
