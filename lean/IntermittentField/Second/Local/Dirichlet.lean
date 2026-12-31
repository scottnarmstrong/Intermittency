module

public import IntermittentField.Second.Local.Defs

import IntermittentField.Second.Local.Decay
import IntermittentField.Second.Local.Represent
import IntermittentField.Second.H10.Mem
import IntermittentField.Second.Dirichlet.Proj
import IntermittentField.Second.Dirichlet.Skew
import IntermittentField.Second.Dirichlet.Linear
import IntermittentField.Second.Green.Weak
import IntermittentField.Second.Repr.Main
import IntermittentField.Second.Spectrum.Smooth
import AnomalousScaling.Model.Solution.Poincare
import Mathlib.Analysis.Calculus.Rademacher

/-! # Localization of the profiles (`sections/10-second.tex:107-109, 126-130`)

`soloc_dirichlet` is `(e.second.dirichlet)`: `‖𝖩_s - 𝖩^∞_s(· - x)‖_{L^∞} ≤ C s^d` and
`‖𝖴_s - 𝖴^∞_s(· - x)‖_{H¹(D)} ≤ C s^d`. The second bound tests the two weak equations with
`θ = 𝖴_s - η 𝖴^∞_s(· - x)`, where `η` is a cutoff equal to one near `x`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Metric Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped Topology NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- A function in `C¹(D̄)` vanishing off `D` lies in `H¹₀(D)`. -/
private theorem soloc_zerotrace {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ 1 g (closure (cube (0 : Vec d) 0)))
    (h0 : ∀ y ∉ cube (0 : Vec d) 0, g y = 0) :
    (∀ l, MemLp (fun y ↦ fderiv ℝ g y (Pi.single l 1)) 2
      (volume.restrict (cube (0 : Vec d) 0))) ∧
    ∃ Z : ZeroTraceSobolev (cube (0 : Vec d) 0),
      ⇑(ZeroTraceSobolev.toL2 Z) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] g ∧
      sodirGrad Z =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        fun y l ↦ fderiv ℝ g y (Pi.single l 1) := by
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := soloc_cube
  have hDm : MeasurableSet (cube (0 : Vec d) 0) := hD ▸ measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, hD]; exact measure_ball_lt_top⟩
  have hg' : ContDiffOn ℝ 1 g (closedBall (0 : Vec d) (1 / 2)) := by
    rwa [hD, closure_ball _ (by norm_num)] at hg
  have hfc := hg'.continuousOn_fderivWithin (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, by rw [interior_closedBall _ (by norm_num)]; exact mem_ball_self (by norm_num)⟩) le_rfl
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Vec d) (1 / 2)).exists_bound_of_continuousOn hfc
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self (by norm_num)))
  have hgrad : ∀ l, MemLp (fun y ↦ fderiv ℝ g y (Pi.single l 1)) 2
      (volume.restrict (cube (0 : Vec d) 0)) := by
    intro l
    refine MemLp.of_bound (measurable_fderiv_apply_const ℝ g _).aestronglyMeasurable L
      ((ae_restrict_iff' hDm).2 (Eventually.of_forall fun y hy ↦ ?_))
    rw [← fderivWithin_of_mem_nhds (s := closedBall (0 : Vec d) (1 / 2))
      (mem_of_superset (isOpen_ball.mem_nhds (hD ▸ hy)) ball_subset_closedBall)]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hL y (ball_subset_closedBall (hD ▸ hy))
  have hdist : ∀ y ∈ cube (0 : Vec d) 0, |g y| ≤ L * infDist y (cube (0 : Vec d) 0)ᶜ := by
    intro y hy
    have hy' : ‖y‖ < 1 / 2 := by rwa [hD, mem_ball_zero_iff] at hy
    obtain ⟨z, hz, hyz⟩ : ∃ z : Vec d, ‖z‖ = 1 / 2 ∧ ‖y - z‖ = 1 / 2 - ‖y‖ := by
      by_cases h : y = 0
      · refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ (1 / 2), ?_, ?_⟩
        · rw [Pi.norm_single]; norm_num
        · rw [h, zero_sub, norm_neg, Pi.norm_single, norm_zero]; norm_num
      · have hn : 0 < ‖y‖ := norm_pos_iff.2 h
        have hc : 1 ≤ 1 / 2 / ‖y‖ := (one_le_div hn).2 hy'.le
        refine ⟨(1 / 2 / ‖y‖) • y, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
        · have h1 : y - (1 / 2 / ‖y‖) • y = (1 - 1 / 2 / ‖y‖) • y := by rw [sub_smul, one_smul]
          rw [h1, norm_smul, Real.norm_of_nonpos (by linarith), neg_sub, sub_mul, one_mul,
            div_mul_cancel₀ _ hn.ne']
    have hzD : z ∉ cube (0 : Vec d) 0 := by
      rw [hD, mem_ball_zero_iff, hz]
      exact lt_irrefl _
    have h1 := (convex_closedBall (0 : Vec d) (1 / 2)).norm_image_sub_le_of_norm_fderivWithin_le
      (𝕜 := ℝ) (hg'.differentiableOn one_ne_zero) hL (x := z) (y := y)
      (mem_closedBall_zero_iff.2 hz.le) (mem_closedBall_zero_iff.2 hy'.le)
    rw [h0 z hzD, sub_zero, Real.norm_eq_abs, hyz] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ((le_infDist ⟨z, hzD⟩).2 fun w hw ↦ ?_) hL0)
    rw [hD, mem_compl_iff, mem_ball_zero_iff, not_lt] at hw
    have := norm_sub_norm_le w y
    rw [dist_comm, dist_eq_norm]
    linarith
  exact ⟨hgrad, srh10_mem (hg.mono subset_closure) hgrad hdist⟩

omit [NeZero d] in
/-- Elements of `H¹₀(D)` with the same values have the same weak gradient. -/
private theorem soloc_grad_unique (u z : H10Function (cube (0 : Vec d) 0))
    (h : u.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] z.toFun) :
    u.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] z.grad := by
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := soloc_cube
  have hDo : IsOpen (cube (0 : Vec d) 0) := hD ▸ isOpen_ball
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, hD]; exact measure_ball_lt_top⟩
  have key : ∀ k, ∀ᵐ y ∂volume, y ∈ cube (0 : Vec d) 0 → u.grad y k - z.grad y k = 0 := by
    intro k
    have hu : MemLp (fun y ↦ u.grad y k) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
      u.toH1Function.grad_memL2 k
    have hz : MemLp (fun y ↦ z.grad y k) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
      z.toH1Function.grad_memL2 k
    have hi : IntegrableOn (fun y ↦ u.grad y k - z.grad y k) (cube (0 : Vec d) 0) :=
      (hu.sub hz).integrable one_le_two
    refine hDo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
      fun ψ hψ hψc hψs ↦ ?_
    have hψ2 : MemLp ψ 2 (volume.restrict (cube (0 : Vec d) 0)) :=
      sodir_memLp_of_continuous hψ.continuous
    have h1 := sgweak_parts u hψ hψc k
    have h2 := sgweak_parts z hψ hψc k
    have h3 : ∫ y in cube (0 : Vec d) 0, u.toFun y * fderiv ℝ ψ y (basisVec k) =
        ∫ y in cube (0 : Vec d) 0, z.toFun y * fderiv ℝ ψ y (basisVec k) :=
      integral_congr_ae (by filter_upwards [h] with y hy; rw [hy])
    rw [h1, h2, neg_inj] at h3
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube (0 : Vec d) 0) fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hψs h), zero_smul]]
    simp only [smul_eq_mul, mul_comm (ψ _), sub_mul]
    rw [integral_sub (show Integrable (fun y ↦ u.grad y k * ψ y) _ from hu.integrable_mul hψ2)
      (show Integrable (fun y ↦ z.grad y k * ψ y) _ from hz.integrable_mul hψ2), h3, sub_self]
  have h1 := (ae_restrict_iff' hDo.measurableSet).2 (eventually_all.2 key |>.mono
    fun y hy hyD k ↦ hy k hyD)
  filter_upwards [h1] with y hy
  exact funext fun k ↦ sub_eq_zero.1 (hy k)

omit [NeZero d] in
/-- A weak equation tested with `C¹_c` functions holds with `H¹₀(D)` test functions. -/
private theorem soloc_weak_h10 {F : Fin d → Vec d → ℝ}
    (hF : ∀ a, MemLp (F a) 2 (volume.restrict (cube (0 : Vec d) 0)))
    (h : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ y, ∑ a, F a y * fderiv ℝ φ y (Pi.single a 1) = 0)
    (w : H10Function (cube (0 : Vec d) 0)) :
    ∫ y in cube (0 : Vec d) 0, ∑ a, F a y * w.grad y a = 0 := by
  have h1 : Tendsto (fun n ↦ ∑ a, ∫ y in cube (0 : Vec d) 0, F a y * sodirPd (w.approx n) a y)
      atTop (𝓝 (∑ a, ∫ y in cube (0 : Vec d) 0, F a y * w.grad y a)) :=
    tendsto_finsetSum _ fun a _ ↦ sodir_lim_grad w a (hF a)
  have h2 : ∀ n, ∑ a, ∫ y in cube (0 : Vec d) 0, F a y * sodirPd (w.approx n) a y = 0 := by
    intro n
    have hc : ContDiff ℝ 1 (w.approx n) := (w.approx_smooth n).of_le (by exact_mod_cast le_top)
    have hi : ∀ a, Integrable (fun y ↦ F a y * sodirPd (w.approx n) a y)
        (volume.restrict (cube (0 : Vec d) 0)) := fun a ↦
      (hF a).integrable_mul (sodir_memLp_of_continuous (sodir_continuous_pd hc a))
    rw [← integral_finsetSum _ fun a _ ↦ hi a,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact h _ hc (w.approx_hasCompactSupport n)
    · intro y hy
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [sodirPd, fderiv_of_notMem_tsupport ℝ fun h ↦ hy (w.approx_support_subset n h),
        _root_.zero_apply, mul_zero]
  rw [integral_finsetSum _ fun a _ ↦ show Integrable (fun y ↦ F a y * w.grad y a)
    (volume.restrict (cube (0 : Vec d) 0)) from
      (hF a).integrable_mul (w.toH1Function.grad_memL2 a)]
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

omit [NeZero d] in
/-- The bound for `𝖩_s - 𝖩^∞_s(· - x)`: integrate by parts in `soloc_J_repr`. -/
private theorem soloc_corrector_bound {M : ABKModel d} {μ₀ : Measure (ShellField d)}
    (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (hs : PointRangeDependence M) {H : Vec d → ℝ}
    {L : ℝ≥0} (hH : LipschitzWith L H) (e : Fin d) {s : ℝ} (hs0 : 0 < s) (y : Vec d)
    (a b : Fin d) :
    |∫ w, H w * ∑ l, fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l)| ≤
      L * (∑ l, ∫ w, |sospecK μ₀ a b l e w|) * s ^ d := by
  have hGc : ∀ l, ContDiff ℝ 1 fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w)) := fun l ↦
    ((sospec_K_contDiff hlaw a b l e).of_le one_le_two).comp
      ((contDiff_const.sub contDiff_id).const_smul _)
  have hGs : ∀ l, HasCompactSupport fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w)) := fun l ↦
    (sospec_K_compactSupport hlaw hs a b l e).comp_homeomorph
      ((Homeomorph.subLeft y).trans (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs0.ne')))
  have hi : ∀ l, Integrable fun w ↦
      H w * fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l) := fun l ↦
    (hH.continuous.mul (((hGc l).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport ((hGs l).fderiv_apply ℝ _).mul_left
  have hb : ∀ l, |∫ w, H w * fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w
      (basisVec l)| ≤ L * ((∫ w, |sospecK μ₀ a b l e w|) * s ^ d) := by
    intro l
    set G : Vec d → ℝ := fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w)) with hG
    obtain ⟨K, hK⟩ := (hGc l).lipschitzWith_of_hasCompactSupport (hGs l) one_ne_zero
    have h1 := hH.integral_lineDeriv_mul_eq (μ := volume) hK (hGs l) (-basisVec l)
    rw [neg_neg] at h1
    have h2 : ∫ w, H w * fderiv ℝ G w (basisVec l) =
        ∫ w, lineDeriv ℝ H w (-basisVec l) * G w := by
      rw [h1]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp only
      rw [((hGc l).differentiable one_ne_zero w).lineDeriv_eq_fderiv, mul_comm]
    have h3 : ∫ w, |G w| = (∫ w, |sospecK μ₀ a b l e w|) * s ^ d := by
      simp only [hG]
      rw [integral_sub_left_eq_self (fun u ↦ |sospecK μ₀ a b l e (s⁻¹ • u)|) volume y,
        Measure.integral_comp_inv_smul volume (fun u ↦ |sospecK μ₀ a b l e u|),
        Module.finrank_fin_fun, abs_of_nonneg (pow_nonneg hs0.le _), smul_eq_mul, mul_comm]
    rw [h2, ← h3, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((hGc l).continuous.integrable_of_hasCompactSupport
      (hGs l)).abs.const_mul _) (Eventually.of_forall fun w ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (G w)]
    refine mul_le_mul_of_nonneg_right ((norm_lineDeriv_le_of_lipschitz ℝ hH).trans ?_)
      (abs_nonneg _)
    have : ‖(basisVec l : Vec d)‖ ≤ 1 := by
      have : (basisVec l : Vec d) = Pi.single l 1 := by
        funext i; simp [basisVec, Pi.single_apply]
      rw [this, Pi.norm_single, norm_one]
    rw [norm_neg]
    exact mul_le_of_le_one_right L.2 this
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun l _ ↦ hi l]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦ hb l).trans_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Far from `x` the whole-space potential and its gradient are of size `s^d`. -/
private theorem soloc_far_decay {C s ρ r : ℝ} (hC : 0 ≤ C) (hs0 : 0 < s) (hρ : 0 < ρ)
    (hr : ρ ≤ r) :
    C * (1 + r / s) ^ (-(d : ℝ)) ≤ C / ρ ^ d * s ^ d ∧
      C * s * (1 + r / s) ^ (1 - (d : ℝ)) ≤ C / ρ ^ (d - 1) * s ^ d := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hle : ρ / s ≤ 1 + r / s := by
    have := div_le_div_of_nonneg_right hr hs0.le
    linarith
  have h : ∀ m : ℕ, (1 + r / s) ^ (-(m : ℝ)) ≤ s ^ m / ρ ^ m := by
    intro m
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hρ hs0) hle
      (neg_nonpos.2 (Nat.cast_nonneg m))).trans_eq ?_
    rw [Real.rpow_neg (div_pos hρ hs0).le, Real.rpow_natCast, div_pow, inv_div]
  have h1 : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd1, Nat.cast_one, neg_sub]
  refine ⟨(mul_le_mul_of_nonneg_left (h d) hC).trans_eq (by ring), ?_⟩
  rw [h1]
  refine (mul_le_mul_of_nonneg_left (h (d - 1)) (mul_nonneg hC hs0.le)).trans_eq ?_
  conv_rhs => rw [show s ^ d = s * s ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd1]]
  ring

/-- The energy estimate: `U` solves `-ΔU = ∇·E` in `H¹₀(D)`, `V` solves `-ΔV = ∇·J` weakly in `ℝ^d`,
and `φ ∈ C¹_c(D)` is close to `V`. -/
private theorem soloc_energy {U V φ : Vec d → ℝ} {E : Vec d → Vec d} {J : Fin d → Vec d → ℝ}
    {P K K₀ C δ : ℝ}
    (hPoin : ∀ w : ZeroTraceSobolev (cube (0 : Vec d) 0),
      ‖ZeroTraceSobolev.toL2 w‖ ≤ P * ‖ZeroTraceSobolev.gradient w‖)
    (hU1 : ContDiffOn ℝ 1 U (closure (cube (0 : Vec d) 0)))
    (hU0 : ∀ y ∉ cube (0 : Vec d) 0, U y = 0)
    (hUr : U =ᵐ[volume.restrict (cube (0 : Vec d) 0)] sodirR E)
    (hEm : MemLp E 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hV1 : ContDiff ℝ 1 V) (hφ1 : ContDiff ℝ 1 φ) (hφ0 : ∀ y ∉ cube (0 : Vec d) 0, φ y = 0)
    (hJm : ∀ a, MemLp (J a) 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hweak : ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ y, ∑ a, (fderiv ℝ V y (Pi.single a 1) + J a y) * fderiv ℝ ψ y (Pi.single a 1) = 0)
    (hb0 : ∀ y, |V y - φ y| ≤ K₀ * δ)
    (hb1 : ∀ y a, |fderiv ℝ V y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1)| ≤ K * δ)
    (hb2 : ∀ y a, |E y a - J a y| ≤ C * δ) :
    IntegrableOn (fun y ↦ (U y - V y) ^ 2 +
        ∑ a, (fderiv ℝ U y (Pi.single a 1) - fderiv ℝ V y (Pi.single a 1)) ^ 2)
        (cube (0 : Vec d) 0) ∧
      ∫ y in cube (0 : Vec d) 0, ((U y - V y) ^ 2 +
        ∑ a, (fderiv ℝ U y (Pi.single a 1) - fderiv ℝ V y (Pi.single a 1)) ^ 2) ≤
        (2 * (P ^ 2 + 1) * (d * (K + C) ^ 2) + 2 * K₀ ^ 2 + 2 * (d * K ^ 2)) * δ ^ 2 := by
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := soloc_cube
  have hDm : MeasurableSet (cube (0 : Vec d) 0) := hD ▸ measurableSet_ball
  have hDo : IsOpen (cube (0 : Vec d) 0) := hD ▸ isOpen_ball
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, hD]; exact measure_ball_lt_top⟩
  have hvol : volume.real (cube (0 : Vec d) 0) = 1 := by
    rw [hD, measureReal_def, Real.volume_pi_ball _ (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  obtain ⟨θ, hθ⟩ : ∃ θ : Vec d → ℝ, θ = fun y ↦ U y - φ y := ⟨_, rfl⟩
  obtain ⟨hUg, ZU, hZU1, hZU2⟩ := soloc_zerotrace hU1 hU0
  obtain ⟨hθg, Zθ, hZθ1, hZθ2⟩ := soloc_zerotrace (g := θ) (hθ ▸ hU1.sub hφ1.contDiffOn)
    fun y hy ↦ by simp only [hθ, hU0 y hy, hφ0 y hy, sub_zero]
  obtain ⟨u, hu1, hu2⟩ := sodir_h10 E
  obtain ⟨zU, hzU1, hzU2⟩ := sodir_exists_h10 ZU
  obtain ⟨zθ, -, hzθ2⟩ := sodir_exists_h10 Zθ
  have hUgrad : shellResponseGrad E =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun y a ↦ fderiv ℝ U y (Pi.single a 1) := by
    have h1 : u.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] zU.toFun :=
      hu1.trans (hUr.symm.trans (hZU1.symm.trans hzU1.symm))
    exact hu2.symm.trans ((soloc_grad_unique u zU h1).trans (hzU2.trans hZU2))
  have hθgrad := hzθ2.trans hZθ2
  obtain ⟨T, hT⟩ : ∃ T : Fin d → Vec d → ℝ, T = fun a y ↦ fderiv ℝ θ y (Pi.single a 1) :=
    ⟨_, rfl⟩
  have hTm : ∀ a, MemLp (T a) 2 (volume.restrict (cube (0 : Vec d) 0)) := fun a ↦ hT ▸ hθg a
  have hEam : ∀ a, MemLp (fun y ↦ E y a) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    memLp_pi_iff.1 hEm
  have hVm : ∀ a, MemLp (fun y ↦ fderiv ℝ V y (Pi.single a 1)) 2
      (volume.restrict (cube (0 : Vec d) 0)) := fun a ↦
    sodir_memLp_of_continuous ((hV1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hφm : ∀ a, MemLp (fun y ↦ fderiv ℝ φ y (Pi.single a 1)) 2
      (volume.restrict (cube (0 : Vec d) 0)) := fun a ↦
    sodir_memLp_of_continuous ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hMm : ∀ a, MemLp (fun y ↦ (fderiv ℝ V y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1)) -
      (E y a - J a y)) 2 (volume.restrict (cube (0 : Vec d) 0)) := fun a ↦
    ((hVm a).sub (hφm a)).sub ((hEam a).sub (hJm a))
  have hfd : ∀ y ∈ cube (0 : Vec d) 0, ∀ a,
      T a y = fderiv ℝ U y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1) := by
    intro y hy a
    have h1 : DifferentiableAt ℝ U y := (hU1.differentiableOn one_ne_zero).differentiableAt
      (mem_of_superset (hDo.mem_nhds hy) subset_closure)
    simp only [hT, hθ]
    rw [fderiv_fun_sub h1 (hφ1.differentiable one_ne_zero y), _root_.sub_apply]
  have hi1 : IntegrableOn (fun y ↦ ∑ a, T a y ^ 2) (cube (0 : Vec d) 0) :=
    integrable_finsetSum _ fun a _ ↦ (hTm a).integrable_sq
  -- the two weak equations, tested with `θ`, give `∫|∇θ|² = ∫ (∇(V - φ) - (E - J))·∇θ`
  have h1 : ∫ y in cube (0 : Vec d) 0, ∑ a, T a y ^ 2 =
      ∫ y in cube (0 : Vec d) 0, ∑ a, ((fderiv ℝ V y (Pi.single a 1) -
        fderiv ℝ φ y (Pi.single a 1)) - (E y a - J a y)) * T a y := by
    have hi3 : IntegrableOn (fun y ↦ ∑ a, fderiv ℝ U y (Pi.single a 1) * T a y)
        (cube (0 : Vec d) 0) :=
      integrable_finsetSum _ fun a _ ↦ (hUg a).integrable_mul (hTm a)
    have hi4 : IntegrableOn (fun y ↦ ∑ a, E y a * T a y) (cube (0 : Vec d) 0) :=
      integrable_finsetSum _ fun a _ ↦ (hEam a).integrable_mul (hTm a)
    have hi6 : IntegrableOn (fun y ↦ ∑ a, (fderiv ℝ V y (Pi.single a 1) + J a y) * T a y)
        (cube (0 : Vec d) 0) :=
      integrable_finsetSum _ fun a _ ↦ ((hVm a).add (hJm a)).integrable_mul (hTm a)
    have eq1 : ∫ y in cube (0 : Vec d) 0, ∑ a, fderiv ℝ U y (Pi.single a 1) * T a y =
        -∫ y in cube (0 : Vec d) 0, ∑ a, E y a * T a y := by
      have h2 : ∫ y in cube (0 : Vec d) 0, vecDot (shellResponseGrad E y) (zθ.grad y) =
          ∫ y in cube (0 : Vec d) 0, ∑ a, fderiv ℝ U y (Pi.single a 1) * T a y :=
        integral_congr_ae (by
          filter_upwards [hUgrad, hθgrad] with y h3 h4
          simp only [vecDot, h3, h4, hT])
      have h3 : ∫ y in cube (0 : Vec d) 0, vecDot (E y) (zθ.grad y) =
          ∫ y in cube (0 : Vec d) 0, ∑ a, E y a * T a y :=
        integral_congr_ae (by
          filter_upwards [hθgrad] with y h4
          simp only [vecDot, h4, hT])
      rw [← h2, ← h3]
      exact sodir_proj hEm zθ
    have eq2 : ∫ y in cube (0 : Vec d) 0,
        ∑ a, (fderiv ℝ V y (Pi.single a 1) + J a y) * T a y = 0 := by
      refine (integral_congr_ae ?_).trans (soloc_weak_h10
        (F := fun a y ↦ fderiv ℝ V y (Pi.single a 1) + J a y)
        (fun a ↦ (hVm a).add (hJm a)) hweak zθ)
      filter_upwards [hθgrad] with y h4
      simp only [h4, hT]
    have h5 : ∫ y in cube (0 : Vec d) 0, ∑ a, T a y ^ 2 =
        ∫ y in cube (0 : Vec d) 0, (∑ a, fderiv ℝ U y (Pi.single a 1) * T a y +
          ∑ a, E y a * T a y - ∑ a, (fderiv ℝ V y (Pi.single a 1) + J a y) * T a y +
          ∑ a, ((fderiv ℝ V y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1)) -
            (E y a - J a y)) * T a y) := by
      refine setIntegral_congr_fun hDm fun y hy ↦ ?_
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hfd y hy a]
      ring
    have hi7 : IntegrableOn (fun y ↦ ∑ a, ((fderiv ℝ V y (Pi.single a 1) -
        fderiv ℝ φ y (Pi.single a 1)) - (E y a - J a y)) * T a y) (cube (0 : Vec d) 0) :=
      integrable_finsetSum _ fun a _ ↦ (hMm a).integrable_mul (hTm a)
    have hi8 : IntegrableOn (fun y ↦ ∑ a, fderiv ℝ U y (Pi.single a 1) * T a y +
        ∑ a, E y a * T a y) (cube (0 : Vec d) 0) := hi3.add hi4
    have hi9 : IntegrableOn (fun y ↦ ∑ a, fderiv ℝ U y (Pi.single a 1) * T a y +
        ∑ a, E y a * T a y - ∑ a, (fderiv ℝ V y (Pi.single a 1) + J a y) * T a y)
        (cube (0 : Vec d) 0) := hi8.sub hi6
    rw [h5, integral_add hi9 hi7, integral_sub hi8 hi6, integral_add hi3 hi4, eq1, eq2,
      neg_add_cancel, sub_zero, zero_add]
  have hT2 : ∫ y in cube (0 : Vec d) 0, ∑ a, T a y ^ 2 ≤ d * (K + C) ^ 2 * δ ^ 2 := by
    have h4 : ∫ y in cube (0 : Vec d) 0, ∑ a, ((fderiv ℝ V y (Pi.single a 1) -
          fderiv ℝ φ y (Pi.single a 1)) - (E y a - J a y)) * T a y ≤
        ∫ y in cube (0 : Vec d) 0, ((∑ a, T a y ^ 2) / 2 + d * ((K + C) * δ) ^ 2 / 2) := by
      refine integral_mono (integrable_finsetSum _ fun a _ ↦ (hMm a).integrable_mul (hTm a))
        ((hi1.div_const 2).add (integrable_const _)) fun y ↦ ?_
      have h5 : ∀ a, ((fderiv ℝ V y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1)) -
          (E y a - J a y)) * T a y ≤ T a y ^ 2 / 2 + ((K + C) * δ) ^ 2 / 2 := by
        intro a
        have h6 : |(fderiv ℝ V y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1)) -
            (E y a - J a y)| ≤ (K + C) * δ := by
          rw [add_mul]
          exact (abs_sub _ _).trans (add_le_add (hb1 y a) (hb2 y a))
        have h7 := sq_le_sq' (abs_le.1 h6).1 (abs_le.1 h6).2
        nlinarith only [h7, sq_nonneg (((fderiv ℝ V y (Pi.single a 1) -
          fderiv ℝ φ y (Pi.single a 1)) - (E y a - J a y)) - T a y)]
      refine (Finset.sum_le_sum fun a _ ↦ h5 a).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    rw [integral_add (hi1.div_const 2) (integrable_const _), integral_div, setIntegral_const,
      hvol, one_smul, ← h1, mul_pow] at h4
    linarith only [h4]
  -- Poincaré
  have hθ2 : ∫ y in cube (0 : Vec d) 0, θ y ^ 2 ≤
      P ^ 2 * ∫ y in cube (0 : Vec d) 0, ∑ a, T a y ^ 2 := by
    have h2 : ∫ y in cube (0 : Vec d) 0, θ y ^ 2 = ‖ZeroTraceSobolev.toL2 Zθ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hZθ1] with y hy
      rw [hy]
      simp [sq]
    have h3 : ∫ y in cube (0 : Vec d) 0, ∑ a, T a y ^ 2 = ‖ZeroTraceSobolev.gradient Zθ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sodir_inner]
      refine integral_congr_ae ?_
      filter_upwards [hZθ2] with y hy
      change _ = vecDot (sodirGrad Zθ y) (sodirGrad Zθ y)
      simp only [vecDot, hy, hT, sq]
    rw [h2, h3, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hPoin Zθ) 2
  have hUm : MemLp U 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (Lp.memLp (ZeroTraceSobolev.toL2 ZU)).ae_eq hZU1
  have hθm : MemLp θ 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (Lp.memLp (ZeroTraceSobolev.toL2 Zθ)).ae_eq hZθ1
  have hint : IntegrableOn (fun y ↦ (U y - V y) ^ 2 +
      ∑ a, (fderiv ℝ U y (Pi.single a 1) - fderiv ℝ V y (Pi.single a 1)) ^ 2)
      (cube (0 : Vec d) 0) :=
    (hUm.sub (sodir_memLp_of_continuous hV1.continuous)).integrable_sq.add
      (integrable_finsetSum _ fun a _ ↦ ((hUg a).sub (hVm a)).integrable_sq)
  refine ⟨hint, ?_⟩
  have hi5 : IntegrableOn (fun y ↦ 2 * θ y ^ 2 + 2 * ∑ a, T a y ^ 2) (cube (0 : Vec d) 0) :=
    (hθm.integrable_sq.const_mul 2).add (hi1.const_mul 2)
  have h6 : ∫ y in cube (0 : Vec d) 0, ((U y - V y) ^ 2 +
      ∑ a, (fderiv ℝ U y (Pi.single a 1) - fderiv ℝ V y (Pi.single a 1)) ^ 2) ≤
      ∫ y in cube (0 : Vec d) 0, ((2 * θ y ^ 2 + 2 * ∑ a, T a y ^ 2) +
        (2 * (K₀ * δ) ^ 2 + d * (2 * (K * δ) ^ 2))) := by
    refine setIntegral_mono_on hint (hi5.add (integrable_const _)) hDm fun y hy ↦ ?_
    have h2 : (U y - V y) ^ 2 ≤ 2 * θ y ^ 2 + 2 * (K₀ * δ) ^ 2 := by
      have h3 : U y - V y = θ y - (V y - φ y) := by simp only [hθ]; ring
      have h4 := sq_le_sq' (abs_le.1 (hb0 y)).1 (abs_le.1 (hb0 y)).2
      rw [h3]
      nlinarith only [h4, sq_nonneg (θ y + (V y - φ y))]
    have h5 : ∀ a, (fderiv ℝ U y (Pi.single a 1) - fderiv ℝ V y (Pi.single a 1)) ^ 2 ≤
        2 * T a y ^ 2 + 2 * (K * δ) ^ 2 := by
      intro a
      have h3 : fderiv ℝ U y (Pi.single a 1) - fderiv ℝ V y (Pi.single a 1) =
          T a y - (fderiv ℝ V y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1)) := by
        rw [hfd y hy a]; ring
      have h4 := sq_le_sq' (abs_le.1 (hb1 y a)).1 (abs_le.1 (hb1 y a)).2
      rw [h3]
      nlinarith only [h4, sq_nonneg (T a y +
        (fderiv ℝ V y (Pi.single a 1) - fderiv ℝ φ y (Pi.single a 1)))]
    have h8 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ h5 a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h8
    linarith only [h2, h8]
  rw [integral_add hi5 (integrable_const _), integral_add (hθm.integrable_sq.const_mul 2)
    (hi1.const_mul 2), integral_const_mul, integral_const_mul, setIntegral_const, hvol,
    one_smul, mul_pow, mul_pow] at h6
  have h9 := mul_le_mul_of_nonneg_left hT2 (show (0 : ℝ) ≤ 2 * (P ^ 2 + 1) by positivity)
  linarith only [h6, h9, hθ2]

omit [NeZero d] in
/-- The bounds for the cut-off whole-space potential. -/
private theorem soloc_cutoff_bound {x : Vec d} (η : ContDiffBump x) {V : Vec d → ℝ}
    (hV1 : ContDiff ℝ 1 V) {B K₀ K₁ δ : ℝ} (hB : ∀ y, ‖fderiv ℝ η y‖ ≤ B) (hK₀ : 0 ≤ K₀)
    (hK₁ : 0 ≤ K₁) (hδ : 0 ≤ δ)
    (hfar : ∀ y, η.rIn ≤ dist y x → |V y| ≤ K₀ * δ ∧
      ∀ a, |fderiv ℝ V y (Pi.single a 1)| ≤ K₁ * δ) (y : Vec d) :
    |V y - η y * V y| ≤ K₀ * δ ∧ ∀ a,
      |fderiv ℝ V y (Pi.single a 1) - fderiv ℝ (fun y ↦ η y * V y) y (Pi.single a 1)| ≤
        (K₁ + K₀ * B) * δ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hη1 : ContDiff ℝ 1 η := η.contDiff
  rcases lt_or_ge (dist y x) η.rIn with hy | hy
  · have h1 : (fun z ↦ η z * V z) =ᶠ[𝓝 y] V := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hy)] with z hz
      rw [η.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
    have h2 : η y = 1 := η.one_of_mem_closedBall (mem_closedBall.2 hy.le)
    refine ⟨?_, fun a ↦ ?_⟩
    · rw [h2, one_mul, sub_self, abs_zero]
      exact mul_nonneg hK₀ hδ
    · rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h1, sub_self, abs_zero]
      exact mul_nonneg (add_nonneg hK₁ (mul_nonneg hK₀ hB0)) hδ
  · obtain ⟨h1, h2⟩ := hfar y hy
    have h3 : |1 - η y| ≤ 1 :=
      abs_le.2 ⟨by linarith [η.le_one (x := y)], by linarith [η.nonneg (x := y)]⟩
    refine ⟨?_, fun a ↦ ?_⟩
    · rw [← one_sub_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h1
    have h4 : fderiv ℝ V y (Pi.single a 1) - fderiv ℝ (fun y ↦ η y * V y) y (Pi.single a 1) =
        (1 - η y) * fderiv ℝ V y (Pi.single a 1) - V y * fderiv ℝ η y (Pi.single a 1) := by
      rw [fderiv_fun_mul (hη1.differentiable one_ne_zero y) (hV1.differentiable one_ne_zero y)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    have h5 : |fderiv ℝ η y (Pi.single a 1)| ≤ B := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact hB y
    rw [h4, add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans (h2 a)
    · rw [abs_mul, mul_right_comm]
      exact mul_le_mul h1 h5 (abs_nonneg _) (mul_nonneg hK₀ hδ)

/-- **Localization**, `(e.second.dirichlet)`: for `x ∈ D`, in `L^∞` for `𝖩_s - 𝖩^∞_s(· - x)` and in
`H¹(D)` for `𝖴_s - 𝖴^∞_s(· - x)`, with `𝖶 = ∇𝖴`. -/
theorem soloc_dirichlet (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ABKModel d, M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ →
      PointRangeDependence M → IsRotationInvariant M → ∀ s : ℝ, 0 < s →
        (∀ (y : Vec d) (a b : Fin d),
          |soloc_J μ₀ k e s x y a b - soloc_Jinf μ₀ hd k e s (y - x) a b| ≤ C * s ^ d) ∧
        IntegrableOn (fun y ↦ ∑ b,
          ((soloc_U μ₀ k e s x y b - soloc_Uinf μ₀ hd k e s (y - x) b) ^ 2 +
            ∑ a, (soloc_W μ₀ k e s x y a b - soloc_Winf μ₀ hd k e s (y - x) a b) ^ 2))
          (cube (0 : Vec d) 0) ∧
        ∫ y in cube (0 : Vec d) 0, ∑ b,
          ((soloc_U μ₀ k e s x y b - soloc_Uinf μ₀ hd k e s (y - x) b) ^ 2 +
            ∑ a, (soloc_W μ₀ k e s x y a b - soloc_Winf μ₀ hd k e s (y - x) a b) ^ 2) ≤
          (C * s ^ d) ^ 2 := by
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := soloc_cube
  have hxn : ‖x‖ < 1 / 2 := by rwa [hD, mem_ball_zero_iff] at hx
  set ρ : ℝ := (1 / 2 - ‖x‖) / 4 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  let η : ContDiffBump x := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hη1 : ContDiff ℝ 1 η := η.contDiff
  obtain ⟨B, hB⟩ := (hη1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (η.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨H, ⟨L, hHL⟩, hH0, -, -, hHrep⟩ := sorepr_formula k hx
  obtain ⟨CD, hCD0, hCD⟩ := soloc_decay μ₀ hd k e
  obtain ⟨P, hP0, hPoin⟩ := Model.exists_poincare_zeroTraceSobolev
    (cube_isDomain (0 : Vec d) 0).1 (cube_isDomain (0 : Vec d) 0).2.1
  set K₀ : ℝ := CD / ρ ^ (d - 1) with hK₀
  set K : ℝ := CD / ρ ^ d + K₀ * B with hK
  set C₁ : ℝ := L * ∑ a, ∑ b, ∑ l, ∫ w, |sospecK μ₀ a b l e w| with hC₁
  set A : ℝ := d * (2 * (P ^ 2 + 1) * (d * (K + C₁) ^ 2) + 2 * K₀ ^ 2 + 2 * (d * K ^ 2)) with hA
  have hK₀0 : 0 ≤ K₀ := div_nonneg hCD0 (pow_nonneg hρ.le _)
  have hK0 : 0 ≤ K := add_nonneg (div_nonneg hCD0 (pow_nonneg hρ.le _)) (mul_nonneg hK₀0 hB0)
  have hC₁0 : 0 ≤ C₁ := mul_nonneg L.2 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C₁ + √A, add_nonneg hC₁0 (Real.sqrt_nonneg _), fun M hlaw hs hR s hs0 ↦ ?_⟩
  have hsd : 0 ≤ s ^ d := pow_nonneg hs0.le d
  have hJ : ∀ (y : Vec d) (a b : Fin d),
      |soloc_J μ₀ k e s x y a b - soloc_Jinf μ₀ hd k e s (y - x) a b| ≤ C₁ * s ^ d := by
    intro y a b
    rw [soloc_J_repr hlaw hs hR hd k e hs0 hx hHL.continuous hH0 hHrep y a b, add_sub_cancel_left]
    refine (soloc_corrector_bound hlaw hs hHL e hs0 y a b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ L.2) hsd)
    have h0 : ∀ a b : Fin d, 0 ≤ ∑ l, ∫ w, |sospecK μ₀ a b l e w| := fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    exact (Finset.single_le_sum (fun b _ ↦ h0 a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b, ∑ l, ∫ w, |sospecK μ₀ a b l e w|)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ h0 a b) (Finset.mem_univ a))
  refine ⟨fun y a b ↦ (hJ y a b).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hsd), ?_⟩
  -- the bound for each column
  have hcol : ∀ b, IntegrableOn (fun y ↦
        (soloc_U μ₀ k e s x y b - soloc_Uinf μ₀ hd k e s (y - x) b) ^ 2 +
          ∑ a, (soloc_W μ₀ k e s x y a b - soloc_Winf μ₀ hd k e s (y - x) a b) ^ 2)
        (cube (0 : Vec d) 0) ∧
      ∫ y in cube (0 : Vec d) 0,
        ((soloc_U μ₀ k e s x y b - soloc_Uinf μ₀ hd k e s (y - x) b) ^ 2 +
          ∑ a, (soloc_W μ₀ k e s x y a b - soloc_Winf μ₀ hd k e s (y - x) a b) ^ 2) ≤
        (2 * (P ^ 2 + 1) * (d * (K + C₁) ^ 2) + 2 * K₀ ^ 2 + 2 * (d * K ^ 2)) * (s ^ d) ^ 2 := by
    intro b
    obtain ⟨V, hV⟩ : ∃ V : Vec d → ℝ, V = fun y ↦ soloc_Uinf μ₀ hd k e s (y - x) b := ⟨_, rfl⟩
    obtain ⟨hR1, hU0, -⟩ := soloc_profiles hlaw k e hs0 hx b
    have hcont := fun a ↦ soloc_inf_continuous hlaw hs hR hd k e hs0 a b
    have hVd : ∀ y, HasFDerivAt V (∑ a, soloc_Winf μ₀ hd k e s (y - x) a b •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a) y := fun y ↦ by
      have := (soloc_Uinf_hasFDerivAt hlaw hs hR hd k e hs0 b (y - x)).comp y
        ((hasFDerivAt_id y).sub_const x)
      rw [ContinuousLinearMap.comp_id] at this
      rw [hV]
      exact this
    have hVa : ∀ y a, fderiv ℝ V y (Pi.single a 1) = soloc_Winf μ₀ hd k e s (y - x) a b := by
      intro y a
      rw [(hVd y).fderiv]
      simp [Pi.single_apply]
    have hV1 : ContDiff ℝ 1 V := by
      refine contDiff_one_iff_fderiv.2 ⟨fun y ↦ (hVd y).differentiableAt, ?_⟩
      rw [funext fun y ↦ (hVd y).fderiv]
      exact continuous_finsetSum _ fun a _ ↦
        ((hcont a).2.1.comp (continuous_id.sub continuous_const)).smul continuous_const
    have hfar : ∀ y, η.rIn ≤ dist y x → |V y| ≤ K₀ * s ^ d ∧
        ∀ a, |fderiv ℝ V y (Pi.single a 1)| ≤ CD / ρ ^ d * s ^ d := by
      intro y hy
      change ρ ≤ dist y x at hy
      rw [dist_eq_norm] at hy
      have h1 := soloc_far_decay (d := d) hCD0 hs0 hρ hy
      have h2 := fun a ↦ hCD M hlaw hs hR s hs0 (y - x) a b
      refine ⟨?_, fun a ↦ ?_⟩
      · rw [hV]
        exact ((h2 ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩).2.2).trans h1.2
      · rw [hVa]
        exact ((h2 a).2.1).trans h1.1
    have hcut := soloc_cutoff_bound η hV1 hB hK₀0 (div_nonneg hCD0 (pow_nonneg hρ.le d)) hsd hfar
    have hφ0 : ∀ y ∉ cube (0 : Vec d) 0, η y * V y = 0 := by
      intro y hy
      rw [hD, mem_ball_zero_iff, not_lt] at hy
      have h1 : η.rOut ≤ dist y x := by
        change 2 * ρ ≤ dist y x
        have := norm_sub_norm_le y x
        rw [dist_eq_norm]
        linarith
      rw [η.zero_of_le_dist h1, zero_mul]
    have hEm : MemLp (fun y ↦ soloc_J μ₀ k e s x y *ᵥ Pi.single b 1) 2
        (volume.restrict (cube (0 : Vec d) 0)) :=
      sodir_memLp_of_continuous (soloc_J_datum hlaw k e hs0 hx b).1.continuous
    have hJm : ∀ a, MemLp (fun y ↦ soloc_Jinf μ₀ hd k e s (y - x) a b) 2
        (volume.restrict (cube (0 : Vec d) 0)) := fun a ↦
      sodir_memLp_of_continuous ((hcont a).1.comp (continuous_id.sub continuous_const))
    have hweak : ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        ∫ y, ∑ a, (fderiv ℝ V y (Pi.single a 1) + soloc_Jinf μ₀ hd k e s (y - x) a b) *
          fderiv ℝ ψ y (Pi.single a 1) = 0 := by
      intro ψ hψ hψc
      have h2 := soloc_inf_weak hlaw hs hR hd k e hs0 b (φ := fun z ↦ ψ (z + x))
        (hψ.comp (contDiff_id.add contDiff_const)) (hψc.comp_homeomorph (Homeomorph.addRight x))
      rw [← integral_add_right_eq_self _ x]
      simpa only [fderiv_comp_add_right, hVa, add_sub_cancel_right] using h2
    have h3 := soloc_energy (U := fun y ↦ soloc_U μ₀ k e s x y b) (V := V)
      (φ := fun y ↦ η y * V y) (E := fun y ↦ soloc_J μ₀ k e s x y *ᵥ Pi.single b 1)
      (J := fun a y ↦ soloc_Jinf μ₀ hd k e s (y - x) a b) (P := P) (K := K) (K₀ := K₀) (C := C₁)
      (δ := s ^ d) hPoin hR1.1 hU0 hR1.2.1 hEm hV1 (η.contDiff.mul hV1) hφ0 hJm hweak
      (fun y ↦ (hcut y).1) (fun y a ↦ (hcut y).2 a) (fun y a ↦ by
        simp only [mulVec_single_one, col_apply]
        exact hJ y a b)
    have hW : ∀ y a, soloc_W μ₀ k e s x y a b - soloc_Winf μ₀ hd k e s (y - x) a b =
        fderiv ℝ (fun y ↦ soloc_U μ₀ k e s x y b) y (Pi.single a 1) -
          fderiv ℝ V y (Pi.single a 1) := fun y a ↦ by
      rw [hVa]; rfl
    have hV' : ∀ y, soloc_Uinf μ₀ hd k e s (y - x) b = V y := fun y ↦ by rw [hV]
    simp only [hW, hV']
    exact h3
  have hi : IntegrableOn (fun y ↦ ∑ b,
      ((soloc_U μ₀ k e s x y b - soloc_Uinf μ₀ hd k e s (y - x) b) ^ 2 +
        ∑ a, (soloc_W μ₀ k e s x y a b - soloc_Winf μ₀ hd k e s (y - x) a b) ^ 2))
      (cube (0 : Vec d) 0) := integrable_finsetSum _ fun b _ ↦ (hcol b).1
  refine ⟨hi, ?_⟩
  rw [integral_finsetSum _ fun b _ ↦ (hcol b).1]
  refine (Finset.sum_le_sum fun b _ ↦ (hcol b).2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← hA,
    mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc A = √A ^ 2 := (Real.sq_sqrt hA0).symm
    _ ≤ (C₁ + √A) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hC₁0) 2

end IntermittentField
