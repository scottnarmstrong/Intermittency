module

public import IntermittentField.Second.Green.Reflect
public import IntermittentField.Second.Dirichlet.Proj
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Second.Frac.Energy
import IntermittentField.Second.H10.Weak

/-! # The weak form of `-Δ𝓡F = ∇·F` on `D`

`sections/10-second.tex:59-69` (Lemma 13.2(i)). For `F ∈ C¹(D̄)` the gradient of `𝓡F` is tested against
`H¹₀(D)` functions (`sgweak_form`), and against smooth functions which only vanish on `∂D`
(`sgweak_vanishing`): this is the test function `φ^♯` of the paper.
-/

public section

open MeasureTheory SpontaneousStochasticity Homogenization AnomalousScaling Filter Set
open scoped ENNReal Topology

namespace IntermittentField

variable {d : ℕ}

theorem sgweak_closure : closure (openCube (0 : Vec d) 1) =
    Set.univ.pi fun _ : Fin d => Icc (-(1 / 2) : ℝ) (1 / 2) := by
  rw [openCube, closure_pi_set]
  simp only [Pi.zero_apply, zero_sub, zero_add]
  rw [closure_Ioo (by norm_num)]

/-- A smooth function compactly supported in `U` is an element of `H¹₀(U)`. -/
private noncomputable def sgweak_h10 {U : Set (Vec d)} (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) : H10Function U where
  toFun := ψ
  grad := fun x i => fderiv ℝ ψ x (basisVec i)
  memL2 := (hψ.continuous.memLp_of_hasCompactSupport hc).restrict _
  gradMemL2 := fun i => (((hψ.continuous_fderiv (by norm_num)).clm_apply
    continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _)).restrict _
  hasWeakGradient := HasWeakGradientOn.of_contDiff (hψ.of_le (by norm_num))
  approx := fun _ => ψ
  approx_smooth := fun _ => hψ
  approx_hasCompactSupport := fun _ => hc
  approx_support_subset := fun _ => hs
  tendsto_approx := by simp
  tendsto_approx_grad := fun i => by simp

/-- `L²` convergence passes to the pairing with an `L²` function. -/
private theorem sgweak_tendsto {μ : Measure (Vec d)} {g φ : Vec d → ℝ} {φn : ℕ → Vec d → ℝ}
    (hg : MemLp g 2 μ) (hφn : ∀ n, MemLp (φn n) 2 μ) (hφ : MemLp φ 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => φn n x - φ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g x * φn n x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
  have e : ∀ {u : Vec d → ℝ} (hu : MemLp u 2 μ),
      inner ℝ (hg.toLp g) (hu.toLp u) = ∫ x, g x * u x ∂μ := fun hu => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' φn hφn φ hφ).2 h
  have h3 := (tendsto_const_nhds (x := hg.toLp g)).inner (𝕜 := ℝ) h2
  rw [e hφ] at h3
  exact h3.congr fun n => e (hφn n)

/-- Integration by parts on `D` for `z ∈ H¹₀(D)` against a test function which need not vanish on `∂D`. -/
theorem sgweak_parts (z : H10Function (cube (0 : Vec d) 0)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (k : Fin d) :
    ∫ x in cube (0 : Vec d) 0, z.toFun x * fderiv ℝ ψ x (basisVec k) =
      -∫ x in cube (0 : Vec d) 0, z.grad x k * ψ x := by
  have hψ2 : MemLp ψ 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (hψ.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hdψ : Continuous fun x => fderiv ℝ ψ x (basisVec k) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψ2 : MemLp (fun x => fderiv ℝ ψ x (basisVec k)) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (hdψ.memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _)).restrict _
  have ha : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (z.approx n) := z.approx_smooth
  have hac : ∀ n, HasCompactSupport (z.approx n) := z.approx_hasCompactSupport
  have hda : ∀ n, Continuous fun x => fderiv ℝ (z.approx n) x (basisVec k) := fun n =>
    ((ha n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hn : ∀ n, ∫ x in cube (0 : Vec d) 0, fderiv ℝ ψ x (basisVec k) * z.approx n x =
      -∫ x in cube (0 : Vec d) 0, ψ x * fderiv ℝ (z.approx n) x (basisVec k) := by
    intro n
    have h0 : ∀ x ∉ cube (0 : Vec d) 0, x ∉ tsupport (z.approx n) := fun x hx h =>
      hx (z.approx_support_subset n h)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (h0 x hx), mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ (h0 x hx), zero_apply, mul_zero]]
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := ψ) (g := z.approx n)
      (v := basisVec k) (μ := volume)
      ((hdψ.mul (ha n).continuous).integrable_of_hasCompactSupport (hac n).mul_left)
      ((hψ.continuous.mul (hda n)).integrable_of_hasCompactSupport hc.mul_right)
      ((hψ.continuous.mul (ha n).continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hψ.differentiable (by norm_num) x)
      (fun x _ => (ha n).differentiable (by norm_num) x)
    rw [h, neg_neg]
  have hL := sgweak_tendsto hdψ2 (fun n => ((ha n).continuous.memLp_of_hasCompactSupport
    (hac n)).restrict _) z.memL2 z.tendsto_approx
  have hR := (sgweak_tendsto hψ2 (fun n => ((hda n).memLp_of_hasCompactSupport
    ((hac n).fderiv_apply (𝕜 := ℝ) _)).restrict _) (z.gradMemL2 k) (z.tendsto_approx_grad k)).neg
  simp only [mul_comm (z.toFun _), mul_comm (z.grad _ k)]
  exact tendsto_nhds_unique (hL.congr hn) hR

/-- The data of a `C¹(D̄)` field: `F` and `∇·F` are bounded on `D`. -/
theorem sgweak_bounds {F : Vec d → Vec d} (hF : ContDiffOn ℝ 1 F (closure (openCube (0 : Vec d) 1))) :
    (∃ M : ℝ, ∀ x ∈ openCube (0 : Vec d) 1, |∑ i, fderiv ℝ F x (basisVec i) i| ≤ M) ∧
      MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  have hcpt : IsCompact (closure (openCube (0 : Vec d) 1)) := by
    rw [sgweak_closure]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hopen : IsOpen (openCube (0 : Vec d) 1) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hud : UniqueDiffOn ℝ (closure (openCube (0 : Vec d) 1)) := by
    refine uniqueDiffOn_convex (convex_pi fun _ _ => convex_Ioo _ _).closure
      ⟨0, interior_maximal subset_closure hopen (mem_univ_pi.2 fun _ => by norm_num)⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (hF.continuousOn_fderivWithin hud le_rfl)
    refine ⟨∑ _i : Fin d, M, fun x hx => ?_⟩
    have e : fderiv ℝ F x = fderivWithin ℝ F (closure (openCube (0 : Vec d) 1)) x :=
      (fderivWithin_of_mem_nhds (mem_of_superset (hopen.mem_nhds hx) subset_closure)).symm
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hb : ‖(basisVec i : Vec d)‖ ≤ 1 := by
      rw [basisVec, Pi.norm_single, norm_one]
    rw [e]
    exact (norm_le_pi_norm _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul (hM x (subset_closure hx)) hb (norm_nonneg _)
        ((norm_nonneg _).trans (hM x (subset_closure hx)))).trans_eq (mul_one M)))
  · obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hF.continuousOn
    have hm : MeasurableSet (cube (0 : Vec d) 0) := by
      rw [sofrac_cube_eq]; exact sgref_measurableSet _ _
    refine sodir_memLp ?_ (C := C) fun x hx => hC x (subset_closure (sofrac_cube_eq ▸ hx))
    exact (hF.continuousOn.mono (by rw [sofrac_cube_eq]; exact subset_closure)).aestronglyMeasurable hm

variable [NeZero d] {F : Vec d → Vec d}

/-- `∫_D ∇𝓡F · ∇z = ∫_D (∇·F) z` for `z ∈ H¹₀(D)`. -/
theorem sgweak_form (hF : ContDiffOn ℝ 1 F (closure (openCube (0 : Vec d) 1)))
    (z : H10Function (cube (0 : Vec d) 0)) :
    ∫ x in cube (0 : Vec d) 0, vecDot (shellResponseGrad F x) (z.grad x) =
      ∫ x in cube (0 : Vec d) 0, (∑ i, fderiv ℝ F x (basisVec i) i) * z.toFun x := by
  obtain ⟨⟨M, hM⟩, hFm⟩ := sgweak_bounds hF
  rw [sodir_proj hFm z, neg_eq_iff_eq_neg]
  have hopen : IsOpen (openCube (0 : Vec d) 1) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hm : MeasurableSet (cube (0 : Vec d) 0) := by rw [sofrac_cube_eq]; exact sgref_measurableSet _ _
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compare_cube_domain (0 : Vec d) 0).2.2.1.lt_top⟩
  set f : Vec d → ℝ := fun x => ∑ i, fderiv ℝ F x (basisVec i) i with hf
  have hfm : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)) := by
    refine MemLp.of_bound ?_ M ((ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx =>
      hM x (sofrac_cube_eq ▸ hx)))
    exact (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ F _)).aestronglyMeasurable
  have hFi : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    memLp_pi_iff.1 hFm
  -- integration by parts against the approximants
  have hn : ∀ n, ∑ i, ∫ x in cube (0 : Vec d) 0, F x i * fderiv ℝ (z.approx n) x (basisVec i) =
      -∫ x in cube (0 : Vec d) 0, f x * z.approx n x := by
    intro n
    set ψ := z.approx n with hψdef
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := z.approx_smooth n
    have hc : HasCompactSupport ψ := z.approx_hasCompactSupport n
    have hs : tsupport ψ ⊆ openCube (0 : Vec d) 1 := sofrac_cube_eq ▸ z.approx_support_subset n
    have hout : ∀ x ∉ cube (0 : Vec d) 0, x ∉ tsupport ψ := fun x hx h => hx (sofrac_cube_eq ▸ hs h)
    have hψ0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have hψ1 : ∀ (v : Vec d), ∀ x ∉ tsupport ψ, fderiv ℝ ψ x v = 0 := fun v x hx => by
      rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]
    -- a function continuous on `D` times one supported on `tsupport ψ` is integrable
    have hint : ∀ a b : Vec d → ℝ, ContinuousOn a (openCube (0 : Vec d) 1) → Continuous b →
        (∀ x ∉ tsupport ψ, b x = 0) → Integrable (fun x => a x * b x) := fun a b ha hb h0 =>
      (((ha.mono hs).mul hb.continuousOn).integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
        fun x hx => by rw [Pi.mul_apply, h0 x hx, mul_zero]
    have hFd : ∀ i, ContDiffOn ℝ 1 (fun x => F x i) (openCube (0 : Vec d) 1) := fun i =>
      (contDiffOn_pi.1 hF i).mono subset_closure
    have hdF : ∀ i, ContinuousOn (fun x => fderiv ℝ (fun x => F x i) x (basisVec i))
        (openCube (0 : Vec d) 1) := fun i =>
      ((hFd i).continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
    have hdψ : ∀ i, Continuous fun x => fderiv ℝ ψ x (basisVec i) := fun i =>
      (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hibp : ∀ i, ∫ x in cube (0 : Vec d) 0, F x i * fderiv ℝ ψ x (basisVec i) =
        -∫ x in cube (0 : Vec d) 0, fderiv ℝ (fun x => F x i) x (basisVec i) * ψ x := fun i => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hψ1 _ x (hout x hx), mul_zero],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hψ0 x (hout x hx), mul_zero]]
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (srh10_integrable_mul hopen (hdF i) hψ.continuous hc hs)
        (srh10_integrable_mul hopen (hFd i).continuousOn (hdψ i) (hc.fderiv_apply (𝕜 := ℝ) _)
          ((tsupport_fderiv_apply_subset ℝ _).trans hs))
        (srh10_integrable_mul hopen (hFd i).continuousOn hψ.continuous hc hs)
        (fun x hx => ((hFd i).contDiffAt (hopen.mem_nhds (hs hx))).differentiableAt (by norm_num))
        (fun x _ => hψ.differentiable (by norm_num) x)
    have hfψ : ∫ x in cube (0 : Vec d) 0, f x * ψ x =
        ∑ i, ∫ x in cube (0 : Vec d) 0, fderiv ℝ (fun x => F x i) x (basisVec i) * ψ x := by
      rw [← integral_finsetSum _ fun i _ =>
        (srh10_integrable_mul hopen (hdF i) hψ.continuous hc hs).restrict]
      refine setIntegral_congr_fun hm fun x hx => ?_
      have hFx : DifferentiableAt ℝ F x := (hF.contDiffAt
        (mem_of_superset (hopen.mem_nhds (sofrac_cube_eq ▸ hx)) subset_closure)).differentiableAt
        (by norm_num)
      simp only [hf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hasFDerivAt_pi'.1 hFx.hasFDerivAt i).fderiv]
      rfl
    rw [hfψ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hibp i
  have hgz : MemLp z.grad 2 (volume.restrict (cube (0 : Vec d) 0)) := memLp_pi_iff.2 z.gradMemL2
  have hL : Tendsto (fun n => ∑ i, ∫ x in cube (0 : Vec d) 0,
      F x i * fderiv ℝ (z.approx n) x (basisVec i)) atTop
      (𝓝 (∫ x in cube (0 : Vec d) 0, vecDot (F x) (z.grad x))) := by
    simp only [vecDot]
    rw [integral_finsetSum _ fun i _ => show Integrable (fun x => F x i * z.grad x i)
      (volume.restrict (cube (0 : Vec d) 0)) from (hFi i).integrable_mul (z.gradMemL2 i)]
    refine tendsto_finsetSum _ fun i _ => sgweak_tendsto (hFi i) (fun n => ?_) (z.gradMemL2 i)
      (z.tendsto_approx_grad i)
    exact ((((z.approx_smooth n).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        ((z.approx_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) _)).restrict _
  have hR := (sgweak_tendsto hfm (fun n => ((z.approx_smooth n).continuous.memLp_of_hasCompactSupport
    (z.approx_hasCompactSupport n)).restrict _) z.memL2 z.tendsto_approx).neg
  exact tendsto_nhds_unique (hL.congr hn) hR

private theorem sgweak_theta_bound : ∃ C : ℝ, ∀ t, |deriv (fun s => Real.smoothTransition (s - 1)) t| ≤ C := by
  have h1 : ContDiff ℝ 1 (fun s => Real.smoothTransition (s - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : HasCompactSupport (deriv fun s => Real.smoothTransition (s - 1)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · have : (fun s => Real.smoothTransition (s - 1)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with s (hs : s < 1)
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [this.deriv_eq, deriv_const]
    · have : (fun s => Real.smoothTransition (s - 1)) =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s (hs : 2 < s)
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (h1.continuous_deriv le_rfl).bounded_above_of_compact_support h2
  exact ⟨C, fun t => hC t⟩

omit [NeZero d] in
/-- Cutoffs `ψ n ∈ C^∞_c(D)` of a test function vanishing on `∂D`: values and derivatives are uniformly
bounded and converge pointwise on `D`. -/
private theorem sgweak_cutoff {Φ : Vec d → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦ0 : ∀ x ∈ closure (openCube (0 : Vec d) 1), x ∉ openCube (0 : Vec d) 1 → Φ x = 0) :
    ∃ (ψ : ℕ → Vec d → ℝ) (B : ℝ), (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n) ∧
        tsupport (ψ n) ⊆ openCube (0 : Vec d) 1) ∧
      (∀ n, ∀ y ∈ openCube (0 : Vec d) 1, |ψ n y| ≤ B ∧ ∀ k, |fderiv ℝ (ψ n) y (basisVec k)| ≤ B) ∧
      ∀ y ∈ openCube (0 : Vec d) 1, Tendsto (fun n => ψ n y) atTop (𝓝 (Φ y)) ∧
        ∀ k, Tendsto (fun n => fderiv ℝ (ψ n) y (basisVec k)) atTop (𝓝 (fderiv ℝ Φ y (basisVec k))) := by
  set θ : ℝ → ℝ := fun s => Real.smoothTransition (s - 1) with hθ
  have hθc : ContDiff ℝ (⊤ : ℕ∞) θ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hθ0 : ∀ t ≤ 1, θ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθ1 : ∀ t, 2 ≤ t → θ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hθI : ∀ t, |θ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  obtain ⟨C, hC⟩ := sgweak_theta_bound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨L, hL⟩ := (hΦ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hΦc.fderiv (𝕜 := ℝ))
  obtain ⟨A, hA⟩ := hΦ.continuous.bounded_above_of_compact_support hΦc
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  set e : ℕ → ℝ → ℝ := fun n t => θ (n * (1 / 4 - t ^ 2)) with he
  have hec : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (e n) := fun n =>
    hθc.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))
  set η : ℕ → Vec d → ℝ := fun n y => ∏ i, e n (y i) with hη
  have hηc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (η n) := fun n =>
    contDiff_prod fun i _ => (hec n).comp (contDiff_apply ℝ ℝ i)
  have hηI : ∀ n y, |η n y| ≤ 1 := fun n y => by
    rw [hη, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hθI _
  have hyc : ∀ y ∈ openCube (0 : Vec d) 1, ∀ i : Fin d, |y i| < 1 / 2 := fun y hy i => by
    have h := mem_univ_pi.1 hy i
    simp only [Pi.zero_apply, zero_sub, zero_add] at h
    exact abs_lt.2 h
  have hsq : ∀ t : ℝ, |t| < 1 / 2 → 0 < 1 / 4 - t ^ 2 := fun t ht => by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  -- compact support
  have hsupp : ∀ n, HasCompactSupport (η n) ∧ tsupport (η n) ⊆ openCube (0 : Vec d) 1 := by
    intro n
    set K : Set (Vec d) := Set.univ.pi fun _ => {t : ℝ | 1 ≤ (n : ℝ) * (1 / 4 - t ^ 2)} with hK
    have hsub : K ⊆ Set.univ.pi fun _ : Fin d => Ioo (-(1 / 2) : ℝ) (1 / 2) := fun y hy =>
      mem_univ_pi.2 fun i => by
        have h : 1 ≤ (n : ℝ) * (1 / 4 - y i ^ 2) := mem_univ_pi.1 hy i
        have h' : 0 < 1 / 4 - y i ^ 2 :=
          pos_of_mul_pos_right (lt_of_lt_of_le one_pos h) (Nat.cast_nonneg n)
        exact abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith) (by norm_num))
    have hKc : IsClosed K := isClosed_set_pi fun _ _ => isClosed_le continuous_const (by fun_prop)
    have hKt : tsupport (η n) ⊆ K := closure_minimal (fun y hy => mem_univ_pi.2 fun i =>
      le_of_lt (not_le.1 fun h' => Finset.prod_ne_zero_iff.1 hy i (Finset.mem_univ i) (hθ0 _ h'))) hKc
    refine ⟨(isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (hKt.trans (hsub.trans (pi_mono fun _ _ => Ioo_subset_Icc_self))),
      fun y hy => mem_univ_pi.2 fun i => by
        simpa only [Pi.zero_apply, zero_sub, zero_add] using mem_univ_pi.1 (hsub (hKt hy)) i⟩
  -- the derivative of the cutoff along a coordinate
  have hηd : ∀ n (y : Vec d) k, fderiv ℝ (η n) y (basisVec k) =
      (∏ i ∈ Finset.univ.erase k, e n (y i)) * (deriv θ (n * (1 / 4 - y k ^ 2)) *
        (n * -(2 * y k))) := by
    intro n y k
    have hd : ∀ t : ℝ, HasDerivAt (e n) (deriv θ (n * (1 / 4 - t ^ 2)) * (n * -(2 * t))) t := by
      intro t
      have h := ((hθc.differentiable (by norm_num) (n * (1 / 4 - t ^ 2))).hasDerivAt).comp t
        (((hasDerivAt_pow 2 t).const_sub (1 / 4)).const_mul (n : ℝ))
      simpa [Function.comp_def, he] using h
    have hdi : ∀ i, HasFDerivAt (fun x : Vec d => e n (x i))
        ((deriv θ (n * (1 / 4 - y i ^ 2)) * (n * -(2 * y i))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y := fun i => by
      have h0 := (hd (y i)).comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) i y)
      exact h0
    have h := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i (x : Vec d) => e n (x i))
      fun i _ => hdi i
    rw [show η n = fun x => ∏ i, e n (x i) from rfl, h.fderiv, _root_.sum_apply,
      Finset.sum_eq_single k]
    · simp [basisVec]
    · exact fun i _ hi => by simp [basisVec, Pi.single_eq_of_ne hi]
    · exact fun h => absurd (Finset.mem_univ k) h
  -- `Φ` is small near the faces
  have hface : ∀ y ∈ openCube (0 : Vec d) 1, ∀ k : Fin d, |Φ y| ≤ 2 * L * (1 / 4 - y k ^ 2) := by
    intro y hy k
    obtain ⟨c, hc, hcy⟩ : ∃ c : ℝ, |c| = 1 / 2 ∧ |c - y k| = 1 / 2 - |y k| := by
      have h := abs_lt.1 (hyc y hy k)
      rcases le_or_gt 0 (y k) with h0 | h0
      · exact ⟨1 / 2, abs_of_pos (by norm_num), by
          rw [abs_of_nonneg h0, abs_of_pos (by linarith [h.2])]⟩
      · exact ⟨-(1 / 2), by rw [abs_neg, abs_of_pos]; norm_num, by
          rw [abs_of_neg h0, abs_of_neg (by linarith [h.1])]; ring⟩
    have hp : Function.update y k c ∈ closure (openCube (0 : Vec d) 1) := by
      rw [sgweak_closure]
      refine mem_univ_pi.2 fun i => abs_le.1 ?_
      by_cases h : i = k
      · subst h; rw [Function.update_self, hc]
      · rw [Function.update_of_ne h]; exact (hyc y hy i).le
    have hp' : Function.update y k c ∉ openCube (0 : Vec d) 1 := fun h => by
      have := hyc _ h k
      rw [Function.update_self, hc] at this
      exact lt_irrefl _ this
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ)
      (fun x _ => hΦ.differentiable (by norm_num) x) (fun x _ => hL x)
      (mem_univ y) (mem_univ (Function.update y k c))
    have e1 : Function.update y k c - y = Pi.single k (c - y k) := by
      funext i
      by_cases h : i = k
      · subst h; simp
      · simp [h]
    rw [hΦ0 _ hp hp', zero_sub, norm_neg, e1, Pi.norm_single, Real.norm_eq_abs, Real.norm_eq_abs,
      hcy] at h
    refine h.trans ?_
    have h2 : 1 / 2 - |y k| ≤ 2 * (1 / 4 - y k ^ 2) := by
      rw [← sq_abs]; nlinarith [abs_nonneg (y k), hyc y hy k]
    exact (mul_le_mul_of_nonneg_left h2 hL0).trans_eq (by ring)
  -- `Φ ∂η` is bounded
  have hkey : ∀ n, ∀ y ∈ openCube (0 : Vec d) 1, ∀ k, |Φ y * fderiv ℝ (η n) y (basisVec k)| ≤
      4 * L * C := by
    intro n y hy k
    set s : ℝ := n * (1 / 4 - y k ^ 2) with hs
    have h1 : |Φ y * (deriv θ s * (n * -(2 * y k)))| ≤ 4 * L * C := by
      by_cases h : deriv θ s = 0
      · rw [h, zero_mul, mul_zero, abs_zero]; positivity
      have hs2 : s ≤ 2 := not_lt.1 fun h' => h (by
        have : θ =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h'] with t ht using hθ1 t (le_of_lt ht)
        rw [this.deriv_eq, deriv_const])
      have h2y : |-(2 * y k)| ≤ 1 := by
        rw [abs_neg, abs_mul, abs_two]; linarith [hyc y hy k]
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast]
      calc |Φ y| * (|deriv θ s| * (n * |-(2 * y k)|))
          ≤ 2 * L * (1 / 4 - y k ^ 2) * (C * (n * 1)) := by
            have h0 := (hsq _ (hyc y hy k)).le
            gcongr
            exacts [hface y hy k, hC s]
        _ = 2 * L * C * s := by rw [hs]; ring
        _ ≤ 4 * L * C := by
            have : 0 ≤ L * C := mul_nonneg hL0 hC0
            nlinarith
    rw [hηd, mul_left_comm, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h1
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hθI _
  have hψd : ∀ n (y : Vec d) k, fderiv ℝ (fun x => η n x * Φ x) y (basisVec k) =
      η n y * fderiv ℝ Φ y (basisVec k) + Φ y * fderiv ℝ (η n) y (basisVec k) := by
    intro n y k
    rw [fderiv_fun_mul ((hηc n).differentiable (by norm_num) y) (hΦ.differentiable (by norm_num) y)]
    simp
  refine ⟨fun n x => η n x * Φ x, A + L + 4 * L * C, fun n =>
    ⟨(hηc n).mul hΦ, (hsupp n).1.mul_right, (tsupport_mul_subset_left).trans (hsupp n).2⟩,
    fun n y hy => ⟨?_, fun k => ?_⟩, fun y hy => ?_⟩
  · rw [abs_mul]
    have := (mul_le_mul (hηI n y) (hA y) (norm_nonneg _) zero_le_one).trans_eq (one_mul A)
    rw [Real.norm_eq_abs] at this
    have h4 : 0 ≤ 4 * L * C := by positivity
    linarith
  · rw [hψd]
    have h1 : |fderiv ℝ Φ y (basisVec k)| ≤ L := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hL y) ?_ (norm_nonneg _) hL0).trans_eq
        (mul_one L))
      rw [basisVec, Pi.norm_single, norm_one]
    have h2 : |η n y * fderiv ℝ Φ y (basisVec k)| ≤ L := by
      rw [abs_mul]
      exact (mul_le_mul (hηI n y) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul L)
    linarith [abs_add_le (η n y * fderiv ℝ Φ y (basisVec k))
      (Φ y * fderiv ℝ (η n) y (basisVec k)), hkey n y hy k]
  · -- eventually the cutoff is `1` near `y`
    have hev : ∀ᶠ n : ℕ in atTop, η n =ᶠ[𝓝 y] fun _ => 1 := by
      have h : ∀ i, ∀ᶠ n : ℕ in atTop, ∀ᶠ t in 𝓝 (y i), e n t = 1 := by
        intro i
        set m : ℝ := (1 / 4 - y i ^ 2) / 2 with hm
        have hm0 : 0 < m := half_pos (hsq _ (hyc y hy i))
        have hnear : ∀ᶠ t in 𝓝 (y i), m < 1 / 4 - t ^ 2 :=
          (by fun_prop : Continuous fun t : ℝ => 1 / 4 - t ^ 2).continuousAt.eventually_const_lt
            (half_lt_self (hsq _ (hyc y hy i)))
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hm0).eventually_ge_atTop 2]
          with n hn
        filter_upwards [hnear] with t ht
        exact hθ1 _ (hn.trans (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)))
      filter_upwards [eventually_all.2 h] with n hn
      filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (hn i)]
        with x hx
      exact Finset.prod_eq_one fun i _ => hx i
    refine ⟨tendsto_const_nhds.congr' ?_, fun k => tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [hev] with n hn
      rw [hn.eq_of_nhds, one_mul]
    · filter_upwards [hev] with n hn
      rw [hψd, hn.eq_of_nhds, hn.fderiv_eq]
      simp

omit [NeZero d] in
/-- `∫_D ∇z · ∇Φ = ∫_D f Φ` for a smooth `Φ` vanishing on `∂D`, if `z ∈ H¹₀(D)` solves `-Δz = f`
weakly in `D` and `f` is integrable on `D`. -/
theorem sgweak_vanishing_of_weak {f : Vec d → ℝ}
    (hfi : Integrable f (volume.restrict (cube (0 : Vec d) 0))) (z : H10Function (cube (0 : Vec d) 0))
    (hz : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ x in cube (0 : Vec d) 0, vecDot (z.grad x) (φ.grad x) =
        ∫ x in cube (0 : Vec d) 0, f x * φ.toFun x)
    {Φ : Vec d → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦ0 : ∀ x ∈ closure (openCube (0 : Vec d) 1), x ∉ openCube (0 : Vec d) 1 → Φ x = 0) :
    ∑ k, ∫ x in cube (0 : Vec d) 0, z.grad x k * fderiv ℝ Φ x (basisVec k) =
      ∫ x in cube (0 : Vec d) 0, f x * Φ x := by
  obtain ⟨ψ, B, hψ, hB, hlim⟩ := sgweak_cutoff hΦ hΦc hΦ0
  have hm : MeasurableSet (cube (0 : Vec d) 0) := by rw [sofrac_cube_eq]; exact sgref_measurableSet _ _
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compare_cube_domain (0 : Vec d) 0).2.2.1.lt_top⟩
  have hG : ∀ k, MemLp (fun x => z.grad x k) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    z.gradMemL2
  have hfm := hfi.aestronglyMeasurable
  have hdm : ∀ n k, Continuous fun x => fderiv ℝ (ψ n) x (basisVec k) := fun n k =>
    ((hψ n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hweak : ∀ n, ∑ k, ∫ x in cube (0 : Vec d) 0,
      z.grad x k * fderiv ℝ (ψ n) x (basisVec k) =
        ∫ x in cube (0 : Vec d) 0, f x * ψ n x := by
    intro n
    have h := hz (sgweak_h10 (U := cube (0 : Vec d) 0) (ψ n) (hψ n).1 (hψ n).2.1
      (by rw [sofrac_cube_eq]; exact (hψ n).2.2))
    rw [← integral_finsetSum _ fun k _ => show Integrable
      (fun x => z.grad x k * fderiv ℝ (ψ n) x (basisVec k))
      (volume.restrict (cube (0 : Vec d) 0)) from (hG k).integrable_mul (q := 2)
      (((hdm n k).memLp_of_hasCompactSupport ((hψ n).2.1.fderiv_apply (𝕜 := ℝ) _)).restrict _)]
    exact h
  have hL : Tendsto (fun n => ∑ k, ∫ x in cube (0 : Vec d) 0,
      z.grad x k * fderiv ℝ (ψ n) x (basisVec k)) atTop
      (𝓝 (∑ k, ∫ x in cube (0 : Vec d) 0, z.grad x k * fderiv ℝ Φ x (basisVec k))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x => |z.grad x k| * B) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (hG k).aestronglyMeasurable.mul (hdm n k).aestronglyMeasurable
    · exact (((hG k).integrable (by norm_num)).abs).mul_const B
    · refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hB n x (sofrac_cube_eq ▸ hx)).2 k) (norm_nonneg _)
    · refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => ?_)
      exact ((hlim x (sofrac_cube_eq ▸ hx)).2 k).const_mul _
  have hR : Tendsto (fun n => ∫ x in cube (0 : Vec d) 0, f x * ψ n x) atTop
      (𝓝 (∫ x in cube (0 : Vec d) 0, f x * Φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| * B) (fun n => ?_) ?_
      (fun n => ?_) ?_
    · exact hfm.mul (hψ n).1.continuous.aestronglyMeasurable
    · exact hfi.abs.mul_const B
    · refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB n x (sofrac_cube_eq ▸ hx)).1 (norm_nonneg _)
    · refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => ?_)
      exact ((hlim x (sofrac_cube_eq ▸ hx)).1).const_mul _
  exact tendsto_nhds_unique (hL.congr hweak) hR

/-- `∫_D ∇𝓡F · ∇Φ = ∫_D (∇·F) Φ` for a smooth `Φ` vanishing on `∂D`. -/
theorem sgweak_vanishing (hF : ContDiffOn ℝ 1 F (closure (openCube (0 : Vec d) 1)))
    {Φ : Vec d → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦ0 : ∀ x ∈ closure (openCube (0 : Vec d) 1), x ∉ openCube (0 : Vec d) 1 → Φ x = 0) :
    ∑ k, ∫ x in cube (0 : Vec d) 0, shellResponseGrad F x k * fderiv ℝ Φ x (basisVec k) =
      ∫ x in cube (0 : Vec d) 0, (∑ i, fderiv ℝ F x (basisVec i) i) * Φ x := by
  obtain ⟨⟨M, hM⟩, -⟩ := sgweak_bounds hF
  have hm : MeasurableSet (cube (0 : Vec d) 0) := by rw [sofrac_cube_eq]; exact sgref_measurableSet _ _
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compare_cube_domain (0 : Vec d) 0).2.2.1.lt_top⟩
  have hfi : Integrable (fun x => ∑ i, fderiv ℝ F x (basisVec i) i)
      (volume.restrict (cube (0 : Vec d) 0)) :=
    Integrable.of_bound (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ F _)).aestronglyMeasurable
      M ((ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => hM x (sofrac_cube_eq ▸ hx)))
  obtain ⟨z, -, hz2⟩ := sodir_h10 F
  rw [← sgweak_vanishing_of_weak hfi z (fun φ => ?_) hΦ hΦc hΦ0]
  · refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [hz2] with x hx
    rw [hx]
  · rw [← sgweak_form hF φ]
    refine integral_congr_ae ?_
    filter_upwards [hz2] with x hx
    rw [hx]

end IntermittentField
