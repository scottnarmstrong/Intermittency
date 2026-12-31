module

public import SpontaneousStochasticity.Gaussian.Tail.Energy
import SpontaneousStochasticity.Gaussian.Tail.GaussianIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Uniform exponential moment for one ordered sheet entry

At each point a finite sheet sum is a centred Gaussian. Jensen with normalized
box volume and Tonelli give a uniform exponential moment for its box energy.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter Homogenization MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

variable {d : ℕ}

/-- A single ordered entry of the finite sheet sum, on the one-entry noise space. -/
@[expose] noncomputable def gaussianSheetEntryPartial (R : ℕ) (s : Finset (gaussianBasisIndex d))
    (ω : gaussianBasisIndex d → ℝ) : GaussianSheetL2 d R :=
  ∑ r ∈ s, ω r • gaussianSheetCoeffLp d R r

theorem continuous_gaussianSheetEntryPartial (R : ℕ) (s : Finset (gaussianBasisIndex d)) :
    Continuous (gaussianSheetEntryPartial R s) :=
  continuous_finsetSum s fun r _ => (continuous_apply r).smul continuous_const

private noncomputable def pointSheetPartial (s : Finset (gaussianBasisIndex d))
    (ω : gaussianBasisIndex d → ℝ) (w : Vec d) : ℝ :=
  ∑ r ∈ s, gaussianSheetCoeff r w * ω r

private theorem measurable_pointSheetPartial (s : Finset (gaussianBasisIndex d)) :
    Measurable (fun z : (gaussianBasisIndex d → ℝ) × Vec d => pointSheetPartial s z.1 z.2) :=
  Finset.measurable_sum _ fun r _ =>
    ((measurable_inner_sheetKernelLp (gaussianSpatialBasis d r)).comp measurable_snd).mul
      ((measurable_pi_apply r).comp measurable_fst)

private theorem gaussianSheetEntryPartial_ae (R : ℕ) (s : Finset (gaussianBasisIndex d))
    (ω : gaussianBasisIndex d → ℝ) :
    gaussianSheetEntryPartial R s ω =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)]
      pointSheetPartial s ω := by
  let μ := (volume : Measure (Vec d)).restrict (gaussianSheetBox d R)
  have he (r : gaussianBasisIndex d) :
      ((ω r • gaussianSheetCoeffLp d R r : GaussianSheetL2 d R) : Vec d → ℝ) =ᵐ[μ]
        fun w => gaussianSheetCoeff r w * ω r := by
    filter_upwards [Lp.coeFn_smul (ω r) (gaussianSheetCoeffLp d R r),
      gaussianSheetCoeffLp_ae d R r] with w hs hc
    rw [hs, Pi.smul_apply, smul_eq_mul, hc, mul_comm]
  unfold gaussianSheetEntryPartial
  refine (Lp.coeFn_fun_finsetSum s _).trans ?_
  filter_upwards [eventuallyEq_sum (s := s) fun r _ => he r] with w hw
  simpa only [Finset.sum_apply, pointSheetPartial] using hw

private theorem gaussianSheetEntryPartial_norm_sq (R : ℕ) (s : Finset (gaussianBasisIndex d))
    (ω : gaussianBasisIndex d → ℝ) :
    ‖gaussianSheetEntryPartial R s ω‖ ^ 2 =
      ∫ w in gaussianSheetBox d R, pointSheetPartial s ω w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianSheetEntryPartial_ae R s ω] with w hw
  rw [Real.inner_apply, hw, pow_two]

private theorem pointSheetPartial_var_le {R : ℕ} {w : Vec d} (hw : w ∈ gaussianSheetBox d R)
    (s : Finset (gaussianBasisIndex d)) :
    ‖noiseSumLp s (fun r => gaussianSheetCoeff r w)‖ ^ 2 ≤ (R : ℝ) ^ d := by
  rw [← real_inner_self_eq_norm_sq, noiseSumLp, orthonormal_noiseCoordinateLp.inner_sum]
  have hB := (gaussianSpatialBasis d).orthonormal.sum_inner_products_le
    (s := s) (sheetKernelLp w)
  simp only [Real.norm_eq_abs, sq_abs] at hB
  have he : (∑ r ∈ s, starRingEnd ℝ (gaussianSheetCoeff r w) * gaussianSheetCoeff r w) ≤
      ‖sheetKernelLp w‖ ^ 2 := by
    simpa only [starRingEnd_apply, star_trivial, ← pow_two, gaussianSheetCoeff,
      real_inner_comm (sheetKernelLp w)] using hB
  refine he.trans ?_
  rw [norm_sq_sheetKernel]
  calc
    _ ≤ ∏ _i : Fin d, (R : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
      (norm_le_pi_norm w i).trans (by
        simpa only [gaussianSheetBox, Metric.mem_closedBall, dist_zero_right] using hw)
    _ = _ := by simp

private theorem map_pointSheetPartial (s : Finset (gaussianBasisIndex d)) (w : Vec d) :
    (noiseLaw (gaussianBasisIndex d)).map (fun ω => pointSheetPartial s ω w) =
      gaussianReal 0 (‖noiseSumLp s (fun r => gaussianSheetCoeff r w)‖ ^ 2).toNNReal :=
  (Measure.map_congr (noiseSumLp_ae s (fun r => gaussianSheetCoeff r w)).symm).trans
    (map_noiseSumLp_eq_gaussianReal s (fun r => gaussianSheetCoeff r w))

private theorem gaussianExp_le_sqrt_two (v : ℝ≥0) (b : ℝ)
    (hq : (1 / 2 : ℝ) ≤ 1 - 2 * b * (v : ℝ)) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (b * z ^ 2)) ∂gaussianReal 0 v ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  have hq' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hq
  rw [lintegral_exp_sq_gaussianReal v b hq']
  apply ENNReal.ofReal_le_ofReal
  rw [show Real.sqrt (2 : ℝ) = (Real.sqrt (1 / 2 : ℝ))⁻¹ by
    rw [← Real.sqrt_inv]; norm_num]
  exact inv_anti₀ (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_le_sqrt hq)

private theorem lintegral_pointSheetPartial_le {R : ℕ}
    (s : Finset (gaussianBasisIndex d)) {w : Vec d} (hw : w ∈ gaussianSheetBox d R)
    (b : ℝ) (hb : 0 ≤ b) (hV : 4 * b * (R : ℝ) ^ d ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (b * pointSheetPartial s ω w ^ 2))
      ∂noiseLaw (gaussianBasisIndex d) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  let v : ℝ≥0 := (‖noiseSumLp s (fun r => gaussianSheetCoeff r w)‖ ^ 2).toNNReal
  have hvEq : (v : ℝ) = ‖noiseSumLp s (fun r => gaussianSheetCoeff r w)‖ ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have hv := hvEq.le.trans (pointSheetPartial_var_le hw s)
  have hq : (1 / 2 : ℝ) ≤ 1 - 2 * b * (v : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb)
    linarith only [hh, hV]
  let g (z : ℝ) := ENNReal.ofReal (Real.exp (b * z ^ 2))
  have hg : Measurable g := (measurable_const.mul (measurable_id.pow_const 2)).exp.ennreal_ofReal
  let X (ω : gaussianBasisIndex d → ℝ) := pointSheetPartial s ω w
  have hwmeas : Measurable X :=
    Finset.measurable_sum s fun r _ => measurable_const.mul (measurable_pi_apply r)
  change (∫⁻ ω, g (X ω) ∂noiseLaw (gaussianBasisIndex d)) ≤ _
  calc
    _ = ∫⁻ z, g z ∂(noiseLaw (gaussianBasisIndex d)).map X := (lintegral_map hg hwmeas).symm
    _ = ∫⁻ z, g z ∂gaussianReal 0 v :=
      congrArg (fun (μ : Measure ℝ) => ∫⁻ z, g z ∂μ) (map_pointSheetPartial s w)
    _ ≤ _ := gaussianExp_le_sqrt_two v b hq


private theorem lintegral_exp_sq_gaussianSheetEntryPartial_le
    (R : ℕ) (hR : 0 < R) (s : Finset (gaussianBasisIndex d)) (θ : ℝ) (hθ : 0 ≤ θ)
    (hθR : 4 * (θ * (volume : Measure (Vec d)).real (gaussianSheetBox d R)) *
      (R : ℝ) ^ d ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ‖gaussianSheetEntryPartial R s ω‖ ^ 2))
      ∂noiseLaw (gaussianBasisIndex d) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  let ν := noiseLaw (gaussianBasisIndex d)
  let μ := (volume : Measure (Vec d)).restrict (gaussianSheetBox d R)
  let b := θ * μ.real Set.univ
  let C := ENNReal.ofReal (Real.sqrt 2)
  let f : (gaussianBasisIndex d → ℝ) → Vec d → ℝ :=
    fun ω w => b * pointSheetPartial s ω w ^ 2
  let F : (gaussianBasisIndex d → ℝ) → Vec d → ℝ≥0∞ :=
    fun ω w => ENNReal.ofReal (Real.exp (f ω w))
  have hm : μ Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (Metric.measure_closedBall_pos volume (0 : Vec d) (by exact_mod_cast hR)).ne'
  let : NeZero μ := ⟨fun h => hm (by simp [h])⟩
  have hmfin : μ Set.univ ≠ ⊤ := measure_ne_top _ _
  have hμ : 0 < μ.real Set.univ := ENNReal.toReal_pos hm hmfin
  have hf : Measurable (Function.uncurry f) :=
    measurable_const.mul ((measurable_pointSheetPartial s).pow_const _)
  have hF : Measurable (Function.uncurry F) := hf.exp.ennreal_ofReal
  have htotal : ∫⁻ ω, (∫⁻ w, F ω w ∂μ) ∂ν ≤ C * μ Set.univ := by
    rw [lintegral_lintegral_swap hF.aemeasurable, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_gaussianSheetBox d R)] with w hw
    exact lintegral_pointSheetPartial_le s hw b (mul_nonneg hθ hμ.le) (by
      simpa only [b, μ, measureReal_restrict_apply_univ] using hθR)
  have hfinite : ∀ᵐ ω ∂ν, (∫⁻ w, F ω w ∂μ) < ⊤ :=
    ae_lt_top (hF.lintegral_prod_right') (htotal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      hmfin.lt_top)).ne
  calc
    _ ≤ ∫⁻ ω, (∫⁻ w, F ω w ∂μ) / μ Set.univ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hfinite] with ω hω
      have hfi : Integrable (f ω) μ :=
        (((Lp.memLp (gaussianSheetEntryPartial R s ω)).integrable_sq).congr
          ((gaussianSheetEntryPartial_ae R s ω).mono fun _ he => congrArg (· ^ (2 : ℕ)) he)).const_mul b
      have hfg : Integrable (Real.exp ∘ f ω) μ :=
        ⟨(hf.comp (measurable_const.prodMk measurable_id)).exp.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ =>
            (Real.exp_pos _).le)).2 hω⟩
      have hav := convexOn_exp.map_average_le Real.continuous_exp.continuousOn
        isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hfi hfg
      have he : ⨍ w, f ω w ∂μ = θ * ‖gaussianSheetEntryPartial R s ω‖ ^ 2 := by
        rw [average_eq, smul_eq_mul]
        change (μ.real Set.univ)⁻¹ * (∫ w, b * pointSheetPartial s ω w ^ 2 ∂μ) = _
        rw [integral_const_mul, gaussianSheetEntryPartial_norm_sq]
        dsimp only [b]
        field_simp [hμ.ne']
        rfl
      rw [he] at hav
      exact (ENNReal.ofReal_le_ofReal hav).trans_eq
        (ofReal_average hfg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le))
    _ = (∫⁻ ω, (∫⁻ w, F ω w ∂μ) ∂ν) / μ Set.univ := by
      simp only [ENNReal.div_eq_inv_mul]
      exact lintegral_const_mul _ (hF.lintegral_prod_right')
    _ ≤ C := (ENNReal.div_le_iff_le_mul (Or.inl hm) (Or.inl hmfin)).2 htotal

/-- Each ordered entry of a finite sheet sum has the uniform box energy bound. -/
theorem lintegral_exp_sq_gaussianSheetEntryPartial (d : ℕ) (s : Finset (gaussianBasisIndex d)) :
    ∫⁻ ω, ENNReal.ofReal
        (Real.exp (gaussianSheetEnergyRate d *
          ‖gaussianSheetEntryPartial (gaussianTailRadius d) s ω‖ ^ 2))
      ∂noiseLaw (gaussianBasisIndex d) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  apply lintegral_exp_sq_gaussianSheetEntryPartial_le (gaussianTailRadius d)
    (Nat.succ_pos d) s _ (gaussianSheetEnergyRate_pos d).le
  unfold gaussianSheetEnergyRate
  let m := (volume : Measure (Vec d)).real (gaussianSheetBox d (gaussianTailRadius d))
  let V := (gaussianTailRadius d : ℝ) ^ d
  change 4 * ((4 * m * V)⁻¹ * m) * V ≤ 1
  by_cases h : 4 * m * V = 0
  · rw [h, inv_zero]
    simp
  · rw [show 4 * ((4 * m * V)⁻¹ * m) * V = (4 * m * V)⁻¹ * (4 * m * V) by ring,
      inv_mul_cancel₀ h]

end SpontaneousStochasticity.Gaussian
