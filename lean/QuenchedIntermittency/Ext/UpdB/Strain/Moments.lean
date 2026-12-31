module

public import AnomalousScaling.Common.SubGaussian.Basic
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import AnomalousScaling.Fresh.Cov.Covariance
import AnomalousScaling.Fresh.Cov.Moments
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Shell.MeanValue
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # Moments and symmetry of the axial strain

The one-shell estimates and covariance identity give the moment certificates in
Section 11, Step 1(i). The exponential-square estimate passes to the stationary limit by Fatou's lemma.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- The axial strain is a measurable function of one shell. -/
theorem measurable_axialStrain (cstar : ℝ) (hcstar : 0 < cstar) :
    Measurable (axialStrain (d := d) cstar hcstar) :=
  (measurable_oneShellStationary_apply 0 0 0).const_mul _

/-- The `ψ₂` norms of the ball averages of the axial entry of one stationary shell are bounded uniformly in the
model and the radius index. -/
theorem qiStrain_psi2_ball (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 < B ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ n : ℕ, psi2Norm (fun ω : ℤ → ShellField d ↦ oneShellBallSeq 0 (ω 0) n 0 0)
        M.P.toMeasure ≤ ENNReal.ofReal B := by
  obtain ⟨A, hA, hcube⟩ := exists_psi2Norm_oneShellMatrix_le d
  obtain ⟨B, hB, hsub⟩ := exists_psi2Norm_oneShellMatrix_sub_trace_le d
  refine ⟨A + B, by positivity, fun M γ cstar hM n ↦ ?_⟩
  let r : ℝ := 3 ^ n
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : 1 ≤ r := one_le_pow₀ (by norm_num)
  let U := euclideanBall (0 : Vec d) r
  let V := cube (0 : Vec d) ((n : ℤ) + 2)
  have hU := isDomain_oneShellBall (0 : Vec d) hr
  have hV := cube_isDomain (0 : Vec d) ((n : ℤ) + 2)
  have h0U : (0 : Vec d) ∈ U := center_mem_euclideanBall 0 hr
  have hUV : U ⊆ V := by
    intro y hy
    change y ∈ cube (0 : Vec d) ((n : ℤ) + 2)
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      zpow_natCast]
    have hm := euclideanBall_subset_metricBall hr hy
    rw [Metric.mem_ball, dist_zero_right] at hm
    change ‖y‖ < r * (3 : ℝ) ^ (2 : ℤ) / 2
    norm_num
    linarith
  let F (ω : ℤ → ShellField d) := oneShellMatrix hU (ω 0) 0
  let G (ω : ℤ → ShellField d) := oneShellMatrix hV (ω 0) 0
  have hG : Measurable (fun ω ↦ G ω 0 0) :=
    (measurable_oneShellMatrix hV (hUV h0U) 0 0).comp (measurable_pi_apply 0)
  have hGbound : psi2Norm (fun ω ↦ G ω 0 0) M.P.toMeasure ≤ ENNReal.ofReal A := by
    refine (psi2Norm_mono_ae (Y := fun ω ↦ matrixOperatorNorm (G ω))
      (.of_forall fun ω ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact abs_entry_le_matrixOperatorNorm (G ω) 0 0
    · simpa only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] using
        hcube M γ cstar hM 0 ((n : ℤ) + 2) 0 0 (hUV h0U)
  have hdiff : psi2Norm (fun ω ↦ F ω 0 0 - G ω 0 0) M.P.toMeasure ≤ ENNReal.ofReal B := by
    refine (psi2Norm_mono_ae (Y := fun ω ↦ matrixOperatorNorm (F ω - G ω))
      (.of_forall fun ω ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact abs_entry_le_matrixOperatorNorm (F ω - G ω) 0 0
    · have h := hsub M γ cstar hM 0 U V hU hV hUV 0 h0U r hr (fun _ hx ↦ hx)
      refine le_trans (le_self_add.trans h) (ENNReal.ofReal_le_ofReal ?_)
      simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, zpow_zero]
      exact mul_le_of_le_one_right hB.le
        (Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hr₁ hr.le) (by positivity))
  change psi2Norm (fun ω ↦ F ω 0 0) M.P.toMeasure ≤ _
  rw [show (fun ω ↦ F ω 0 0) = (fun ω ↦ G ω 0 0) + (fun ω ↦ F ω 0 0 - G ω 0 0)
    from funext fun ω ↦ (add_sub_cancel _ _).symm, ENNReal.ofReal_add hA.le hB.le]
  exact (psi2Norm_add_le hG.aestronglyMeasurable).trans
    (add_le_add hGbound hdiff)

/-- Uniform exponential-square moment of the axial strain of a model zero-shell law. -/
theorem exists_axialStrain_exp_sq_bound (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      let X := axialStrain (d := d) cstar hcstar
      let ρ := (ShellField.zeroShellLaw M.P).toMeasure
      Integrable (fun j ↦ Real.exp (X j ^ 2 / C)) ρ ∧
        ∫ j, Real.exp (X j ^ 2 / C) ∂ρ ≤ 2 := by
  obtain ⟨B, hB, hball⟩ := qiStrain_psi2_ball d
  let a := cstar ^ (-(1 / 2 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hcstar _
  let b := a * B + 1
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b ^ 2, by positivity, fun M γ hM ↦ ?_⟩
  let F (n : ℕ) (ω : ℤ → ShellField d) := a * oneShellBallSeq 0 (ω 0) n 0 0
  let X := axialStrain (d := d) cstar hcstar
  let P := M.P.toMeasure
  let ρ := (ShellField.zeroShellLaw M.P).toMeasure
  let E (x : ℝ) := ENNReal.ofReal (Real.exp (x ^ 2 / b ^ 2))
  have hE : Continuous E := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hFm (n : ℕ) : Measurable (F n) := by
    let r : ℝ := 3 ^ n
    have hr : 0 < r := by dsimp [r]; positivity
    exact ((measurable_oneShellMatrix (isDomain_oneShellBall 0 hr)
      (center_mem_euclideanBall 0 hr) (0 : Fin d) 0).comp (measurable_pi_apply 0)).const_mul a
  have hbound (n : ℕ) : ∫⁻ ω, E (F n ω) ∂P ≤ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using lintegral_exp_sq_le_two_of_lt (X := F n)
      (μ := P) (b := b) (by
        change psi2Norm (fun ω ↦ a • oneShellBallSeq 0 (ω 0) n 0 0) P < _
        rw [psi2Norm_const_smul, abs_of_pos ha]
        refine (mul_le_mul_right (hball M γ cstar hM n) (ENNReal.ofReal a)).trans_lt ?_
        rw [← ENNReal.ofReal_mul ha.le]
        exact (ENNReal.ofReal_lt_ofReal_iff hb).2 (by dsimp [b]; linarith))
  have hlim : ∀ᵐ ω ∂P, liminf (fun n ↦ E (F n ω)) atTop = E (X (ω 0)) := by
    filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM 0 0] with ω hω
    exact (((hE.tendsto _).comp
      ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hω 0) 0).const_mul a))).liminf_eq
  have hm := measurable_axialStrain (d := d) cstar hcstar
  have hineq : ∫⁻ j, E (X j) ∂ρ ≤ 2 := by
    change ∫⁻ j, E (X j) ∂P.map (fun ω : ℤ → ShellField d ↦ ω 0) ≤ 2
    rw [lintegral_map (show Measurable (fun j ↦ E (X j)) from hE.measurable.comp hm)
      (measurable_pi_apply 0),
      ← lintegral_congr_ae hlim]
    exact (lintegral_liminf_le fun n ↦ hE.measurable.comp (hFm n)).trans
      (liminf_le_of_frequently_le (Frequently.of_forall hbound))
  have meas : Measurable fun j ↦ Real.exp (X j ^ 2 / b ^ 2) :=
    ((hm.pow_const 2).div_const _).exp
  have hn : ∀ j, 0 ≤ Real.exp (X j ^ 2 / b ^ 2) := fun _ ↦ Real.exp_nonneg _
  have hint : Integrable (fun j ↦ Real.exp (X j ^ 2 / b ^ 2)) ρ := by
    refine ⟨meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)]
    exact hineq.trans_lt (by norm_num)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) meas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (by norm_num) hineq).trans_eq (by norm_num)

/-- The axial strain under the model zero-shell marginal belongs to `L²`. -/
theorem memLp_axialStrain (M : ABKModel d) (γ cstar : ℝ) (hcstar : 0 < cstar)
    (hM : IsShellModel M γ cstar) :
    MemLp (axialStrain cstar hcstar) 2 (ShellField.zeroShellLaw M.P).toMeasure := by
  refine (memLp_map_measure_iff (measurable_axialStrain (d := d) cstar hcstar).aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).2 ?_
  exact (memLp_oneShellStationary_apply M γ cstar hM 0 0 0 0).const_mul _

/-- The normalized second moment of the axial strain from AZ Lemma 6.2. -/
theorem integral_axialStrain_sq (M : ABKModel d) (γ cstar : ℝ) (hcstar : 0 < cstar)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) :
    ∫ j, axialStrain cstar hcstar j ^ 2 ∂(ShellField.zeroShellLaw M.P).toMeasure =
      Real.log 3 / (d + 2) := by
  change (∫ j, axialStrain cstar hcstar j ^ 2 ∂M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω 0)) = _
  rw [integral_map (measurable_pi_apply 0).aemeasurable
    ((measurable_axialStrain (d := d) cstar hcstar).pow_const 2).aestronglyMeasurable]
  have ha : (cstar ^ (-(1 / 2 : ℝ))) ^ 2 = cstar⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hcstar.le]
    norm_num [Real.rpow_neg_one]
  simp only [axialStrain, mul_pow, integral_const_mul, ha]
  simp only [pow_two, integral_oneShellStationary_mul_eq_freshC M γ cstar hM hRot,
    Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, freshC, Matrix.one_apply_eq]
  have hd : (1 : ℝ) < d := by exact_mod_cast M.shellPrefix.dimension
  have hd' : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Sign reversal of all shells preserves the law and reverses the axial strain. -/
theorem map_axialStrain_neg (M : ABKModel d) (γ cstar : ℝ) (hcstar : 0 < cstar)
    (hM : IsShellModel M γ cstar) :
    let ρ := (ShellField.zeroShellLaw M.P).toMeasure
    ρ.map (axialStrain cstar hcstar) = ρ.map (fun j ↦ -axialStrain cstar hcstar j) := by
  let X := axialStrain (d := d) cstar hcstar
  let P := M.P.toMeasure
  let Y (ω : ℤ → ShellField d) := X (ω 0)
  have hX : Measurable X := measurable_axialStrain cstar hcstar
  have hY : Measurable Y := hX.comp (measurable_pi_apply 0)
  change (P.map (fun ω : ℤ → ShellField d ↦ ω 0)).map X =
    (P.map (fun ω : ℤ → ShellField d ↦ ω 0)).map (fun j ↦ -X j)
  rw [Measure.map_map hX (measurable_pi_apply 0), Measure.map_map (show Measurable (fun j ↦ -X j) from hX.neg) (measurable_pi_apply 0)]
  change P.map Y = P.map (fun ω ↦ -Y ω)
  have hneg : (fun ω ↦ -Y ω) =ᵐ[P] Y ∘ ShellField.negateSequence := by
    filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM 0 0] with ω hω
    have hc := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hω 0) 0).neg
    have hlim : Tendsto (fun n ↦ oneShellBallSeq 0 (ShellField.negate (ω 0)) n 0 0) atTop
        (𝓝 (-oneShellStationary 0 (ω 0) 0 0)) := hc.congr fun n ↦ by
      unfold oneShellBallSeq
      rw [oneShellMatrix_negate, Matrix.neg_apply]
    have he : oneShellStationary 0 (ShellField.negate (ω 0)) 0 0 =
        -oneShellStationary 0 (ω 0) 0 0 := hlim.limUnder_eq
    simp only [Y, X, axialStrain, Function.comp_apply, ShellField.negateSequence_apply, he, mul_neg]
  rw [Measure.map_congr hneg, ← Measure.map_map hY ShellField.measurable_negateSequence]
  rw [show P.map ShellField.negateSequence = P from congrArg ProbabilityMeasure.toMeasure M.J3.negation]

end QuenchedIntermittency
