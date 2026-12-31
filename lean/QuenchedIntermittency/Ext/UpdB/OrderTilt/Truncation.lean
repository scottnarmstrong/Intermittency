module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import AnomalousScaling.Fresh.Shell.MeanValue
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Entropy
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF
import QuenchedIntermittency.Ext.UpdB.Strain.Moments
import QuenchedIntermittency.Ext.UpdB.Strain.Profile

/-! # Truncation of the axial strain

Section 11, Step 1(ii), first assertion. The strain `𝖷^{(r)}` read off in the Euclidean ball of
radius `3^r` is within `C 3^{-dr/2}` of the axial strain in the sub-Gaussian norm (e.ord1.trunc).
Hence the logarithm of its moment generating function and the derivative are within
`C (1 + K) e^{C K²} 3^{-dr/2}` of those of the axial strain, uniformly over the laws.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderTilt

variable {d : ℕ} [NeZero d]

/-- The strain `𝖷^{(r)} = c*^{-1/2} e₁·𝚿_{0,B}(0)e₁` of one shell in the Euclidean ball `B` of radius
`3^r` (Section 11, Step 1). -/
@[expose] noncomputable def truncatedStrain (cstar : ℝ) (r : ℕ) (j : ShellField d) : ℝ :=
  cstar ^ (-(1 / 2 : ℝ)) * oneShellBallSeq 0 j r 0 0

/-- The truncated strain is a measurable function of the shell. -/
theorem measurable_truncatedStrain (cstar : ℝ) (r : ℕ) :
    Measurable (truncatedStrain (d := d) cstar r) :=
  (measurable_oneShellMatrix _ (center_mem_euclideanBall 0 (by positivity)) 0 0).const_mul _

/-- The truncated strain is a symmetric variable. -/
theorem identDistrib_truncatedStrain_neg (M : ABKModel d) (cstar : ℝ) (r : ℕ) :
    IdentDistrib (truncatedStrain (d := d) cstar r) (fun j ↦ -truncatedStrain cstar r j)
      (ShellField.zeroShellLaw M.P).toMeasure (ShellField.zeroShellLaw M.P).toMeasure := by
  have hm := measurable_truncatedStrain (d := d) cstar r
  have hn := ShellField.measurable_negate (d := d)
  have hinv : (ShellField.zeroShellLaw M.P).toMeasure.map ShellField.negate =
      (ShellField.zeroShellLaw M.P).toMeasure := by
    change (M.P.toMeasure.map fun ω ↦ ω 0).map ShellField.negate = M.P.toMeasure.map fun ω ↦ ω 0
    have h := congrArg (Measure.map fun ω : ℤ → ShellField d ↦ ω 0)
      (congrArg ProbabilityMeasure.toMeasure M.J3.negation)
    change (M.P.toMeasure.map ShellField.negateSequence).map _ = _ at h
    rw [Measure.map_map (measurable_pi_apply 0) ShellField.measurable_negateSequence] at h
    rw [Measure.map_map hn (measurable_pi_apply 0)]
    exact h
  have he : (fun j ↦ -truncatedStrain (d := d) cstar r j) =
      truncatedStrain cstar r ∘ ShellField.negate := funext fun j ↦ by
    simp only [truncatedStrain, oneShellBallSeq, Function.comp_apply, oneShellMatrix_negate,
      Matrix.neg_apply, mul_neg]
  refine ⟨hm.aemeasurable, hm.neg.aemeasurable, ?_⟩
  rw [he, ← Measure.map_map hm hn, hinv]

/-- The sub-Gaussian norm is lower semicontinuous under almost sure convergence. -/
theorem psi2Norm_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {b : ℝ} (hb : 0 < b) (hF : ∀ n, Measurable (F n))
    (h : ∀ᶠ n in atTop, psi2Norm (F n) μ ≤ ENNReal.ofReal b)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop (𝓝 (f ω))) :
    psi2Norm f μ ≤ ENNReal.ofReal b := by
  refine psi2Norm_le_of_lintegral_le hb ?_
  have hc : Continuous fun x : ℝ ↦ ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / b ^ 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (‖f ω‖ ^ 2 / b ^ 2)) ∂μ
      = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (Real.exp (‖F n ω‖ ^ 2 / b ^ 2))) atTop ∂μ :=
        lintegral_congr_ae (hl.mono fun ω hω ↦ ((hc.tendsto _).comp hω).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (‖F n ω‖ ^ 2 / b ^ 2)) ∂μ) atTop :=
        lintegral_liminf_le fun n ↦ hc.measurable.comp (hF n)
    _ ≤ 2 := liminf_le_of_frequently_le (h.mono fun n hn ↦
        lintegral_exp_sq_le_two_of_le (hF n).aestronglyMeasurable hb hn).frequently

/-- (e.ord1.trunc): uniformly over the shell laws, the truncated strain and the axial strain have
bounded sub-Gaussian norm, and their difference has norm at most `C 3^{-dr/2}`. -/
theorem exists_psi2Norm_truncatedStrain_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      let ρ := (ShellField.zeroShellLaw M.P).toMeasure
      psi2Norm (axialStrain (d := d) cstar hcstar) ρ ≤ ENNReal.ofReal C ∧
      ∀ r : ℕ, psi2Norm (truncatedStrain (d := d) cstar r) ρ ≤ ENNReal.ofReal C ∧
        psi2Norm (fun j ↦ truncatedStrain cstar r j - axialStrain (d := d) cstar hcstar j) ρ ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (-((d : ℝ) * r / 2))) := by
  obtain ⟨B, hB, hball⟩ := qiStrain_psi2_ball d
  obtain ⟨D, hD, hsub⟩ := exists_psi2Norm_oneShellMatrix_sub_trace_le d
  set a := cstar ^ (-(1 / 2 : ℝ)) with ha'
  have ha : 0 < a := Real.rpow_pos_of_pos hcstar _
  refine ⟨a * B + a * D, by positivity, fun M γ hM ↦ ?_⟩
  intro ρ
  have hρ : M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω 0) = ρ := rfl
  have h0 : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
  have hX (r : ℕ) := measurable_truncatedStrain (d := d) cstar r
  have hlim : ∀ᵐ j ∂ρ, Tendsto (fun n ↦ truncatedStrain cstar n j) atTop
      (𝓝 (axialStrain (d := d) cstar hcstar j)) := by
    have hs : MeasurableSet {j : ShellField d | Tendsto (fun n ↦ truncatedStrain cstar n j) atTop
        (𝓝 (axialStrain cstar hcstar j))} :=
      measurableSet_tendsto_fun hX (measurable_axialStrain cstar hcstar)
    rw [← hρ]
    refine (ae_map_iff (measurable_pi_apply 0).aemeasurable hs).2 ?_
    filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM 0 0] with ω hω
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hω 0) 0).const_mul a
  have hle₁ : a * B ≤ a * B + a * D := le_add_of_nonneg_right (by positivity)
  have hle₂ : a * D ≤ a * B + a * D := le_add_of_nonneg_left (by positivity)
  have hb (r : ℕ) : psi2Norm (truncatedStrain (d := d) cstar r) ρ ≤ ENNReal.ofReal (a * B) := by
    rw [← hρ, psi2Norm_map h0 (hX r)]
    change psi2Norm (fun ω : ℤ → ShellField d ↦ a • oneShellBallSeq 0 (ω 0) r 0 0) _ ≤ _
    rw [psi2Norm_const_smul, abs_of_pos ha, ENNReal.ofReal_mul ha.le]
    exact mul_le_mul_right (hball M γ cstar hM r) _
  have hpow (r : ℕ) : ((3 : ℝ) ^ (0 : ℤ) / 3 ^ r) ^ ((d : ℝ) / 2) =
      (3 : ℝ) ^ (-((d : ℝ) * r / 2)) := by
    rw [zpow_zero, one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hd (r n : ℕ) (hrn : r ≤ n) :
      psi2Norm (fun j ↦ truncatedStrain (d := d) cstar r j - truncatedStrain cstar n j) ρ ≤
        ENNReal.ofReal (a * D * (3 : ℝ) ^ (-((d : ℝ) * r / 2))) := by
    rw [← hρ, psi2Norm_map h0 (f := fun j ↦ truncatedStrain cstar r j - truncatedStrain cstar n j)
      ((hX r).sub (hX n))]
    have hr : (0 : ℝ) < 3 ^ r := by positivity
    have hn : (0 : ℝ) < 3 ^ n := by positivity
    have hU := isDomain_oneShellBall (0 : Vec d) hr
    have hV := isDomain_oneShellBall (0 : Vec d) hn
    have hUV : euclideanBall (0 : Vec d) (3 ^ r) ⊆ euclideanBall 0 (3 ^ n) := fun y hy ↦
      lt_of_lt_of_le (b := ((3 : ℝ) ^ r) ^ 2) hy
        (pow_le_pow_left₀ hr.le (pow_le_pow_right₀ (by norm_num) hrn) 2)
    have h := le_self_add.trans (hsub M γ cstar hM 0 _ _ hU hV hUV 0
      (center_mem_euclideanBall 0 hr) _ hr subset_rfl)
    have hentry : psi2Norm (fun ω : ℤ → ShellField d ↦
        oneShellMatrix hU (ω 0) 0 0 0 - oneShellMatrix hV (ω 0) 0 0 0) M.P.toMeasure ≤
          ENNReal.ofReal (D * (3 : ℝ) ^ (-((d : ℝ) * r / 2))) := by
      refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans (h.trans_eq ?_)
      · rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
        exact abs_entry_le_matrixOperatorNorm
          (oneShellMatrix hU (ω 0) 0 - oneShellMatrix hV (ω 0) 0) 0 0
      · rw [hpow, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    rw [show (fun ω : ℤ → ShellField d ↦ truncatedStrain cstar r (ω 0) -
        truncatedStrain cstar n (ω 0)) = fun ω ↦ a • (oneShellMatrix hU (ω 0) 0 0 0 -
          oneShellMatrix hV (ω 0) 0 0 0) from funext fun ω ↦ (mul_sub _ _ _).symm,
      psi2Norm_const_smul, abs_of_pos ha, mul_assoc, ENNReal.ofReal_mul ha.le]
    exact mul_le_mul_right hentry _
  refine ⟨?_, fun r ↦ ⟨(hb r).trans (ENNReal.ofReal_le_ofReal hle₁), ?_⟩⟩
  · exact (psi2Norm_le_of_ae_tendsto (by positivity) hX (.of_forall hb) hlim).trans
      (ENNReal.ofReal_le_ofReal hle₁)
  · refine (psi2Norm_le_of_ae_tendsto (F := fun n j ↦ truncatedStrain cstar r j -
      truncatedStrain cstar n j) (by positivity) (fun n ↦ (hX r).sub (hX n))
      ((eventually_ge_atTop r).mono fun n hn ↦ hd r n hn)
      (hlim.mono fun j hj ↦ hj.const_sub _)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hle₂ (by positivity)

/-- Section 11, Step 1(ii), first assertion. For the logarithm `Λ_r` of the moment generating
function of the strain truncated at radius `3^r`: all exponential moments are finite and at least
one, `Λ_r` is smooth, even and convex with `0 ≤ Λ_r(K) ≤ C K²`, its derivative is the mean under the
tilted law, and `Λ_r` and `Λ_r'` are within `C (1 + K) e^{C K²} 3^{-dr/2}` of `Λ = Υ log 3` and `Λ'`
for `K ≥ 0`. The constant depends only on the dimension and `c*`. -/
theorem truncatedStrain_logMGF (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ)
      (r : ℕ),
      let X := truncatedStrain (d := d) cstar r
      let L := cgf X ρ.toMeasure
      let LL := fun K ↦ Real.log 3 * strainProfile cstar ρ hρ K
      (Integrable (fun j ↦ Real.exp (X j ^ 2 / C)) ρ.toMeasure ∧
        ∫ j, Real.exp (X j ^ 2 / C) ∂ρ.toMeasure ≤ 2) ∧
      (∀ K : ℝ, Integrable (fun j ↦ Real.exp (K * X j)) ρ.toMeasure ∧
        1 ≤ ∫ j, Real.exp (K * X j) ∂ρ.toMeasure) ∧
      ContDiff ℝ (⊤ : ℕ∞) L ∧ (∀ K, L (-K) = L K) ∧ ConvexOn ℝ Set.univ L ∧
      (∀ K, 0 ≤ L K ∧ L K ≤ C * K ^ 2) ∧
      (∀ K, Integrable X (ρ.toMeasure.tilted fun j ↦ K * X j) ∧
        deriv L K = ∫ j, X j ∂ρ.toMeasure.tilted fun j ↦ K * X j) ∧
      ∀ K, 0 ≤ K → |L K - LL K| + |deriv L K - deriv LL K| ≤
        C * (1 + K) * Real.exp (C * K ^ 2) * (3 : ℝ) ^ (-((d : ℝ) * r / 2)) := by
  obtain ⟨b, hb, hpsi⟩ := exists_psi2Norm_truncatedStrain_le d cstar hcstar
  let C := max (4 * b ^ 2) (36 * Real.exp (4 * b ^ 2) * b)
  have hbC : b ^ 2 ≤ C := (le_max_left _ _).trans' (by nlinarith only [sq_nonneg b])
  have hC : 0 < C := (by positivity : 0 < b ^ 2).trans_le hbC
  refine ⟨C, hC, fun ρ hρ r ↦ ?_⟩
  intro X L LL
  obtain ⟨M, hM, hRot, hMρ⟩ := hρ.2
  obtain ⟨hA, hT⟩ := hpsi M M.gamma hM
  rw [hMρ] at hA hT
  obtain ⟨hXb, hXA⟩ := hT r
  have hs : IdentDistrib X (fun j ↦ -X j) ρ.toMeasure ρ.toMeasure := by
    have := identDistrib_truncatedStrain_neg M cstar r
    rwa [hMρ] at this
  have hm : Measurable X := measurable_truncatedStrain cstar r
  have hmA := measurable_axialStrain (d := d) cstar hcstar
  have hexp (K : ℝ) := integrable_exp_mul_of_psi2Norm hm.aemeasurable hb.le hXb K
  have hint (K : ℝ) := mem_interior_integrableExpSet hm.aemeasurable hb.le hXb K
  have hX0 : ∫ j, X j ∂ρ.toMeasure = 0 := by
    have := hs.integral_eq
    rw [integral_neg] at this
    linarith only [this]
  have hA0 : ∫ j, axialStrain cstar hcstar j ∂ρ.toMeasure = 0 := by
    have hsA : IdentDistrib (axialStrain cstar hcstar) (fun j ↦ -axialStrain cstar hcstar j)
        ρ.toMeasure ρ.toMeasure :=
      ⟨hmA.aemeasurable, hmA.neg.aemeasurable, by
        have := map_axialStrain_neg M M.gamma cstar hcstar hM
        rwa [hMρ] at this⟩
    have := hsA.integral_eq
    rw [integral_neg] at this
    linarith only [this]
  have hX1 := (memLp_two_of_psi2Norm hm.aemeasurable hb.le hXb).1.integrable one_le_two
  have hone (K : ℝ) : 1 ≤ mgf X ρ.toMeasure K := one_le_mgf hX1 hX0 (hexp K)
  have hLL : LL = cgf (axialStrain (d := d) cstar hcstar) ρ.toMeasure := funext fun K ↦ by
    have hlog : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    exact mul_div_cancel₀ _ hlog
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_iff_contDiffAt.2 fun K ↦ (analyticAt_cgf (hint K)).contDiffAt
  refine ⟨?_, fun K ↦ ⟨hexp K, hone K⟩, hsmooth, fun K ↦ ?_, ?_, fun K ↦ ⟨Real.log_nonneg (hone K),
    ?_⟩, fun K ↦ ⟨?_, (integral_tilted_mul_self (hint K)).symm⟩, fun K hK ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := integrable_exp_sq_div hm.aemeasurable hb hXb
    have hle (j : ShellField d) : Real.exp (X j ^ 2 / C) ≤ Real.exp (X j ^ 2 / b ^ 2) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hbC)
    have hi : Integrable (fun j ↦ Real.exp (X j ^ 2 / C)) ρ.toMeasure :=
      h₁.mono' ((hm.pow_const 2).div_const _).exp.aestronglyMeasurable (.of_forall fun j ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hle j)
    exact ⟨hi, (integral_mono hi h₁ hle).trans h₂⟩
  · have := (hs.comp ((measurable_id.const_mul K).exp)).integral_eq
    simp only [Function.comp_def, id_eq] at this
    simp only [L, cgf, mgf, this, neg_mul, mul_neg]
  · refine convexOn_of_deriv2_nonneg' convex_univ (hsmooth.differentiable (by simp)).differentiableOn
      ((hsmooth.iterate_deriv 1).differentiable (by simp)).differentiableOn fun K _ ↦ ?_
    have := (variance_nonneg X (ρ.toMeasure.tilted (K * X ·))).trans_eq (variance_tilted_mul (hint K))
    rwa [iteratedDeriv_eq_iterate] at this
  · exact (cgf_le_sq_mul_sq hs hb hXb K).trans (mul_le_mul_of_nonneg_right hbC (sq_nonneg K))
  · exact (memLp_tilted_mul (hint K) 1).integrable le_rfl
  · rw [hLL]
    refine (abs_cgf_sub_add_abs_deriv_cgf_sub_le hm.aemeasurable hmA.aemeasurable hb.le hXb hA hX0
      hA0 (by positivity) hXA hK).trans ?_
    calc _ = (36 * Real.exp (4 * b ^ 2) * b) * ((1 + K) * Real.exp (4 * b ^ 2 * K ^ 2)) *
          (3 : ℝ) ^ (-((d : ℝ) * r / 2)) := by ring
      _ ≤ C * ((1 + K) * Real.exp (C * K ^ 2)) * (3 : ℝ) ^ (-((d : ℝ) * r / 2)) := by
        have h₁ : 36 * Real.exp (4 * b ^ 2) * b ≤ C := le_max_right _ _
        have h₂ : 4 * b ^ 2 ≤ C := le_max_left _ _
        gcongr
      _ = _ := by ring

end QuenchedIntermittency.OrderTilt
