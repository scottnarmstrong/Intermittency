module

public import MatrixChaos.Frozen.Defs.noiseH
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.kernelK
import MatrixChaos.Noise.Kernel.Profile
import MatrixChaos.Separable.KernelEst.K2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The measures `ν_u` of Lemma 10.1, Step 1: definition and the case `γ > d`

For a (K2) kernel with `κ₀ = 1`, `ν_u` is the measure with the density
`noiseDensity k₀ γ u z = ρ_u^{-2} (e^{γ K_u(z)} - 1)` (`10-pf-noise.tex:22`). For `γ > d` the
substitution `z = e^{-u} w` and dominated convergence give the mass bound, the limit of
`∫ g dν_u` and the integrability of `e^{-γ H}` (`10-pf-noise.tex:23`). -/

public section

open MeasureTheory Measure Filter Topology Set
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}

/-- The density `ρ_u^{-2} (e^{γ K_u(z)} - 1)` of the measure `ν_u`. -/
@[expose] noncomputable def noiseDensity (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (u : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (noiseRho d γ u)⁻¹ ^ 2 * (Real.exp (γ * kernelK k₀ u z 0) - 1)

theorem noiseDensity_nonneg (h : SatisfiesK2 k₀ 1 φ) (hγ : 0 ≤ γ) (u : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ noiseDensity k₀ γ u z :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp
    (mul_nonneg hγ (Separable.kernelK_mem_Icc_of_satisfiesK2 h u z 0).1)))

theorem continuous_noiseDensity (h : SatisfiesK2 k₀ 1 φ) (γ : ℝ) (u : ℝ≥0) :
    Continuous (noiseDensity k₀ γ u) := by
  have hK : Continuous fun z => kernelK k₀ u z 0 :=
    (continuous_kernelK_zero h).comp (Continuous.prodMk_right u)
  unfold noiseDensity
  fun_prop

theorem noiseDensity_eq_zero (h : SatisfiesK2 k₀ 1 φ) (γ : ℝ) (u : ℝ≥0)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 1 ≤ ‖z‖) : noiseDensity k₀ γ u z = 0 := by
  simp [noiseDensity,
    Separable.kernelK_eq_zero_of_satisfiesK2 h u (x := z) (y := 0) (by simpa using hz)]

theorem integrable_mul_noiseDensity (h : SatisfiesK2 k₀ 1 φ) (γ : ℝ) (u : ℝ≥0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable fun z => g z * noiseDensity k₀ γ u z := by
  refine (hg.mul (continuous_noiseDensity h γ u)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => ?_)
  rw [mem_closedBall_zero_iff, not_le] at hz
  simp [noiseDensity_eq_zero h γ u hz.le]

/-! ## The case `γ > d` -/

/-- The integrand after the substitution `z = e^{-u} w`. -/
private noncomputable def superProfile (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (u : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(γ * ∫ v in (0 : ℝ)..u, (1 - k₀ (Real.exp (-v) • w))))
    - Real.exp (-(γ * u))

private theorem integral_mul_noiseDensity_super (h : SatisfiesK2 k₀ 1 φ) (hγ : (d : ℝ) < γ)
    (u : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z, g z * noiseDensity k₀ γ u z
      = ∫ w, g (Real.exp (-u) • w) * superProfile k₀ γ u w := by
  have hscale := integral_comp_smul_of_nonneg volume
    (fun z => g z * noiseDensity k₀ γ u z) (Real.exp (-u)) (hR := (Real.exp_pos _).le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity),
    ← integral_const_mul] at hscale
  rw [← hscale]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have hρ : (noiseRho d γ u)⁻¹ ^ 2 = Real.exp (-((γ - d) * u)) := by
    rw [noiseRho, ite_eq_right hγ.ne', ← Real.exp_neg, sq, ← Real.exp_add]
    congr 1
    ring
  have hc : Real.exp (-u) ^ d * Real.exp (-((γ - d) * u)) = Real.exp (-(γ * u)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hexp : Real.exp (-(γ * u)) * Real.exp (γ * kernelK k₀ u (Real.exp (-u) • w) 0)
      = Real.exp (-(γ * ∫ v in (0 : ℝ)..u, (1 - k₀ (Real.exp (-v) • w)))) := by
    rw [kernelK_exp_neg_smul h, ← Real.exp_add]
    congr 1
    ring
  simp only [noiseDensity, superProfile, hρ, ← hexp, ← hc]
  ring

private theorem superProfile_bounds (h : SatisfiesK2 k₀ 1 φ) (hγ : 0 ≤ γ) (u : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ superProfile k₀ γ u w ∧ superProfile k₀ γ u w ≤ 2 ^ γ * (1 + ‖w‖) ^ (-γ) := by
  set z := Real.exp (-u) • w with hz
  have hH : (∫ v in (0 : ℝ)..u, (1 - k₀ (Real.exp (-v) • w))) = u - kernelK k₀ u z 0 := by
    rw [hz, kernelK_exp_neg_smul h]
    ring
  have h0 := (Separable.kernelK_mem_Icc_of_satisfiesK2 h u z 0).1
  have h1 : kernelK k₀ u z 0 ≤ u := by
    simpa using (Separable.kernelK_mem_Icc_of_satisfiesK2 h u z 0).2
  rw [superProfile, hH]
  refine ⟨sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)), ?_⟩
  set m := max 1 ‖w‖ with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hmain : Real.exp (-(γ * (u - kernelK k₀ u z 0))) - Real.exp (-(γ * u)) ≤ m ^ (-γ) := by
    rcases le_total ‖w‖ 1 with hw | hw
    · rw [hm, max_eq_left hw, Real.one_rpow]
      have : Real.exp (-(γ * (u - kernelK k₀ u z 0))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      linarith [Real.exp_pos (-(γ * u))]
    rw [hm, max_eq_right hw]
    have hw0 : 0 < ‖w‖ := one_pos.trans_le hw
    have hzn : ‖z‖ = Real.exp (-u) * ‖w‖ := by
      rw [hz, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlog := Real.log_nonneg hw
    rcases le_total (Real.log ‖w‖) u with hu | hu
    · set a : ℝ≥0 := (u - Real.log ‖w‖).toNNReal with ha
      have haw : (a : ℝ) = u - Real.log ‖w‖ := Real.coe_toNNReal _ (sub_nonneg.2 hu)
      have hau : a ≤ u := by
        rw [← NNReal.coe_le_coe, haw]
        linarith
      have hK : kernelK k₀ u z 0 ≤ u - Real.log ‖w‖ := by
        rw [Separable.kernelK_eq_of_satisfiesK2 h hau]
        · simpa [haw] using (Separable.kernelK_mem_Icc_of_satisfiesK2 h a z 0).2
        rw [sub_zero, haw, hzn, neg_sub, Real.exp_sub, Real.exp_log hw0, Real.exp_neg]
        exact le_of_eq (by field_simp)
      have : Real.exp (-(γ * (u - kernelK k₀ u z 0))) ≤ ‖w‖ ^ (-γ) := by
        rw [Real.rpow_def_of_pos hw0]
        exact Real.exp_le_exp.2 (by nlinarith)
      linarith [Real.exp_pos (-(γ * u))]
    · have hK : kernelK k₀ u z 0 = 0 := by
        refine Separable.kernelK_eq_zero_of_satisfiesK2 h u ?_
        rw [sub_zero, hzn, Real.exp_neg, ← div_eq_inv_mul, one_le_div (Real.exp_pos _)]
        exact (Real.exp_le_exp.2 hu).trans_eq (Real.exp_log hw0)
      rw [hK, sub_zero, sub_self]
      positivity
  refine hmain.trans ?_
  have h2m : 1 + ‖w‖ ≤ 2 * m := by linarith [le_max_right 1 ‖w‖]
  have := Real.rpow_le_rpow_of_nonpos (by positivity) h2m (neg_nonpos.2 hγ)
  rw [Real.mul_rpow zero_le_two hm0.le] at this
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
  rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem continuous_superProfile (h : SatisfiesK2 k₀ 1 φ) (γ : ℝ) (u : ℝ≥0) :
    Continuous (superProfile k₀ γ u) := by
  have hk := (Separable.contDiff_of_satisfiesK2 h).continuous
  have : Continuous fun w : EuclideanSpace ℝ (Fin d) =>
      ∫ v in (0 : ℝ)..u, (1 - k₀ (Real.exp (-v) • w)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : EuclideanSpace ℝ (Fin d)) (v : ℝ) => 1 - k₀ (Real.exp (-v) • w))
      (by fun_prop) _ _
  unfold superProfile
  fun_prop

private theorem tendsto_superProfile (h : SatisfiesK2 k₀ 1 φ) (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ≥0 => superProfile k₀ γ u w) atTop
      (𝓝 (Real.exp (-(γ * noiseH k₀ w)))) := by
  have hu : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have h1 := (((tendsto_integral_noiseH h w).comp hu).const_mul γ).neg.rexp
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hu.const_mul_atTop hγ)
  simpa [superProfile, Function.comp_def] using h1.sub h2

private theorem integrable_japanese (hγ : (d : ℝ) < γ) :
    Integrable fun w : EuclideanSpace ℝ (Fin d) => 2 ^ γ * (1 + ‖w‖) ^ (-γ) :=
  (integrable_one_add_norm (by rwa [finrank_euclideanSpace_fin])).const_mul _

theorem integrable_exp_noiseH (h : SatisfiesK2 k₀ 1 φ) (hγ : (d : ℝ) < γ) :
    Integrable fun w => Real.exp (-(γ * noiseH k₀ w)) := by
  have hγ0 : 0 < γ := (Nat.cast_nonneg d).trans_lt hγ
  have := continuous_noiseH h
  refine (integrable_japanese hγ).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_of_tendsto' (tendsto_superProfile h hγ0 w) fun u =>
    (superProfile_bounds h hγ0.le u w).2

private theorem norm_mul_superProfile_le (h : SatisfiesK2 k₀ 1 φ) (hγ : 0 ≤ γ) (u : ℝ≥0)
    {x M : ℝ} (hx : |x| ≤ M) (w : EuclideanSpace ℝ (Fin d)) :
    ‖x * superProfile k₀ γ u w‖ ≤ M * (2 ^ γ * (1 + ‖w‖) ^ (-γ)) := by
  obtain ⟨h0, h1⟩ := superProfile_bounds h hγ u w
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_mul hx h1 h0 ((abs_nonneg x).trans hx)

theorem tendsto_integral_mul_noiseDensity_of_lt (h : SatisfiesK2 k₀ 1 φ) (hγ : (d : ℝ) < γ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) :
    Tendsto (fun u : ℝ≥0 => ∫ z, g z * noiseDensity k₀ γ u z) atTop
      (𝓝 ((∫ w, Real.exp (-(γ * noiseH k₀ w))) * g 0)) := by
  have hγ0 : 0 < γ := (Nat.cast_nonneg d).trans_lt hγ
  simp only [integral_mul_noiseDensity_super h hγ]
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w => M * (2 ^ γ * (1 + ‖w‖) ^ (-γ))) (.of_forall fun u => ?_)
    (.of_forall fun u => .of_forall fun w => norm_mul_superProfile_le h hγ0.le u (hM _) w)
    ((integrable_japanese hγ).const_mul M) (.of_forall fun w => ?_)
  · have := continuous_superProfile h γ u
    exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [mul_comm]
  refine Tendsto.mul ((hg.tendsto 0).comp ?_) (tendsto_superProfile h hγ0 w)
  have hu : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  simpa [Function.comp_def] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).smul_const w

/-- The masses of the measures `ν_u` for `γ > d` are bounded by a number free of the kernel. -/
theorem integral_noiseDensity_le_of_lt (h : SatisfiesK2 k₀ 1 φ) (hγ : (d : ℝ) < γ) (u : ℝ≥0) :
    ∫ z, noiseDensity k₀ γ u z
      ≤ ∫ w : EuclideanSpace ℝ (Fin d), 2 ^ γ * (1 + ‖w‖) ^ (-γ) := by
  have hγ0 : 0 ≤ γ := (Nat.cast_nonneg d).trans hγ.le
  have heq := integral_mul_noiseDensity_super h hγ u (fun _ => (1 : ℝ))
  simp only [one_mul] at heq
  rw [heq]
  refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (integrable_japanese hγ)
    (.of_forall fun w => ?_))
  simpa using norm_mul_superProfile_le h hγ0 u (x := 1) (M := 1) (by simp) w

end MatrixChaos.Noise
