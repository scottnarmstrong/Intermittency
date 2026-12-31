module

public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Omit.WeightedPairing
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The expected cutoff pairing of two stationary gradient realizations -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Pairing PairingScaling FractionalNecas Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal InnerProductSpace

private theorem reinsertion_holder_pair_product_integral {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {N M R : Ω → ℝ≥0∞}
    (hN : MemLp N (ENNReal.ofReal (8 / 3)) μ) (hM : MemLp M (ENNReal.ofReal (8 / 3)) μ)
    (hR : AEMeasurable R μ) :
    (∫⁻ ω, R ω * (N ω * M ω) ∂μ) ≤
      (∫⁻ ω, R ω ^ (4 : ℕ) ∂μ) ^ (1 / 4 : ℝ) *
        (eLpNorm N (ENNReal.ofReal (8 / 3)) μ * eLpNorm M (ENNReal.ofReal (8 / 3)) μ) := by
  have hp : (4 : ℝ).HolderConjugate (4 / 3 : ℝ) := by
    norm_num [Real.holderConjugate_iff]
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp hR (hN.aemeasurable.mul hM.aemeasurable)
  have he (f : Ω → ℝ≥0∞) (hf : AEStronglyMeasurable f μ) :
      eLpNorm f (ENNReal.ofReal (8 / 3)) μ =
        (∫⁻ ω, (f ω) ^ (8 / 3 : ℝ) ∂μ) ^ (3 / 8 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
    simp only [enorm_eq_self, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 8 / 3)]
    norm_num
  have h₂ := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr
    (p := 4 / 3) (q := 8 / 3) (r := 8 / 3) (by norm_num) (by norm_num) (by norm_num)
    μ hN.aemeasurable hM.aemeasurable
  norm_num [Pi.mul_apply] at h₂
  rw [he _ hN.aestronglyMeasurable, he _ hM.aestronglyMeasurable]
  have hEq : (fun ω => R ω ^ (4 : ℝ)) = fun ω => R ω ^ (4 : ℕ) := by
    funext ω
    rw [← ENNReal.rpow_natCast]
    norm_num
  rw [hEq] at h₁
  norm_num [Pi.mul_apply] at h₁
  exact h₁.trans (mul_le_mul_right h₂ _)

private theorem reinsertion_cutoff_probability {d : ℕ} (m : ℤ) :
    IsProbabilityMeasure (necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ m)) := by
  let r := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp only [r]; positivity
  refine ⟨?_⟩
  rw [necas_cube_measure_eq_restrict 0 hr, Measure.smul_apply, Measure.restrict_apply_univ,
    Classical.volume_openCube_side 0 hr, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_one]

private theorem reinsertion_cutoff_kernel_integral {d : ℕ} (m : ℤ) (f : Vec d → ℝ) :
    (∫ x, f x ∂necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ m)) =
      volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ m)) f := by
  let r := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp only [r]; positivity
  rw [necas_cube_measure_eq_restrict 0 hr, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    volumeAverage, Classical.volume_openCube_side 0 hr, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Integrating the scaled local pairing bound on the regular shell
law controls the stationary inner product. The two pair norms use
order (8/3), and the cutoff score uses order four. -/
theorem reinsertion_stationary_pairing_bound {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (χ : Vec d → ℝ) (hc : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ m))
    (hχm : volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ m)) χ = 1 / 2)
    (B : ℝ) (hB : 0 ≤ B) (hχB : pairingTestSize m χ ≤ ENNReal.ofReal B)
    (X Y : ShellGradientL2 P) :
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let hg : 0 < γ := (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.gamma_pos
    let a (ω : OmegaReg d γ) y := cutoff m (cutoffSampleOfOmegaReg hg ω) y
    ∀ (u v : OmegaReg d γ → H1Function V) (F G : OmegaReg d γ → Vec d → Vec d),
    (∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volumeMeasureOn V] fun x => (shellRealization X ω.1 x).toVec) →
    (∀ᵐ ω ∂μ, (v ω).grad =ᵐ[volumeMeasureOn V] fun x => (shellRealization Y ω.1 x).toVec) →
    (∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun (closure V) ∧ ContinuousOn (v ω).toFun (closure V) ∧
      ContinuousOn (F ω) (closure V) ∧ ContinuousOn (G ω) (closure V) ∧
      IsDivFormWeakSolutionOn (fun y => ν.1 • (1 : Mat d) + a ω y) V (u ω) (F ω) ∧
      IsDivFormWeakSolutionOn (fun y => ν.1 • (1 : Mat d) + -a ω y) V (v ω) (G ω)) →
    let N (ω : OmegaReg d γ) := holderPairNorm m β σ V (u ω).toFun (F ω)
    let M (ω : OmegaReg d γ) := holderPairNorm m β σ V (v ω).toFun (G ω)
    let p := ENNReal.ofReal (8 / 3)
    MemLp N p μ → MemLp M p μ →
      ENNReal.ofReal |ν.1 * ⟪X, Y⟫_ℝ| ≤ ENNReal.ofReal (2 * B * σ) *
        localPairingFourthMoment hP Creg m ν * (eLpNorm N p μ * eLpNorm M p μ) := by
  intro μ V σ β hg a u v F G hu hv hUV N M p hN hM
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  let η := necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ m)
  let : IsProbabilityMeasure η := reinsertion_cutoff_probability m
  obtain ⟨Cχ, hCχ⟩ := hc.continuous.bounded_above_of_compact_support hχc
  obtain ⟨hi, hI⟩ := SpontaneousStochasticity.Omit.omission_weighted_stationary_pairing hP η χ
    hc.continuous.measurable hCχ ((reinsertion_cutoff_kernel_integral m χ).trans hχm) X Y ν.1
  let f (ω : ShellSequence d) := ∫ x, χ x *
    (ν.1 * vecDot (shellRealization X ω x).toVec (shellRealization Y ω x).toVec) ∂η
  have hf : Integrable f P.toMeasure := hi.integral_prod_left
  let T : OmegaReg d γ → ShellSequence d := Subtype.val
  have hT : MeasurePreserving T μ P.toMeasure := reinsertion_regular_orientation_preserving P hP false
  let R (ω : ShellSequence d) := localPairingRandomScore hP Creg m ν 0 ω
  have hRm : Measurable R := (measurable_localPairingRandomScore hP Creg hβ₀ hβ m ν 0).mono
    (Shell.restrictionSigma_le_ambient (Set.Iic m) _) le_rfl
  have hRfour : (∫⁻ ω, (R (T ω)) ^ (4 : ℕ) ∂μ) ^ (1 / 4 : ℝ) =
      localPairingFourthMoment hP Creg m ν := by
    change _ = (∫⁻ ω, (R ω) ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ)
    rw [← hT.map_eq, lintegral_map (hRm.pow_const 4) hT.measurable]
  have hp₀ : p ≠ 0 := by norm_num [p]
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hσ := (effectiveDiffusivity P hP m ν).2
  have hQU : Q ⊆ V := Dirmean.dirichlet_openCube_mono 0 (by omega)
  have hpoint : ∀ᵐ ω ∂μ, ENNReal.ofReal |f (T ω)| ≤ ENNReal.ofReal (B * σ) *
      (R (T ω) * (N ω * M ω)) := by
    filter_upwards [hu, hv, hUV, reinsertion_readout_ae_finite hp₀ hpt hN,
      reinsertion_readout_ae_finite hp₀ hpt hM] with ω huω hvω hh hn hm
    have huQ := huω.filter_mono (ae_mono (Measure.restrict_mono_set volume hQU))
    have hvQ := hvω.filter_mono (ae_mono (Measure.restrict_mono_set volume hQU))
    have hF : f (T ω) = ν.1 * (volume Q).toReal⁻¹ *
        ∫ x in Q, χ x * vecDot ((u ω).grad x) ((v ω).grad x) := by
      dsimp only [f]
      rw [reinsertion_cutoff_kernel_integral, volumeAverage]
      have he : (∫ x in Q, χ x * (ν.1 * vecDot (shellRealization X (T ω) x).toVec
          (shellRealization Y (T ω) x).toVec)) =
          ∫ x in Q, ν.1 * (χ x * vecDot ((u ω).grad x) ((v ω).grad x)) := by
        apply integral_congr_ae
        filter_upwards [huQ, hvQ] with x hx hy
        rw [hx, hy, mul_left_comm]
      rw [he, integral_const_mul]
      ring
    obtain ⟨huC, hvC, hFC, hGC, hUw, hVw⟩ := hh
    have H := abs_cutoff_pairing_le hP Creg hβ₀ hβ ν m 0 ω (u ω) (v ω) (F ω) (G ω) χ
      huC hvC hFC hGC hUw hVw hc hχc hχs hn hm
    have hfR := localPairingRandomScore_lt_top hP Creg hβ₀ hβ m ν 0 ω.1
    have htest := hχB.trans_lt ENNReal.ofReal_lt_top
    rw [hF]
    refine (ENNReal.ofReal_le_ofReal H).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htest.ne, ENNReal.ofReal_toReal hn.ne,
      ENNReal.ofReal_toReal hm.ne, ENNReal.ofReal_toReal hfR.ne, ENNReal.ofReal_mul hB]
    have hs : pairingTestSize m χ * ENNReal.ofReal σ * N ω * M ω * R (T ω) ≤
        ENNReal.ofReal B * ENNReal.ofReal σ * N ω * M ω * R (T ω) :=
      mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hχB _) _) _) _
    exact hs.trans_eq (by ac_rfl)
  have hIf : (∫ ω, f (T ω) ∂μ) = ∫ ω, f ω ∂P.toMeasure := by
    rw [← hT.map_eq] at hf ⊢
    exact (integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hnorm := enorm_integral_le_lintegral_enorm (μ := μ) (f ∘ T)
  simp only [Real.enorm_eq_ofReal_abs, Function.comp_apply] at hnorm
  have hin := hnorm.trans (lintegral_mono_ae hpoint)
  change _ ≤ ∫⁻ ω, ENNReal.ofReal (B * σ) * (R ∘ T * (N * M)) ω ∂μ at hin
  rw [lintegral_const_mul'' _ (((hRm.comp hT.measurable).aemeasurable.mul
    (hN.aemeasurable.mul hM.aemeasurable)))] at hin
  have hpI := reinsertion_holder_pair_product_integral hN hM (hRm.comp hT.measurable).aemeasurable
  change ν.1 * ⟪X, Y⟫_ℝ = 2 * ∫ ω, f ω ∂P.toMeasure at hI
  rw [hI, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num), ← hIf]
  have hbound := mul_le_mul_right hpI (ENNReal.ofReal (B * σ))
  simp only [Function.comp_apply] at hbound
  rw [hRfour] at hbound
  refine (mul_le_mul_right (hin.trans hbound) _).trans_eq ?_
  rw [mul_assoc (2 : ℝ) B σ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ac_rfl

end SpontaneousStochasticity.Reinsert
