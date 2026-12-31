module

public import SpontaneousStochasticity.Reinsert.CutoffHolder
public import SpontaneousStochasticity.Reinsert.Close.HolderClosure
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Classical.CampanatoAverages
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section3.Cutoff.Limit
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.CutoffDepthMoment
import SpontaneousStochasticity.Blocksetup.PotentialHolderMeasurability
import SpontaneousStochasticity.Blocksetup.HolderMomentBounds
import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section5.Support.SolutionScaling
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The order-8/3 Hölder readout of the forced cutoff equation -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Interfaces.Perturb
open Gauge Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

private theorem reinsertion_even_holder_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z O L H : Ω → ℝ≥0∞) (C : ℝ≥0∞) (hC : C < ∞)
    (hZ : MemLp Z 8 μ) (hO : MemLp O 4 μ) (hL : MemLp L 4 μ)
    (hH : AEMeasurable H μ)
    (hpt : ∀ᵐ ω ∂μ, H ω ≤ C * Z ω * (O ω + L ω)) :
    MemLp H (ENNReal.ofReal (8 / 3)) μ ∧ eLpNorm H (ENNReal.ofReal (8 / 3)) μ ≤
      C * eLpNorm Z 8 μ * (eLpNorm O 4 μ + eLpNorm L 4 μ) := by
  let r := ENNReal.ofReal (8 / 3)
  have hSum : MemLp (O + L) 4 μ := hO.add hL
  have hexp : r.toReal = 8 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have hM : AEMeasurable (Z * (O + L)) μ := hZ.aemeasurable.mul hSum.aemeasurable
  have hProd : eLpNorm (Z * (O + L)) r μ ≤ eLpNorm Z 8 μ * eLpNorm (O + L) 4 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num [r]) (by simp [r]) hM.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hZ.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hSum.aestronglyMeasurable,
      hexp]
    have h := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr
      (p := 8 / 3) (q := 8) (r := 4) (by norm_num) (by norm_num) (by norm_num)
      μ hZ.aemeasurable hSum.aemeasurable
    simpa only [enorm_eq_self, ENNReal.toReal_ofNat, Pi.mul_apply] using h
  have hN := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := Z * (O + L)) r hH.aestronglyMeasurable
    (by simpa only [enorm_eq_self, Pi.mul_apply, Pi.add_apply, mul_assoc] using hpt)
  have hfin := ENNReal.mul_lt_top hZ.eLpNorm_lt_top hSum.eLpNorm_lt_top
  refine ⟨memLp_iff.mpr (hN.trans_lt (ENNReal.mul_lt_top hC (hProd.trans_lt hfin))), hN.trans ?_⟩
  have hadd : eLpNorm (O + L) 4 μ ≤ eLpNorm O 4 μ + eLpNorm L 4 μ := eLpNorm_add_le (by norm_num)
  exact (mul_le_mul_right (hProd.trans (mul_le_mul_right hadd _)) _).trans_eq (by ac_rfl)

/-- On the child of the parent cutoff equation, the actual continuous
potential has its order-8/3 Hölder moment. The proof uses the supplied
admissible constant and the order-eight depth moment. -/
theorem exists_reinsertion_even_holder_readout (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) (Creg : ℝ) (hreg : Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (adjoint : Bool),
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let A ω := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    ∀ (w : OmegaReg d γ → H1Function U) (g : OmegaReg d γ → Vec d → Vec d),
    (@AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ) →
    (∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun V ∧ ContinuousOn (g ω) (closure U) ∧
      IsDivFormWeakSolutionOn (A ω) U (w ω) (g ω)) →
    let O (ω : OmegaReg d γ) := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (w ω).toFun
    let L (ω : OmegaReg d γ) := ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g ω)
    MemLp O 4 μ → MemLp L 4 μ →
    let H (ω : OmegaReg d γ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (w ω).toFun
    MemLp H (ENNReal.ofReal (8 / 3)) μ ∧ eLpNorm H (ENNReal.ofReal (8 / 3)) μ ≤ ENNReal.ofReal C * (eLpNorm O 4 μ + eLpNorm L 4 μ) := by
  obtain ⟨g₁, C₁, hg₁, h32, hβ₁, hC₁, HH⟩ :=
    exists_reinsertion_cutoff_holder_estimate d cstar hcstar Creg hreg
  obtain ⟨g₂, C₂, hg₂, _, _, hC₂, HZ⟩ :=
    exists_reinsertion_cutoff_depth_moment d cstar hcstar Creg hreg
  let g₃ : ℝ := (4 * 8) ^ (-(2 : ℤ))
  have hg₃ : 0 < g₃ := by dsimp only [g₃]; positivity
  let γ₀ := min g₁ (min g₂ g₃)
  refine ⟨C₁ * C₂, γ₀, mul_nonneg hC₁.le hC₂.le, lt_min hg₁ (lt_min hg₂ hg₃),
    (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ P hP ν m z adjoint U V μ T σ β A w g hwm hW O L hO hL H
  have hg₁' : γ ≤ g₁ := hγ.trans (min_le_left _ _)
  have hg₂' : γ ≤ g₂ := (hγ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hg₃' : γ ≤ g₃ := (hγ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hCreg := hreg.choose_spec.choose_spec.choose_spec.2.2.1
  have hβ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₁') (zero_le_one.trans hCreg)).trans hβ₁
  have hα : 0 < 1 - β := by linarith
  let Z₀ (ω : ShellSequence d) := ENNReal.ofReal ((3 : ℝ) ^
    (β * ((skewPerturbationDepth hP ν Creg m (ShellField.translateSequence z ω)).toNat : ℝ)))
  let Z (ω : OmegaReg d γ) := Z₀ (T ω).1
  obtain ⟨hZ₀, hZ₀n⟩ := HZ γ hg hg₂' P hP m ν z 8 (by norm_num) hg₃'
  rw [ENNReal.ofReal_ofNat] at hZ₀ hZ₀n
  have hpres := reinsertion_regular_orientation_preserving P hP adjoint
  have hZ : MemLp Z 8 μ := hZ₀.comp_measurePreserving hpres
  have hZn : eLpNorm Z 8 μ ≤ ENNReal.ofReal C₂ :=
    (eLpNorm_comp_measurePreserving hZ₀.aestronglyMeasurable hpres).trans_le hZ₀n
  have hUH := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))
  have hVH := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  let : IsFiniteMeasure (volumeMeasureOn U) := hUH.isFiniteMeasure_restrict_volume
  have hVU : V ⊆ U := by
    change openCube z ((3 : ℝ) ^ (m + 1)) ⊆ openCube z ((3 : ℝ) ^ (m + 2))
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hHm : AEMeasurable H μ :=
    aemeasurable_const.mul (SpontaneousStochasticity.Blocksetup.blocksetup_holder_aemeasurable hVU hVH.isOpen
      hα.le hwm (hW.mono fun _ hw => hw.1))
  have hO0 : ∀ ω, 0 ≤ O ω :=
    fun _ => mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  obtain ⟨hOp, hOn⟩ := reinsertion_ofReal_moment hO (Filter.Eventually.of_forall hO0)
  have hLfin := reinsertion_readout_ae_finite (by norm_num) (by norm_num) hL
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hLconst : 0 < σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) := by positivity
  have hHpt : ∀ᵐ ω ∂μ, H ω ≤ ENNReal.ofReal C₁ * Z ω * (ENNReal.ofReal (O ω) + L ω) := by
    filter_upwards [hW, hLfin, hpres.quasiMeasurePreserving.ae (HH γ hg hg₁' P hP m ν z)]
      with ω ⟨hwc, hgc, hWω⟩ hfin hop
    have hgC : ContinuousOn (HilbertVec.ofVec ∘ g ω) (closure U) :=
      (HilbertVec.ofVecL d).continuous.comp_continuousOn hgc
    have hGfin : Pairing.pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ g ω) < ∞ := by
      rw [reinsertion_holder_closure_eq hgC]
      by_contra! htop
      have hh := top_unique htop
      change ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g ω) < ∞ at hfin
      rw [hh, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hLconst)] at hfin
      exact (lt_irrefl ∞) hfin
    have haq (x : Vec d) : A ω x = ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ (T ω).1 x := by
      rw [show A ω x = _ from rfl, coefficientCutoff_apply, ← Blocks.retainedShellSum_eq_abk_cutoff hg]
    have hsol : IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) +
        (if true then (1 : ℝ) else -1) • Blocks.retainedShellSum m ∅ ∅ (T ω).1 x) U (w ω) (g ω) := by
      rw [funext haq] at hWω
      simpa only [ite_true, one_smul] using hWω
    obtain ⟨v, hve, hbound⟩ := hop true (g ω) (w ω) hgc hGfin hsol
    have hBn : ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn V (1 - β) v ≤
        ENNReal.ofReal C₁ * Z ω * (ENNReal.ofReal (O ω) + L ω) := by
      change ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn V (1 - β) v ≤
        ENNReal.ofReal (C₁ * (3 : ℝ) ^
          (β * ((skewPerturbationDepth hP ν Creg m
            (ShellField.translateSequence z (T ω).1)).toNat : ℝ))) *
        (ENNReal.ofReal (O ω) + L ω) at hbound
      rw [ENNReal.ofReal_mul hC₁.le] at hbound
      exact hbound
    have hfin' : Pairing.pairingHolderSeminormOn V (1 - β) v < ∞ := by
      have hr : ENNReal.ofReal C₁ * Z ω * (ENNReal.ofReal (O ω) + L ω) < ∞ :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hfin⟩)
      have Hn := hBn.trans_lt hr
      by_contra! htop
      rw [top_unique htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))] at Hn
      exact (lt_irrefl ∞) Hn
    have hvC := SpontaneousStochasticity.Blocksetup.blocksetup_continuousOn_of_holder hα hfin'
    have hEq := Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn hVH.isOpen hve hvC hwc
    change ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (w ω).toFun ≤ _
    rw [← reinsertion_holder_congr hEq]
    exact hBn
  obtain ⟨hHp, hHn⟩ := reinsertion_even_holder_moment Z (fun ω => ENNReal.ofReal (O ω)) L H
    (ENNReal.ofReal C₁) ENNReal.ofReal_lt_top hZ hOp hL hHm hHpt
  refine ⟨hHp, hHn.trans ?_⟩
  rw [hOn, ENNReal.ofReal_mul hC₁.le]
  exact mul_le_mul_left (mul_le_mul_right hZn _) _

end SpontaneousStochasticity.Reinsert
