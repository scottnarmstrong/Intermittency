module

public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
public import SpontaneousStochasticity.Reinsert.Close.CenteredLoadVersion
import SpontaneousStochasticity.Reinsert.Pair.InteriorEvenLoads
import SpontaneousStochasticity.Reinsert.Pair.PairNormReadout
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Reinsert.Close.SignedShellMoments
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Reinsert.Close.HolderCoverMoment
import SpontaneousStochasticity.Reinsert.CenteredLoadMoments
import SpontaneousStochasticity.Blocksetup.ForcingHolder
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Perturb.SkewDivergence
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.SkewTransfer

/-! # The pair norm of the neutral block potential -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_neutral_cutoff_equation {d : ℕ} {γ : ℝ} (hg : 0 < γ)
    (ω : OmegaReg d γ) (ν : ℝ) (m h h₀ : ℤ)
    (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h) {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v : H1Function U)
    (hv : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) +
      reinsertionBlockSkew m h h₀ none ω.1 x) U v 0) :
    let a : CoeffField d := fun x => coefficientCutoff ν m (cutoffSampleOfOmegaReg hg ω) x
    let B : CoeffField d := finiteShellIncrement ω.1 (m + h₀) (m + h)
    IsDivFormWeakSolutionOn a U v (reinsertionCenteredLoad U B v.toFun) := by
  intro a B
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have ha (i j : Fin d) : Continuous (fun x => a x i j) := by
    simp only [a, coefficientCutoff_apply, Matrix.add_apply]
    exact continuous_const.add (continuous_cutoff_entry m (cutoffSampleOfOmegaReg hg ω) i j)
  have haInf (i j : Fin d) : MemLpOn U ∞ (fun x => a x i j) := by
    obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
      (ha i j).continuousOn
    exact MemLp.of_bound (ha i j).aestronglyMeasurable C
      ((ae_restrict_mem hU.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))
  have hB (i j : Fin d) : ContDiff ℝ 1 (fun x => B x i j) :=
    ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin d → ℝ) i).comp
      (reinsertion_finite_band_contDiff ω.1 (m + h₀) (m + h)))).of_le (by norm_num)
  let W (i j : Fin d) : W1pFunction U ∞ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU (hB i j)
  have hW (x : Vec d) : (show Mat d from fun i j => W i j x) = B x := by
    funext i j
    rfl
  have hs : ∀ᵐ x ∂volume.restrict U,
      matTranspose (fun i j => W i j x) = -(show Mat d from fun i j => W i j x) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [hW]
    exact finiteShellIncrement_skew ω.1 (m + h₀) (m + h) x
  have h' (x : Vec d) : ν • (1 : Mat d) + reinsertionBlockSkew m h h₀ none ω.1 x =
      a x + B x := by
    have H := (reinsertion_coeff_splits hg ν m h h₀ hh₀ h₀h ω x false).1
    rw [show a x = coefficientCutoff ν m (cutoffSampleOfOmegaReg hg ω) x from rfl,
      coefficientCutoff_apply, ← Blocks.retainedShellSum_eq_abk_cutoff hg]
    exact H
  simp_rw [h'] at hv
  have hzero : MemVectorL2 U (0 : Vec d → Vec d) := MemLp.zero
  have H := Perturb.perturb_skew_divergence hU.isOpen hU.isBoundedDomain.isBounded W hs
    (volumeAverage U v.toFun) v a 0 haInf hzero
  simp only [hW, Pi.zero_apply, zero_add] at H
  exact H.mp hv

/-- The neutral forward or adjoint potential on the test window has a
centered upper-band load, and its pair norm is bounded in (L^{8/3}). -/
theorem exists_reinsertion_neutral_pair_norm (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let a (ω : OmegaReg d γ) := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    let b (ω : OmegaReg d γ) : CoeffField d := finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    ∃ u : OmegaReg d γ → H1Function V,
      let G (ω : OmegaReg d γ) := reinsertionCenteredLoad V (b ω) (u ω).toFun
      let N (ω : OmegaReg d γ) := Pairing.holderPairNorm m β σ V (u ω).toFun (G ω)
      (∀ᵐ ω ∂μ, Energy.isBlockPotentialOn e (F none) (T ω).1 (u ω) ∧
        ContinuousOn (u ω).toFun (closure V) ∧ ContinuousOn (G ω) (closure V) ∧
        IsDivFormWeakSolutionOn (a ω) V (u ω) (G ω)) ∧
      MemLp N (ENNReal.ofReal (8 / 3)) μ ∧ eLpNorm N (ENNReal.ofReal (8 / 3)) μ ≤ ENNReal.ofReal C := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Cp, g₁, hCp, hg₁, h32, _, _, HP⟩ :=
    exists_reinsertion_regular_block_potentials d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HS⟩ :=
    reinsertion_signed_shell_moments d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cs, hCs, HS⟩ := HS 24 (by norm_num)
  obtain ⟨Ca, hCa, HA⟩ := reinsertion_centered_load_moment_cond
    SpontaneousStochasticity.Blocksetup.forcingHolderStmt_cond d
  let C := Cp + Ca * Cs * Cp
  refine ⟨C, min g₁ g₂, by dsimp only [C]; positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he F hF adjoint μ T V a b
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  have hV := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  let : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
  have hsub : closure V ⊆ U := by
    change closure (openCube z ((3 : ℝ) ^ (m + 1))) ⊆ openCube z ((3 : ℝ) ^ (m + 2))
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity),
      closure_ball _ (by positivity : (3 : ℝ) ^ (m + 1) / 2 ≠ 0)]
    exact Metric.closedBall_subset_ball (div_lt_div_of_pos_right
      (zpow_lt_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hVU : V ⊆ U := subset_closure.trans hsub
  obtain ⟨u, hu, hNm⟩ := HP γ (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e z he
    (m + 2) (by omega) (by omega) F hF adjoint
  let v (ω : OmegaReg d γ) := (u none ω).restrict hV.isOpen hVU
  let G (ω : OmegaReg d γ) := reinsertionCenteredLoad V (b ω) (v ω).toFun
  have hvC : ∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun (closure V) :=
    hu.mono fun _ hw => (hw none).2.1.mono hsub
  have hvm := reinsertion_holder_restrict_measurable hVU hV.isOpen (hNm none).1
  have hβ : 0 ≤ β := mul_nonneg (zero_le_one.trans hr.2.1) (Real.sqrt_nonneg _)
  have hβ' : β ≤ 1 / 4 := le_trans (le_add_of_nonneg_right hg.le) hr.2.2.1
  have hvN := reinsertion_holder_window_moment hV.isOpen hVU 24 (1 - β) (by linarith)
    (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ)))) (u none) (hNm none).1
    (hu.mono fun _ hw => (hw none).2.1) (hNm none).2.1
  have hT := (reinsertion_regular_orientation_preserving P hP adjoint).measurable
  obtain ⟨hbw, g, hg', hG⟩ := reinsertion_centered_band_load_data m (m + 1) z β
    (Subtype.val ∘ T) hT (m + h₀) (m + h) v hvm
    (hvC.mono fun _ hw => hw.mono subset_closure) (hvN.1.mono_exponent (by norm_num))
  let H (ω : OmegaReg d γ) := forcingHolderGauge m σ V (b ω)
  let J (ω : OmegaReg d γ) := ENNReal.ofReal Ca * H ω
  obtain ⟨_, ⟨hB, hBn⟩, _⟩ :=
    HS γ c1 (hγ.trans (min_le_right _ _)) hr P hP ν m h₀ hb z (m + 1) adjoint (by omega) (by omega)
  rw [ENNReal.ofReal_ofNat] at hB hBn
  have hJm : AEMeasurable J μ := aemeasurable_const.mul hB.aemeasurable
  have hJn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 24 hJm.aestronglyMeasurable (g := H) (c := ENNReal.ofReal Ca)
    (Filter.Eventually.of_forall fun ω => by simp only [J, enorm_eq_self, le_refl])
  have hJ : MemLp J 24 μ := memLp_iff.mpr (hJn.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.eLpNorm_lt_top))
  have hσ := (effectiveDiffusivity P hP m ν).2
  have hGm := reinsertion_load_seminorm_aemeasurable m (m + 1) z σ β G g hg' hG
  obtain ⟨hLp, hLn⟩ := HA m (m + 1) (by omega) (by omega) z σ β hσ hβ hβ'
    b (fun ω => (v ω).toFun) hbw hGm hJ (hvN.1.mono_exponent (by norm_num))
  obtain ⟨hL, hL'⟩ := reinsertion_load_holder_moment_of_scaled m (m + 1) z σ β hσ G g hg' hG hLp
  have hh₀ : 0 ≤ h₀ := le_trans (by norm_num) hb.2.2.2.2.1
  have h₀h : h₀ ≤ h := by have H := hb.2.2.2.2.2; omega
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hu, hvC] with ω hh hC
    have hW := isDivFormWeakSolutionOn_restrict hV.isOpen hVU ((hh none).2.2)
    refine ⟨?_, hC, (hC.sub continuousOn_const).smul
      (reinsertion_finite_band_divergence_continuous (T ω).1 (m + h₀) (m + h)).continuousOn,
      reinsertion_neutral_cutoff_equation hg (T ω) ν.1 m h h₀ hh₀ h₀h hV (v ω) hW⟩
    exact ((hh none).1).filter_mono (ae_mono (Measure.restrict_mono_set volume hVU))
  · let p := ENNReal.ofReal (8 / 3)
    let Nv (ω : OmegaReg d γ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (v ω).toFun
    let L (ω : OmegaReg d γ) := ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ G ω)
    have hpp : p ≤ ENNReal.ofReal (24 / 5) := ENNReal.ofReal_le_ofReal (by norm_num)
    have hp₂₄ : p ≤ 24 := by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hp₁ : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hNn₀ : eLpNorm Nv 24 μ ≤ ENNReal.ofReal Cp := hvN.2.trans (hNm none).2.2
    have hB' : eLpNorm H 24 μ ≤ ENNReal.ofReal Cs := by
      have hh : (3 : ℝ) ^ (-h₀) ≤ 1 := by
        rw [← zpow_zero (3 : ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hs : Real.sqrt γ ≤ 1 :=
        Real.sqrt_le_one.mpr (hγ.trans ((min_le_left _ _).trans (h32.trans (by norm_num))))
      exact hBn.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_of_le_one_right (by positivity) hh).trans (mul_le_of_le_one_right hCs.le hs)))
    have hLn' : eLpNorm L p μ ≤ ENNReal.ofReal (Ca * Cs * Cp) :=
      (eLpNorm_le_eLpNorm_of_exponent_le hpp).trans (hL'.trans (hLn.trans
        ((mul_le_mul' (hJn.trans (mul_le_mul_right hB' _))
          ((eLpNorm_le_eLpNorm_of_exponent_le (p := 6) (q := 24) (by norm_num)).trans hNn₀)).trans_eq
            (by rw [← ENNReal.ofReal_mul hCa.le, ← ENNReal.ofReal_mul (by positivity)]))))
    change MemLp (Nv + L) p μ ∧ eLpNorm (Nv + L) p μ ≤ ENNReal.ofReal C
    refine ⟨(hvN.1.mono_exponent hp₂₄).add (hL.mono_exponent hpp),
      (eLpNorm_add_le hp₁).trans ((add_le_add
        ((eLpNorm_le_eLpNorm_of_exponent_le hp₂₄).trans hNn₀) hLn').trans_eq ?_)⟩
    rw [← ENNReal.ofReal_add hCp.le (by positivity)]

end SpontaneousStochasticity.Reinsert
