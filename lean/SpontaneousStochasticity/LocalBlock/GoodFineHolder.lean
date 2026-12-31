module

public import SpontaneousStochasticity.Interfaces.Holderlocal
public import SpontaneousStochasticity.Holderlocal.TileDepth
public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
import SpontaneousStochasticity.LocalBlock.FineRepresentative
import SpontaneousStochasticity.LocalBlock.HolderClosure
import SpontaneousStochasticity.Holderlocal.InterfaceProof
import SpontaneousStochasticity.Holderlocal.InterfaceBridge
import SpontaneousStochasticity.CoarseObservables.LocalCutoff
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The pair norm on a fine window where the two lower tests hold -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Interfaces.Common Interfaces.Holderlocal Holderlocal Pairing
open scoped ENNReal

private theorem localBlock_signedLocalCoeff_eq {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (ω : OmegaReg d γ) (ν : {v : ℝ // 0 < v}) (m : ℤ)
    (U : Set (Vec d)) [CompactSpace (closure U)] (b : Bool) (x : Vec d) (hx : x ∈ U) :
    (if !b then localCutoffCoeff U ω.1 m ν x else (localCutoffCoeff U ω.1 m ν x).transpose) =
      ν.1 • (1 : Mat d) + (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x := by
  have he : localCutoffCoeff U ω.1 m ν x =
      ν.1 • (1 : Mat d) + cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x := by
    unfold localCutoffCoeff
    rw [dite_eq_left (subset_closure hx)]
    exact congrArg (fun y : Mat d => ν.1 • (1 : Mat d) + y)
      (localCutoff_eq_abk_cutoff U m (Gauge.cutoffSampleOfOmegaReg hγ ω) ⟨x, subset_closure hx⟩)
  rw [he]
  cases b
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, neg_one_smul]
    exact congrArg (fun y : Mat d => ν.1 • (1 : Mat d) + y)
      (cutoff_skew m (Gauge.cutoffSampleOfOmegaReg hγ ω) x)

/-- In a fine window where both tests pass, the pair norm is bounded by
the sum of the normalized gradient and load sizes. The almost-everywhere
statement is uniform over signed weak solutions and loads, so a finite
set of windows can share it. -/
theorem localBlock_goodFineHolder (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hcs : 0 < cstar) (hreg : isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ {γ : ℝ} (hγ : 0 < γ), γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        let s := (effectiveDiffusivity P hP m ν).1
        let β := Creg * Real.sqrt γ
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let V := openCube z ((3 : ℝ) ^ (m + 1))
        ∀ᵐ ω ∂P.toMeasure, ∀ hω : ω ∈ OmegaReg d γ,
          localHolderEllipticity hP ν m z ω (1 / 32) (.finite 1) ≤ 40 →
          holderTileDepthFactor hP ν Creg m z ω ≤ 2 →
          ∀ (b : Bool) (F : Vec d → Vec d) (w : H1Function U) (E B : ℝ), 0 ≤ E → 0 ≤ B →
            let A : CoeffField d := fun x => ν.1 • (1 : Mat d) +
              (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hω⟩) x
            IsDivFormWeakSolutionOn A U w F →
            ContinuousOn F (closure U) →
            Interfaces.Common.blockNormalizedEnergy ν.1 s U w.grad ≤ E →
            ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
            ∃ r : H1Function V, r.grad = w.grad ∧
              ContinuousOn r.toFun (closure V) ∧ IsDivFormWeakSolutionOn A V r F ∧
              holderPairNorm m β s V r.toFun F ≤ ENNReal.ofReal (C * (E + B)) := by
  obtain ⟨γ₀, Cp, C, hg₀, hg₁, hβcap, hCp, hC, HH⟩ :=
    Holderlocal.localHolderBoundStmt_holds d cstar hcs Creg hreg
  refine ⟨γ₀, 41 * C, hg₀, hg₁, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m z s β U V
  have hCreg : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact h
  have hβ : 0 < β := mul_pos (zero_lt_one.trans_le hCreg) (Real.sqrt_pos.mpr hγ)
  have hβ₁ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) (by linarith only [hCreg])).trans hβcap
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  obtain ⟨_, _, _, htest, hsol⟩ := HH γ hγ hsmall P hP ν m z
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  have hV : V ⊆ U := by
    dsimp only [V, U]
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  let hDom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  filter_upwards [hsol] with ω hw
  intro hω he hD b F w E B hE hB A hweak hF hEnergy hLoad
  have hR := htest 40 (by norm_num) ω he (by
    rw [localHolderDepthFactor_eq_holderTileDepthFactor hP ν hβ]
    exact hD)
  let L := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
  let a := ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (show 0 < s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) by positivity)).ne'
  have hL : L < ⊤ := by
    by_contra! h
    change a * L ≤ ENNReal.ofReal B at hLoad
    rw [top_unique h, ENNReal.mul_top ha] at hLoad
    exact ENNReal.ofReal_lt_top.not_ge hLoad
  have hLC := (localBlock_holderSeminorm_closure (1 - β) (by linarith only [hβ₁])
    (HilbertVec.ofVec ∘ F) ((PiLp.continuous_toLp 2 _).continuousOn.comp hF (fun _ _ => Set.mem_univ _))
    hL).trans_lt hL
  have hweak' : IsDivFormWeakSolutionOn
      (fun x => if !b then localCutoffCoeff U ω m ν x else (localCutoffCoeff U ω m ν x).transpose)
      U w F := by
    intro t
    refine (integral_congr_ae ?_).trans (hweak t)
    have hU := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))).isOpen.measurableSet
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [localBlock_signedLocalCoeff_eq hγ ⟨ω, hω⟩ ν m U b x hx]
  obtain ⟨v, hv, hn⟩ := hw (!b) F w hF hLC hweak'
  have hcoe : (Real.sqrt s)⁻¹ * Real.sqrt ν.1 = Real.sqrt (ν.1 / s) := by
    rw [Real.sqrt_div ν.2.le, div_eq_mul_inv, mul_comm]
  rw [hcoe] at hn
  change _ ≤ _ at hn
  let R := (localHolderPrefactors Cp (localHolderEllipticity hP ν m z ω (1 / 4) (.finite 2))
    (localHolderDepthFactor hP ν Creg m z ω)).1
  let Rt := (localHolderPrefactors Cp (localHolderEllipticity hP ν m z ω (1 / 4) (.finite 2))
    (localHolderDepthFactor hP ν Creg m z ω)).2
  have hnorm (x : Vec d) : Real.sqrt (vecNormSq (w.grad x)) = ‖HilbertVec.ofVec (w.grad x)‖ := by
    have eq : ‖HilbertVec.ofVec (w.grad x)‖ ^ 2 = vecNormSq (w.grad x) :=
      HilbertVec.norm_sq_eq_vecDot _
    rw [← eq, Real.sqrt_sq (norm_nonneg _)]
  simp only [hnorm] at hn
  change holderPairNorm m β s V v F ≤
    R * ENNReal.ofReal (Interfaces.Common.blockNormalizedEnergy ν.1 s U w.grad) + Rt * a * L at hn
  change R + Rt ≤ ENNReal.ofReal (C * (1 + 40)) at hR
  have heR : R ≤ ENNReal.ofReal (41 * C) := by
    refine (le_add_right le_rfl).trans (hR.trans_eq ?_)
    congr 1
    ring
  have htR : Rt ≤ ENNReal.ofReal (41 * C) := by
    refine (le_add_left le_rfl).trans (hR.trans_eq ?_)
    congr 1
    ring
  have hBound : holderPairNorm m β s V v F ≤ ENNReal.ofReal (41 * C * (E + B)) := by
    rw [mul_assoc] at hn
    refine hn.trans ((add_le_add (mul_le_mul' heR (ENNReal.ofReal_le_ofReal hEnergy))
      (mul_le_mul' htR hLoad)).trans_eq ?_)
    rw [← mul_add, ← ENNReal.ofReal_add hE hB, ← ENNReal.ofReal_mul (by positivity)]
  let wV := w.restrict hDom.isOpen hV
  obtain ⟨r, hr, hCr, hN⟩ := localBlock_fineRepresentative hDom.isOpen.measurableSet wV v hv
    m β s (by linarith only [hβ₁]) F (hBound.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨r, hr, hCr, ?_, hN.trans_le hBound⟩
  have hh := isDivFormWeakSolutionOn_restrict hDom.isOpen hV hweak
  intro t
  simpa only [hr] using hh t

end SpontaneousStochasticity.LocalBlock
