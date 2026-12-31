module

public import SpontaneousStochasticity.Omit.LocalForcedHolder
public import SpontaneousStochasticity.Omit.LocalForcedPairing
import SpontaneousStochasticity.Omit.PatchExpectation
import SpontaneousStochasticity.Omit.LocalLoadRestriction
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Dirmean.LocalPairing

/-! # The expected contribution of a single forced pairing patch -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing PairingScaling
open Interfaces.Compare Interfaces.Energy Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Local Hölder regularity converts an order-two small energy and
load bound into a small expected signed pairing at a cutoff center.
The local Sobolev representatives can be chosen separately on each
sample because the scalar pairing has a given measurable realization. -/
theorem exists_omission_loaded_patch_bound (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let β := Creg * Real.sqrt γ
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let _V := openCube z ((3 : ℝ) ^ (m + 1))
        let Q := openCube z ((3 : ℝ) ^ m)
        let A := fun ω x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
        ∀ (adjoint : Bool) (φ : Vec d → ℝ) (Bφ B : ℝ), 0 ≤ Bφ → 0 ≤ B →
          ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
          pairingTestSize m φ ≤ ENNReal.ofReal Bφ →
        ∀ (f E Y : ShellSequence d → ℝ),
          AEStronglyMeasurable f P.toMeasure → MemLp E 2 P.toMeasure →
          AEStronglyMeasurable Y P.toMeasure → eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B →
          (∀ᵐ ω ∂P.toMeasure, ∃ (u v : H1Function U) (F G : Vec d → Vec d),
            IsDivFormWeakSolutionOn (fun x => comparisonOrient adjoint (A ω x)) U u F ∧
            IsDivFormWeakSolutionOn (fun x => comparisonOrient (!adjoint) (A ω x)) U v G ∧
            ContinuousOn F (closure U) ∧ ContinuousOn G (closure U) ∧
            pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ F) < ⊤ ∧
            pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ G) < ⊤ ∧
            ENNReal.ofReal (blockNormalizedEnergy ν σ U u.grad) +
              ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal |E ω| ∧
            ENNReal.ofReal (blockNormalizedEnergy ν σ U v.grad) +
              ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ G) ≤ ENNReal.ofReal |Y ω| ∧
            f ω = ν.1 * volumeAverage Q (fun x => φ x * vecDot (u.grad x) (v.grad x))) →
          Integrable f P.toMeasure ∧
            ENNReal.ofReal |∫ ω, f ω ∂P.toMeasure| ≤ ENNReal.ofReal (C * Bφ * σ * B) *
              localPairingFourthMoment hP Creg m ν * eLpNorm E 2 P.toMeasure := by
  obtain ⟨γ₀, M, hγ₀, hγ₀', hβlim, hM, Hlocal⟩ :=
    exists_omission_local_forced_holder d cstar hcstar Creg hreg
  let C := M ^ (1 / 16 : ℝ) * M ^ (1 / 16 : ℝ)
  refine ⟨γ₀, C, hγ₀, hγ₀', by dsimp [C]; positivity, ?_⟩
  intro γ hγ hsmall P hP ν m z σ β U V Q A adjoint φ Bφ B hBφ hB hs hc ht htB f E Y hfm hE hYm hY hlocal
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  have hβ₀ : 0 ≤ β := mul_nonneg hCreg (Real.sqrt_nonneg _)
  have hβ : β < 1 / 2 :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hCreg).trans hβlim).trans_lt (by norm_num)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨R, hR, hRn, hRH⟩ := Hlocal γ hγ hsmall P hP ν m z
  have hregular : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  have htest := htB.trans_lt ENNReal.ofReal_lt_top
  have hVU : V ⊆ U := Dirmean.dirichlet_openCube_mono z (by omega)
  have hpoint : ∀ᵐ ω ∂P.toMeasure, ENNReal.ofReal |f ω| ≤ ENNReal.ofReal (Bφ * σ) *
      (localPairingRandomScore hP Creg m ν z ω * R ω * (R ω * ENNReal.ofReal |Y ω|) * ENNReal.ofReal |E ω|) := by
    filter_upwards [hlocal, hregular, hRH] with ω ⟨u, v, F, G, hu, hv, hF, hG, hFn, hGn, hEω, hYω, hω⟩ hregω hωR
    obtain ⟨a, ha, haN⟩ := hωR.2 adjoint u F hF hFn hu
    obtain ⟨b, hb, hbN⟩ := hωR.2 (!adjoint) v G hG hGn hv
    have haN' := haN.trans (mul_le_mul' le_rfl hEω)
    have hbN' := hbN.trans (mul_le_mul' le_rfl hYω)
    have haF := haN'.trans_lt (ENNReal.mul_lt_top hωR.1 ENNReal.ofReal_lt_top)
    have hbF := hbN'.trans_lt (ENNReal.mul_lt_top hωR.1 ENNReal.ofReal_lt_top)
    have H := omission_abs_local_loaded_pairing hP Creg hβ₀ hβ ν m z ⟨ω, hregω⟩ adjoint u v F G hu hv
      (hF.mono (closure_mono hVU)) (hG.mono (closure_mono hVU)) φ a b hs hc ht htest ha hb haF hbF
    rw [hω, volumeAverage, ← mul_assoc]
    refine H.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' htB le_rfl) haN') hbN')
      le_rfl).trans_eq ?_)
    rw [ENNReal.ofReal_mul hBφ]
    dsimp only [σ]
    ac_rfl
  obtain ⟨hi, hI⟩ := omission_patch_expectation hP Creg hβ₀ hβ m ν z hfm hE hYm
    hR.aemeasurable (mul_nonneg hBφ hσ.le) hM.le hRn hY hpoint
  refine ⟨hi, hI.trans_eq ?_⟩
  rw [show Bφ * σ * M ^ (1 / 16 : ℝ) * (M ^ (1 / 16 : ℝ) * B) = C * Bφ * σ * B by
    dsimp only [C]
    ring]

end SpontaneousStochasticity.Omit
