module

public import SpontaneousStochasticity.Interfaces.Holderlocal
public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Holderlocal.InterfaceProof
import SpontaneousStochasticity.Dirmean.HolderRepresentative
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Dirmean.HolderMoment
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section5.Support.FieldSolutionMap

/-! # The common local pairing norm with the physical divergence load -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing
open Interfaces.Holderlocal Interfaces.Energy Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem omission_holder_cutoff_coefficient {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (ω : OmegaReg d γ)
    (U : Set (Vec d)) [CompactSpace (closure U)] (m : ℤ) (ν : ℝ)
    (adjoint : Bool) (x : Vec d) (hx : x ∈ U) :
    (if !adjoint then CoarseObservables.localCutoffCoeff U ω.1 m ν x else
      (CoarseObservables.localCutoffCoeff U ω.1 m ν x).transpose) =
    Interfaces.Compare.comparisonOrient adjoint (ν • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x) := by
  have he : CoarseObservables.localCutoffCoeff U ω.1 m ν x =
      ν • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x := by
    have hc := CoarseObservables.localCutoff_eq_abk_cutoff U m
      (Gauge.cutoffSampleOfOmegaReg hγ ω) ⟨x, subset_closure hx⟩
    change CoarseObservables.localCutoff U m ω.1 ⟨x, subset_closure hx⟩ =
      Algsuperdiff.Section3.Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x at hc
    rw [CoarseObservables.localCutoffCoeff, dite_eq_left (subset_closure hx), hc,
      Blocks.retainedShellSum_eq_abk_cutoff hγ ω]
  rw [he]
  cases adjoint <;> rfl

private theorem omission_local_holder_energy_eq {d : ℕ} {U : Set (Vec d)} {ν s : ℝ}
    (hν : 0 ≤ ν) (f : H1Function U) :
    (Real.sqrt s)⁻¹ * Real.sqrt ν *
      normalizedL2On U (fun x => Real.sqrt (vecNormSq (f.grad x))) =
      blockNormalizedEnergy ν s U f.grad := by
  have he (y : Vec d) : Real.sqrt (vecNormSq y) = ‖HilbertVec.ofVec y‖ := by
    rw [vecNormSq, ← HilbertVec.norm_sq_eq_vecDot, Real.sqrt_sq (norm_nonneg _)]
  unfold Interfaces.Common.blockNormalizedEnergy
  rw [Real.sqrt_div hν, div_eq_mul_inv, mul_comm (Real.sqrt s)⁻¹]
  simp only [he]

/-- At each cutoff patch the same order-16 prefactor controls all loaded
solutions in both orientations. The load is measured at the cutoff scale
and the energy on the enclosing patch. -/
theorem exists_omission_local_forced_holder (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        let s : ℝ := effectiveDiffusivity P hP m ν
        let β := Creg * Real.sqrt γ
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let V := openCube z ((3 : ℝ) ^ (m + 1))
        ∃ R : ShellSequence d → ℝ≥0∞, Measurable R ∧
          (∫⁻ ω, (R ω) ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂P.toMeasure, R ω < ⊤ ∧
            ∀ (adjoint : Bool) (f : H1Function U) (F : Vec d → Vec d),
              ContinuousOn F (closure U) →
              pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ F) < ⊤ →
              IsDivFormWeakSolutionOn (fun x => Interfaces.Compare.comparisonOrient adjoint
                (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x)) U f F →
              ∃ v : Vec d → ℝ, v =ᵐ[volumeMeasureOn V] f.toFun ∧
                holderPairNorm m β s V v F ≤ R ω *
                  (ENNReal.ofReal (blockNormalizedEnergy ν s U f.grad) +
                    ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                      pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)) := by
  obtain ⟨γ₀, Cp, C, hγ₀, hγ₀', hβ, _, hC, HH⟩ :=
    Holderlocal.localHolderBoundStmt_holds d cstar hcstar Creg hreg
  refine ⟨γ₀, C, hγ₀, hγ₀', hβ, hC, ?_⟩
  intro γ hγ hsmall P hP ν m z s β U V
  obtain ⟨hmR, hmRt, hRR, _, hlocal⟩ := HH γ hγ hsmall P hP ν m z
  let Z := localHolderDepthFactor hP ν Creg m z
  let L := fun ω => localHolderEllipticity hP ν m z ω (1 / 4) (.finite 2)
  let R := fun ω => (localHolderPrefactors Cp (L ω) (Z ω)).1
  let Rt := fun ω => (localHolderPrefactors Cp (L ω) (Z ω)).2
  have hm := Shell.restrictionSigma_le_ambient (Set.Iic m) U
  have hR : Measurable (R + Rt) := (hmR.mono hm le_rfl).add (hmRt.mono hm le_rfl)
  have hregular : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  refine ⟨R + Rt, hR, hRR, ?_⟩
  filter_upwards [hlocal, hregular, Dirmean.ae_dirichlet_holder_prefactor_lt_top hR.aemeasurable hRR]
    with ω hlocal hregω hfin
  refine ⟨hfin, ?_⟩
  intro adjoint f F hFC hFN hf
  let : CompactSpace (closure U) :=
    isCompact_iff_compactSpace.mp (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  have hfw : IsDivFormWeakSolutionOn (fun x => if !adjoint then
      CoarseObservables.localCutoffCoeff U ω m ν x else
      (CoarseObservables.localCutoffCoeff U ω m ν x).transpose) U f F :=
    Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff
      (Resolvent.killed_openCube_domain z _).isOpen.measurableSet
      (fun x hx => (omission_holder_cutoff_coefficient hγ ⟨ω, hregω⟩ U m ν adjoint x hx).symm) hf
  obtain ⟨v, hve, hbound⟩ := hlocal (!adjoint) F f hFC hFN hfw
  refine ⟨v, hve, ?_⟩
  rw [omission_local_holder_energy_eq ν.2.le] at hbound
  refine hbound.trans ?_
  change _ ≤ (R ω + Rt ω) * (_ + _)
  rw [mul_add, ← mul_assoc (R ω + Rt ω)]
  exact add_le_add (mul_le_mul' (show R ω ≤ R ω + Rt ω from le_add_of_nonneg_right zero_le) le_rfl)
    (mul_le_mul' (mul_le_mul' (show Rt ω ≤ R ω + Rt ω from le_add_of_nonneg_left zero_le) le_rfl) le_rfl)

end SpontaneousStochasticity.Omit
