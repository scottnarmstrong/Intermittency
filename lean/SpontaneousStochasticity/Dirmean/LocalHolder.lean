module

public import SpontaneousStochasticity.Interfaces.Holderlocal
public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Dirmean.HolderMoment
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Holderlocal.InterfaceProof
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.FieldSolutionMap

/-! # Local Hölder control of zero-load solutions in both orientations -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Interfaces.Holderlocal
open scoped ENNReal

private theorem dirichlet_holder_coefficient {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (ω : OmegaReg d γ)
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

private theorem dirichlet_holder_energy_identity {d : ℕ} {U : Set (Vec d)} {ν s : ℝ}
    (hν : 0 ≤ ν) (f : H1Function U) :
    (Real.sqrt s)⁻¹ * Real.sqrt ν *
      normalizedL2On U (fun x => Real.sqrt (vecNormSq (f.grad x))) =
      Interfaces.Energy.blockNormalizedEnergy ν s U f.grad := by
  have he (y : Vec d) : Real.sqrt (vecNormSq y) = ‖HilbertVec.ofVec y‖ := by
    rw [vecNormSq, ← HilbertVec.norm_sq_eq_vecDot, Real.sqrt_sq (norm_nonneg _)]
  dsimp only [Interfaces.Common.blockNormalizedEnergy]
  rw [Real.sqrt_div hν, div_eq_mul_inv, mul_comm (Real.sqrt s)⁻¹]
  simp only [he]

private theorem dirichlet_zero_holder_seminorm {d : ℕ} (U : Set (Vec d)) (β : ℝ) :
    Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
  simp only [Pairing.pairingHolderSeminormOn, Function.comp_apply, Pi.zero_apply, sub_self,
    norm_zero, zero_div, ENNReal.ofReal_zero]
  change (⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y, (⊥ : ℝ≥0∞)) = ⊥
  simp only [iSup_bot]

/-- At each center there is one measurable order-16 prefactor for the
local Hölder estimates for all harmonic functions and both orientations. -/
theorem exists_dirichlet_local_holder_prefactor (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) (Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        let β := Creg * Real.sqrt γ
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let V := openCube z ((3 : ℝ) ^ (m + 1))
        ∃ R : ShellSequence d → ℝ≥0∞, Measurable R ∧
          (∫⁻ ω, (R ω) ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂P.toMeasure, R ω < ⊤ ∧
            ∀ (adjoint : Bool) (f : H1Function U),
              IsDivFormWeakSolutionOn (fun x => Interfaces.Compare.comparisonOrient adjoint
                (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x)) U f 0 →
              ∃ v : Vec d → ℝ, v =ᵐ[volumeMeasureOn V] f.toFun ∧
                Pairing.holderPairNorm m β s V v 0 ≤
                  R ω * ENNReal.ofReal (Interfaces.Energy.blockNormalizedEnergy ν s U f.grad) := by
  obtain ⟨γ₀, Cp, C, hγ₀, hγ₀', hβ, _, hC, HH⟩ :=
    Holderlocal.localHolderBoundStmt_holds d cstar hcstar Creg hreg
  refine ⟨γ₀, C, hγ₀, hγ₀', hβ, hC, ?_⟩
  intro γ hγ hsmall P hP ν m z s β U V
  obtain ⟨hmR, _, hRR, _, hlocal⟩ := HH γ hγ hsmall P hP ν m z
  let Z := localHolderDepthFactor hP ν Creg m z
  let L := fun ω => localHolderEllipticity hP ν m z ω (1 / 4) (.finite 2)
  let R := fun ω => (localHolderPrefactors Cp (L ω) (Z ω)).1
  let Rt := fun ω => (localHolderPrefactors Cp (L ω) (Z ω)).2
  have hRm : Measurable R := hmR.mono (Shell.restrictionSigma_le_ambient (Set.Iic m) U) le_rfl
  have hRn : (∫⁻ ω, (R ω) ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal C :=
    (lintegral_mono fun ω => pow_le_pow_left' (le_add_of_nonneg_right (zero_le : 0 ≤ Rt ω)) 16).trans hRR
  have hregular : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  refine ⟨R, hRm, hRn, ?_⟩
  filter_upwards [hlocal, hregular, ae_dirichlet_holder_prefactor_lt_top hRm.aemeasurable hRn]
    with ω hlocal hregω hRω
  refine ⟨hRω, ?_⟩
  intro adjoint f hf
  let : CompactSpace (closure U) :=
    isCompact_iff_compactSpace.mp (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  have hfw : IsDivFormWeakSolutionOn (fun x => if !adjoint then
      CoarseObservables.localCutoffCoeff U ω m ν x else
      (CoarseObservables.localCutoffCoeff U ω m ν x).transpose) U f 0 :=
    Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff
      (Resolvent.killed_openCube_domain z _).isOpen.measurableSet
      (fun x hx => (dirichlet_holder_coefficient hγ ⟨ω, hregω⟩ U m ν adjoint x hx).symm) hf
  obtain ⟨v, hve, hbound⟩ := hlocal (!adjoint) 0 f (by simpa only [Pi.zero_def] using continuousOn_const)
    (dirichlet_zero_holder_seminorm (closure U) β ▸ ENNReal.zero_lt_top) hfw
  exact ⟨v, hve, by
    simpa only [dirichlet_zero_holder_seminorm, mul_zero, add_zero,
      dirichlet_holder_energy_identity ν.2.le] using hbound⟩

end SpontaneousStochasticity.Dirmean
