module

public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Dirmean.PairingMoment
import SpontaneousStochasticity.Dirmean.HolderMoment
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Expected pairing of a corrector error with a bounded local solution -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Pairing PairingScaling
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- A local mixed pairing is integrable and its expectation is controlled
by the L² moment of the small factor's normalized energy. -/
theorem dirichlet_patch_error {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (z : Vec d) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let Q := openCube z ((3 : ℝ) ^ m)
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let A := fun ω x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
    ∀ (adjoint : Bool) (u v : ShellSequence d → H1Function U)
      (φ : Vec d → ℝ) (Ctest B C : ℝ), 0 ≤ Ctest → 0 ≤ B → 0 ≤ C →
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      pairingTestSize m φ ≤ ENNReal.ofReal Ctest →
      let f := fun ω => ν.1 * volumeAverage Q (fun x => φ x * vecDot ((u ω).grad x) ((v ω).grad x))
      let D := fun ω => Interfaces.Energy.blockNormalizedEnergy ν s U (u ω).grad
      let L := (∫⁻ ω, (ENNReal.ofReal |D ω|) ^ (2 : ℝ) ∂P.toMeasure) ^ (1 / 2 : ℝ)
      AEStronglyMeasurable f P.toMeasure → AEMeasurable D P.toMeasure → L < ⊤ →
      ∀ (R : ShellSequence d → ℝ≥0∞) (Y : ShellSequence d → ℝ),
        AEMeasurable R P.toMeasure → AEStronglyMeasurable Y P.toMeasure →
        (∫⁻ ω, R ω ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal C →
        eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B →
        (∀ᵐ ω ∂P.toMeasure,
          IsDivFormWeakSolutionOn (fun x => Interfaces.Compare.comparisonOrient adjoint (A ω x)) U (u ω) 0 ∧
          IsDivFormWeakSolutionOn (fun x => Interfaces.Compare.comparisonOrient (!adjoint) (A ω x)) U (v ω) 0 ∧
          ∃ a b : Vec d → ℝ, a =ᵐ[volumeMeasureOn V] (u ω).toFun ∧
            b =ᵐ[volumeMeasureOn V] (v ω).toFun ∧
            holderPairNorm m β s V a 0 ≤ R ω * ENNReal.ofReal |D ω| ∧
            holderPairNorm m β s V b 0 ≤ R ω * ENNReal.ofReal |Y ω|) →
        Integrable f P.toMeasure ∧
          ENNReal.ofReal |(∫ ω, f ω ∂P.toMeasure)| ≤
            (ENNReal.ofReal (Ctest * s * C ^ (1 / 16 : ℝ) * (C ^ (1 / 16 : ℝ) * B)) *
              localPairingFourthMoment hP Creg m ν) * L := by
  intro U V Q s β A adjoint u v φ Ctest B C ht₀ hB hC hs hc ht htB f D L hfm hDm hL
    R Y hRm hYm hR hY hlocal
  let S := localPairingRandomScore hP Creg m ν z
  let N := fun ω => R ω * ENNReal.ofReal |Y ω|
  let E := fun ω => ENNReal.ofReal |D ω|
  have hSm : AEMeasurable S P.toMeasure :=
    ((measurable_localPairingRandomScore hP Creg hβ₀ hβ m ν z).mono
      (Shell.restrictionSigma_le_ambient (Set.Iic m) V) le_rfl).aemeasurable
  have hNm : AEMeasurable N P.toMeasure :=
    hRm.mul (ENNReal.measurable_ofReal.comp_aemeasurable (hYm.norm.aemeasurable))
  have hEm : AEMeasurable E P.toMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable hDm.abs
  have hγ : 0 < γ := by obtain ⟨h, _, _, _, _, _⟩ := hP; exact h.gamma_pos
  have hregular : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  have htest := htB.trans_lt ENNReal.ofReal_lt_top
  have he : ∀ᵐ ω ∂P.toMeasure, ENNReal.ofReal |f ω| ≤
      ENNReal.ofReal (Ctest * s) * (S ω * R ω * N ω * E ω) := by
    filter_upwards [hlocal, hregular, ae_dirichlet_holder_prefactor_lt_top hRm hR]
      with ω ⟨hu, hv, a, b, ha, hb, ha', hb'⟩ hω hRω
    have haN := ha'.trans_lt (ENNReal.mul_lt_top hRω ENNReal.ofReal_lt_top)
    have hbN := hb'.trans_lt (ENNReal.mul_lt_top hRω ENNReal.ofReal_lt_top)
    have hpair : ENNReal.ofReal |f ω| ≤ pairingTestSize m φ * ENNReal.ofReal s *
        holderPairNorm m β s V a 0 * holderPairNorm m β s V b 0 * S ω := by
      cases adjoint
      · simpa only [f, volumeAverage, mul_assoc] using
          dirichlet_abs_local_pairing_le hP Creg hβ₀ hβ ν m z ⟨ω, hω⟩ _ _ hu hv φ a b hs hc ht htest ha hb haN hbN
      · calc
          _ ≤ pairingTestSize m φ * ENNReal.ofReal s * holderPairNorm m β s V b 0 *
              holderPairNorm m β s V a 0 * S ω := by
            simpa only [f, volumeAverage, mul_assoc, vecDot_comm ((u ω).grad _)] using
              dirichlet_abs_local_pairing_le hP Creg hβ₀ hβ ν m z ⟨ω, hω⟩ _ _ hv hu φ b a hs hc ht htest hb ha hbN haN
          _ = _ := by ac_rfl
    refine hpair.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' htB le_rfl) ha') hb') le_rfl).trans_eq ?_)
    rw [ENNReal.ofReal_mul ht₀]
    change _ = _ * _ * (S ω * R ω * (R ω * ENNReal.ofReal |Y ω|) * ENNReal.ofReal |D ω|)
    ac_rfl
  have hS : (∫⁻ ω, S ω ^ (4 : ℝ) ∂P.toMeasure) ^ (1 / 4 : ℝ) =
      localPairingFourthMoment hP Creg m ν := by
    simpa only [ENNReal.rpow_ofNat] using
      localPairingRandomScore_fourthMoment_eq hP Creg m ν z
  have hN : (∫⁻ ω, N ω ^ (16 / 3 : ℝ) ∂P.toMeasure) ^ (3 / 16 : ℝ) ≤
      ENNReal.ofReal (C ^ (1 / 16 : ℝ) * B) := by
    have hh : eLpNorm (fun ω => |Y ω|) 8 P.toMeasure ≤ ENNReal.ofReal B := by
      simpa only [Real.norm_eq_abs] using ((eLpNorm_norm Y hYm).trans_le hY)
    exact dirichlet_holder_moment_of_product hC hRm hYm.norm hR hh (Filter.Eventually.of_forall fun _ => le_rfl)
  have hR' : (∫⁻ ω, R ω ^ (16 : ℝ) ∂P.toMeasure) ^ (1 / 16 : ℝ) ≤
      ENNReal.ofReal (C ^ (1 / 16 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]
    exact ENNReal.rpow_le_rpow ((le_of_eq (lintegral_congr fun ω =>
      ENNReal.rpow_natCast (R ω) 16)).trans hR) (by norm_num)
  have hRt := hR'.trans_lt ENNReal.ofReal_lt_top
  have hNt := hN.trans_lt ENNReal.ofReal_lt_top
  have hSt := localPairingFourthMoment_lt_top hP Creg hβ₀ hβ m ν
  obtain ⟨hi, hI⟩ := dirichlet_pairing_error_moment hfm hSm hRm hNm hEm he (by
    rw [hS]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hSt hRt) hNt) hL))
  rw [hS] at hI
  refine ⟨hi, hI.trans ((mul_le_mul' le_rfl
    (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hR') hN) (le_refl L))).trans_eq ?_)⟩
  have hpos : 0 ≤ Ctest * s := mul_nonneg ht₀ (effectiveDiffusivity P hP m ν).2.le
  rw [ENNReal.ofReal_mul (mul_nonneg hpos (by positivity)), ENNReal.ofReal_mul hpos]
  ac_rfl

end SpontaneousStochasticity.Dirmean
