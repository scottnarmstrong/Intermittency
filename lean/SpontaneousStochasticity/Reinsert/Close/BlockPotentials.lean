module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Reinsert.Close.BlockHolderCover
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments

/-! # The common local realization of the three block potentials -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Blocks Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support Grad
open scoped ENNReal

/-- Select the neutral, restored or reflected retained shell sum of the
block. The second Boolean value selects the reflected lower increment. -/
@[expose] noncomputable def reinsertionBlockSkew {d : ℕ} (m h h₀ : ℤ)
    (sign : Option Bool) (ω : ShellSequence d) (x : Vec d) : Mat d :=
  retainedShellSum (m + h) (if sign.isNone then Finset.Ioc m (m + h₀) else ∅)
    (if sign = some true then Finset.Ioc m (m + h₀) else ∅) ω x

private theorem reinsertion_block_skew_mem {d : ℕ} (m h h₀ : ℤ) (sign : Option Bool) :
    reinsertionBlockSkew (d := d) m h h₀ sign ∈ Energy.blockSkewChoices d m h h₀ := by
  simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases sign with _ | (_ | _)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- On the regular event, the three cutoff coefficients agree with their
retained-shell stationary models. -/
theorem reinsertion_physical_block_coefficients {d : ℕ} {γ : ℝ} (hg : 0 < γ)
    (ν : ℝ) (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h) (ω : OmegaReg d γ) (sign : Option Bool) :
    (match sign with
      | none => neutralBlockCoefficient hg ν m h h₀ ω
      | some false => positiveBlockCoefficient hg ν m h h₀ ω
      | some true => negativeBlockCoefficient hg ν m h h₀ ω) =
      fun x => ν • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω.1 x := by
  funext x
  rcases sign with _ | (_ | _)
  · exact neutralBlockCoefficient_eq_retained hg ν m h h₀ h₀n h₀h ω x
  · change positiveBlockCoefficient hg ν m h h₀ ω x = _
    rw [positiveBlockCoefficient_eq_cutoff hg ν m h h₀ h₀n h₀h ω x, coefficientCutoff_apply,
      ← retainedShellSum_eq_abk_cutoff hg ω (m + h) x]
    rfl
  · exact negativeBlockCoefficient_eq_retained hg ν m h h₀ h₀n h₀h ω x

/-- For either orientation, the three block potentials have a common
regular-sample realization on the enlarged observation cube. Each
realization retains its stationary gradient and weak harmonic equation. -/
theorem exists_reinsertion_regular_block_potentials (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 ∧ 8 * γ₀ ≤ 1 / 128 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := blockWidth c1 γ
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), m + 1 ≤ j → j ≤ m + 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ sign, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω 0) e (F sign)) →
    ∀ adjoint : Bool,
    let U := openCube z ((3 : ℝ) ^ j)
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    ∃ u : Option Bool → OmegaReg d γ → H1Function U,
      (∀ᵐ ω ∂μ, ∀ sign, Energy.isBlockPotentialOn e (F sign) (T ω).1 (u sign ω) ∧
        ContinuousOn (u sign ω).toFun U ∧
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) +
          reinsertionBlockSkew m h h₀ sign (T ω).1 x) U (u sign ω) 0) ∧
      ∀ sign,
        (@AEMeasurable _ _ (borel _) _ (fun ω => (u sign ω).toScalarL2) μ) ∧
        let N := fun ω => ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (u sign ω).toFun
        MemLp N 24 μ ∧ eLpNorm N 24 μ ≤ ENNReal.ofReal C := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C, γ₀, hC, hγ₀, h32, hα, h8, H⟩ :=
    exists_reinsertion_block_holder_cover d cstar hd hcstar Creg hreg K1 cH henergy
  refine ⟨C, γ₀, hC, hγ₀, h32, hα, h8, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h β e z he j hmj hj F hF adjoint U μ T
  have Hsign (sign : Option Bool) :=
    H γ hγ hr P hP ν m c1 h₀ hb (reinsertionBlockSkew m h h₀ sign)
      (reinsertion_block_skew_mem m h h₀ sign) false e z he j hmj hj (F sign) (hF sign)
  choose u hu using Hsign
  have hmap := reinsertion_regular_orientation_preserving P hP adjoint
  let v (sign : Option Bool) (ω : OmegaReg d γ) := u sign (T ω).1
  refine ⟨v, ?_, ?_⟩
  · refine ae_all_iff.2 fun sign => ?_
    exact hmap.quasiMeasurePreserving.ae (hu sign).2.1
  · intro sign
    let N (ω : OmegaReg d γ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn U (1 - β) (v sign ω).toFun
    have hm := (hu sign).1.comp_quasiMeasurePreserving hmap.quasiMeasurePreserving
    have hN := (hu sign).2.2.1
    have hnorm : eLpNorm N 24 μ =
        eLpNorm (fun ω => ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (u sign ω).toFun) 24 P.toMeasure :=
      eLpNorm_comp_measurePreserving hN.aestronglyMeasurable hmap
    exact ⟨hm, hN.comp_measurePreserving hmap, hnorm.le.trans (hu sign).2.2.2⟩

end SpontaneousStochasticity.Reinsert
