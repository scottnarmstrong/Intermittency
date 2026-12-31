module

public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
public import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Blocksetup.BlockEllipticityMoments
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Blocksetup.HolderMomentBounds
import SpontaneousStochasticity.Blocksetup.PotentialMeasurability
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Fixed.Membership
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The uniform order-32 oscillations on the mollification cubes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_base_grad_measurable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F : ShellGradientL2 P) :
    Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (Energy.blockGradientRealization e F ω x))) := by
  have H := measurable_shellRealization (Lp.stronglyMeasurable F).measurable
  convert (measurable_const (a := HilbertVec.ofVec e)).add H using 1
  funext p
  change HilbertVec.ofVec (e + (shellRealization F p.1 p.2).toVec) =
    HilbertVec.ofVec e + shellRealization F p.1 p.2
  exact ((HilbertVec.ofVecL d).map_add _ _).trans
    (congrArg (HilbertVec.ofVec e + ·) (HilbertVec.ofVec_toVec _))

private theorem reinsertion_base_oscillation_moment {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {Q : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn Q)]
    (l : ℤ) (u : Ω → H1Function Q)
    (hu : @Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2))
    (L D : Ω → ℝ) {C A B : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hL0 : ∀ ω, 0 ≤ L ω) (hL : eLpNorm L 32 μ ≤ ENNReal.ofReal A)
    (hD : eLpNorm D 64 μ ≤ ENNReal.ofReal B) :
    let O := fun ω => (3 : ℝ) ^ (-l) * Classical.normalizedCubeOscillation Q (u ω).toFun
    (∀ᵐ ω ∂μ, O ω ≤ C * (Real.sqrt (L ω) * D ω)) →
    MemLp O 32 μ ∧ eLpNorm O 32 μ ≤ ENNReal.ofReal (C * (Real.sqrt A * B)) := by
  intro O hb
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  let : BorelSpace (ScalarL2 Q) := ⟨rfl⟩
  have hOm : Measurable O := by
    unfold O
    simp_rw [SpontaneousStochasticity.Blocksetup.blocksetup_oscillation_eq_norm]
    exact measurable_const.mul (measurable_const.mul
      (subAverageValueCLM.continuous.norm.measurable.comp hu))
  have hB : ∀ᵐ ω ∂μ, ‖O ω‖ ≤ (C • (fun ω => Real.sqrt (L ω) * D ω)) ω := by
    filter_upwards [hb] with ω hw
    have hpos : 0 ≤ O ω := mul_nonneg (by positivity) (normalizedL2On_nonneg Q _)
    rw [Real.norm_of_nonneg hpos]
    exact hw
  have hnorm := eLpNorm_mono_ae_real (p := 32) hOm.aestronglyMeasurable hB
  have hprod := SpontaneousStochasticity.Blocksetup.blocksetup_coarse_oscillation_moment hA hL0 hL hD
  have hn : eLpNorm O 32 μ ≤ ENNReal.ofReal (C * (Real.sqrt A * B)) := by
    refine hnorm.trans ?_
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC, ENNReal.ofReal_mul hC]
    exact mul_le_mul_right hprod _
  exact ⟨memLp_iff.mpr (hn.trans_lt ENNReal.ofReal_lt_top), hn⟩

/-- At scale m the three harmonic potentials have bounded order-32
normalized oscillation, from coarse Poincaré, the order-32 inverse
ellipticity, and the order-64 energy at sections/05-contraction.tex:329–330. -/
theorem exists_reinsertion_base_oscillations (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (sign : Option Bool) (F : ShellGradientL2 P),
      IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω 0) e F →
    let Q := openCube z ((3 : ℝ) ^ m)
    ∃ u : ShellSequence d → H1Function Q,
      (@Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2)) ∧
      (∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e F ω (u ω)) ∧
      let O := fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation Q (u ω).toFun
      MemLp O 32 P.toMeasure ∧ eLpNorm O 32 P.toMeasure ≤ ENNReal.ofReal C := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨g₁, hg₁, h32, _, _, HE⟩ :=
    SpontaneousStochasticity.Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH henergy Creg hreg
  obtain ⟨g₂, hg₂, _, _, _, HL⟩ :=
    SpontaneousStochasticity.Blocksetup.blockHolderEllipticityStmt_cond Fixed.fixedCutoffIStmt_holds
      d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨CL, hCL, HL⟩ := HL 32 (by norm_num)
  obtain ⟨CO, hCO, HO⟩ := SpontaneousStochasticity.Blocksetup.exists_blocksetup_coarse_oscillation d
  let K := contractionBlockK K1 Creg cH
  have hK : 0 < K := henergy.2.2.1.trans_le (le_max_left _ _)
  let C := CO * (Real.sqrt CL * K)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, min g₁ g₂, hC, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h e z he sign F hF Q
  let o : Finset ℤ := if sign.isNone then Finset.Ioc m (m + h₀) else ∅
  let f : Finset ℤ := if sign = some true then Finset.Ioc m (m + h₀) else ∅
  let κ (ω : ShellSequence d) := Blocks.retainedShellSum (m + h) o f ω
  have hh₀ := hb.2.2.2.2.1
  have hh₀h := hb.2.2.2.2.2
  change 4 * h₀ ≤ h at hh₀h
  have hκstat : Blocks.IsStationarySkewField P (fun ω x => κ ω x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
    rcases sign with _ | (_ | _)
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
    · exact Blocks.retainedShellSum_cutoff_isStationarySkewField hP (m + h)
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) true
  have hκmem : (fun ω x => κ ω x) ∈ Energy.blockSkewChoices d m h h₀ := by
    simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases sign with _ | (_ | _)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hargs : (o = Finset.Ioc m (m + h₀) ∧ f = ∅) ∨ (o = ∅ ∧ f = ∅) ∨
      (o = ∅ ∧ f = Finset.Ioc m (m + h₀)) := by
    rcases sign with _ | (_ | _)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  let σ := effectiveDiffusivity P hP m ν
  let L := fun ω => SpontaneousStochasticity.Blocksetup.blockInverseEllipticity m σ (blockCenteredCoeffFamily ν z (κ ω)
    (Blocks.retainedShellSum_skew (m + h) o f ω) false)
  have hL0 (ω : ShellSequence d) : 0 ≤ L ω := mul_nonneg σ.2.le
    (inv_nonneg.mpr (lambdaSq_nonneg _ _ (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])))
  obtain ⟨_, hL⟩ := HL γ (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb z m le_rfl (m + h) o f
    (Or.inr (Or.inl ⟨rfl, by omega, hargs⟩)) false
  obtain ⟨_, hD⟩ := HE γ (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb
    (fun ω x => κ ω x) hκmem false e he z (m : ℝ) le_rfl
    (by exact_mod_cast (show m ≤ m + h by omega)) F hF
  rw [Real.rpow_intCast] at hD
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ m)).isFiniteMeasure_restrict_volume
  obtain ⟨u, huL, hu⟩ := SpontaneousStochasticity.Blocksetup.exists_blocksetup_measurable_potential
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ m)) (reinsertion_base_grad_measurable e F)
  have hH := SpontaneousStochasticity.Blocksetup.blocksetup_ae_harmonic_potential hP hκstat ν e F hF
  have hu' : ∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e F ω (u ω) := by
    filter_upwards [hH] with ω hw
    obtain ⟨u₁, hu₁⟩ := (hw z m).1
    exact hu ω u₁ hu₁
  refine ⟨u, huL, hu', ?_⟩
  refine reinsertion_base_oscillation_moment m u huL L
    (fun ω => Energy.blockNormalizedEnergy ν.1 σ Q (Energy.blockGradientRealization e F ω))
    hCO.le hCL.le hL0 (by simpa only [ENNReal.ofReal_ofNat] using hL) hD ?_
  filter_upwards [hH, hu'] with ω hw hg
  have hw' := (hw z m).2 (u ω) hg
  have H := HO m z ν σ (κ ω) (Blocks.retainedShellSum_skew (m + h) o f ω) (u ω) hw'
  have heq : Energy.blockNormalizedEnergy ν.1 σ Q (u ω).grad =
      Energy.blockNormalizedEnergy ν.1 σ Q (Energy.blockGradientRealization e F ω) := by
    have H₁ : (∫ x in Q, ‖HilbertVec.ofVec ((u ω).grad x)‖ ^ 2) =
        ∫ x in Q, ‖HilbertVec.ofVec (Energy.blockGradientRealization e F ω x)‖ ^ 2 :=
      integral_congr_ae (hg.mono fun x hx => congrArg (fun a => ‖HilbertVec.ofVec a‖ ^ 2) hx)
    unfold Energy.blockNormalizedEnergy normalizedL2On volumeAverage
    rw [H₁]
  rw [heq] at H
  simpa only [mul_assoc, Classical.normalizedCubeOscillation] using H

end SpontaneousStochasticity.Reinsert
