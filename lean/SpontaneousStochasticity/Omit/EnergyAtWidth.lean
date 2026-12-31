module

public import SpontaneousStochasticity.Omit.MovingAtWidth
public import SpontaneousStochasticity.Omit.ExpansionRealization
import SpontaneousStochasticity.Omit.InteriorCutoff
import SpontaneousStochasticity.Omit.InteriorEnergyMoment
import SpontaneousStochasticity.Omit.SmallLoad
import SpontaneousStochasticity.Omit.PatchObservables
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Homogenization.HighContrast.Coupled.WeakForm

/-! # The common signed load and interior energy at the omission widths -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Homogenization MeasureTheory Grad Blocks Diffstat Pairing
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Compare Interfaces.Energy Compare
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- On the larger cube both the full and the remainder potential solve
the base equation with the same physical load. Their gradients and the
affine part agree with the explicit realizations. On the interior cube
the energy of the remainder has order-four size `ε√γ`. -/
theorem exists_omission_energy_at_width (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH Chom : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ),
          let h := blockWidth c1 γ
          let h₀ := omissionLowerWidth d Chom eps γ
          let b := m + omissionFirstWidth Chom eps + ⌈Real.log γ⁻¹ / Real.log 3⌉ + 2
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ {ρ : ℝ} (hk : IsStationarySkewField P
            (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ),
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 → ∀ adjoint : Bool,
          ∀ (φ : ℝ → ℝ) (_hext : ∀ t ≥ 0, φ t = ψ t) (hc : Continuous φ)
            (hp : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ t ≥ 1, φ t = 0),
          let s : ℝ := if adjoint then -1 else 1
          let Fn := stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
          let Fᵢ := fun i : Fin d => stationaryCorrection hP
            (omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint)
            ν (basisVec i)
          let G := comparisonCorrector hP ν m h h₀ hd hc hp hz s (by cases adjoint <;> simp [s]) e
          let p := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b G ω).toVec
          let g := blockGradientRealization e Fn
          let ga := omissionAffineGradient p Fᵢ
          let gr := fun ω x => g ω x - ga ω x
          let Q := openCube (0 : Vec d) ((3 : ℝ) ^ b)
          let I := openCube (0 : Vec d) ((3 : ℝ) ^ (b - 1))
          let σ : ℝ := effectiveDiffusivity P hP m ν
          let β := Creg * Real.sqrt γ
          let A := fun ω x => comparisonOrient adjoint (ν.1 • (1 : Mat d) + retainedShellSum m ∅ ∅ ω x)
          ∃ M D W : ShellSequence d → ℝ, MemLp M 12 P.toMeasure ∧
            eLpNorm M 12 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) ∧
            MemLp D 4 P.toMeasure ∧ eLpNorm D 4 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) ∧
            MemLp W 6 P.toMeasure ∧ eLpNorm W 6 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) ∧
            (∀ᵐ ω ∂P.toMeasure, blockNormalizedEnergy ν σ I (gr ω) ≤ D ω ∧
              ∃ (u ua ur : H1Function Q) (F : Vec d → Vec d),
                u.grad =ᵐ[volume.restrict Q] g ω ∧ ua.grad =ᵐ[volume.restrict Q] ga ω ∧
                ur.grad =ᵐ[volume.restrict Q] gr ω ∧
                IsDivFormWeakSolutionOn (A ω) Q u F ∧ IsDivFormWeakSolutionOn (A ω) Q ua 0 ∧
                IsDivFormWeakSolutionOn (A ω) Q ur F ∧
                ContinuousOn F (closure Q) ∧ ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (b : ℝ))) *
                  pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal (M ω) ∧
                ∃ (w : H10Function Q) (η : H1Function Q), ur = η + w.toH1Function ∧
                  IsZeroTraceDirichletRhsWeakSolution (A ω) Q w (-F) ∧ IsDivFormWeakSolutionOn (A ω) Q η 0 ∧
                  blockNormalizedEnergy ν σ I η.grad ≤ D ω ∧
                  blockNormalizedEnergy ν σ Q w.toH1Function.grad ≤ W ω ∧
                  (3 : ℝ) ^ (-b) * normalizedL2On Q w.toH1Function.toFun ≤ W ω) := by
  obtain ⟨CM, hCM, HM⟩ := exists_omission_small_load d cstar hd hcstar Creg K1 cH Chom hreg hconstants hChom
  obtain ⟨CX, hCX, HX⟩ :=
    exists_omission_moving_at_width d cstar hd hcstar Creg K1 cH Chom hreg hconstants hChom ψ hψ
  obtain ⟨gA, AL, EZ, hgA, _, hAL, hEZ, HA⟩ := exists_omission_interior_cutoff d cstar hcstar
  obtain ⟨c, hc, HD⟩ := exists_omission_interior_energy_moment d
  let CD := c * (EZ ^ 2 * (CX + (1 + AL) * CM) + (1 + AL) * CM)
  let C := max CM CD
  have hC : 0 < C := hCM.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro eps heps
  obtain ⟨gM, hgM, hgM32, HM⟩ := HM eps heps
  obtain ⟨gX, hgX, _, HX⟩ := HX eps heps
  refine ⟨min gM (min gX gA), lt_min hgM (lt_min hgX hgA), (min_le_left _ _).trans hgM32, ?_⟩
  intro γ hγ hR P hP ν m c1 h h₀ b hblock ρ hk e he adjoint φ hxφ hcφ hpφ hzφ s Fn Fᵢ G p g ga gr Q I σ β A
  have hgM' := hγ.trans (min_le_left _ _)
  have hgX' := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgA' := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hm, ha, _, _⟩ := omission_moving_scales hChom.1 hR (hgM'.trans hgM32) ν m hblock
  have hmb : m ≤ b := (hm.trans ha).trans (by dsimp only [b]; omega)
  have h0 : 0 ≤ h₀ := zero_le_one.trans hblock.2.2.2.2.1
  have hwidth : h₀ ≤ h := by have H := hblock.2.2.2.2.2; change 4 * h₀ ≤ h at H; omega
  let a := fun ω : ShellSequence d => blockCenteredCoeffFamily ν 0 (retainedShellSum m ∅ ∅ ω)
    (retainedShellSum_skew m ∅ ∅ ω) adjoint
  obtain ⟨hL, hLn, Z, hZ, hZn, hZpt⟩ := HA γ hR.1 hgA' P hP ν m b hmb adjoint
  obtain ⟨M, hM, hMn, hMp⟩ :=
    HM γ hgM' hR P hP ν m c1 hblock e he adjoint (omission_signed_stationary_skew hk adjoint)
  obtain ⟨X, hX, hXn, hXp⟩ :=
    HX γ hgX' hR P hP ν m c1 hblock hk e he adjoint φ hxφ hcφ hpφ hzφ
  let δ := eps * Real.sqrt γ
  have hδ : 0 ≤ δ := mul_nonneg heps.1.le (Real.sqrt_nonneg γ)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hβ : 0 < β := mul_pos (zero_lt_one.trans_le hR.2.1) (Real.sqrt_pos.mpr hR.1)
  have hβq : β ≤ 1 / 4 := (le_add_of_nonneg_right hR.1.le).trans hR.2.2.1
  obtain ⟨D, W, hD, hDn, hW, hWn, hDp⟩ := HD (μ := P.toMeasure) b a ν σ β δ AL EZ CM CX ν.2 hσ hβ hβq
    hδ hAL.le hEZ.le hCM.le hCX.le hL hLn Z M X hZ hZn (fun ω => (hZpt ω).2)
    hM (by simpa only [δ, mul_assoc] using hMn) hX (by simpa only [δ, mul_assoc] using hXn)
  have hWn' : eLpNorm W 6 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) := by
    refine hWn.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc C]
    change c * (1 + AL) * CM * δ ≤ C * δ
    apply mul_le_mul_of_nonneg_right _ hδ
    apply (show c * (1 + AL) * CM ≤ CD from ?_).trans (le_max_right _ _)
    rw [mul_assoc c]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc.le
  refine ⟨M, D, W, hM, hMn.trans (ENNReal.ofReal_le_ofReal (by
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left CM CD) hδ)),
    hD, hDn.trans (ENNReal.ofReal_le_ofReal (by
      change CD * δ ≤ C * eps * Real.sqrt γ
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_right (le_max_right CM CD) hδ)), hW, hWn', ?_⟩
  have H := ae_omission_signed_expansion_realization hR.1 hP ν m h h₀ b h0 hwidth hk e adjoint
  filter_upwards [hMp, hXp, H] with ω ⟨u0, hu0, huC, hload⟩ hxω hexp
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
  have hUo := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (b + 1))).isOpen
  have hQo := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ b)).isOpen
  have hUbig : U ⊆ openCube (0 : Vec d)
      ((3 : ℝ) ^ (m + omissionFirstWidth Chom eps + ⌈Real.log γ⁻¹ / Real.log 3⌉ + 4)) :=
    Dirmean.dirichlet_openCube_mono 0 (by dsimp only [b]; omega)
  have hQU : Q ⊆ U := Dirmean.dirichlet_openCube_mono 0 (show b ≤ b + 1 by omega)
  let u := u0.restrict hUo hUbig
  let uQ := u.restrict hQo hQU
  have hu : isBlockPotentialOn e Fn ω u := hu0.filter_mono
    (ae_mono (Measure.restrict_mono hUbig (le_rfl : (volume : Measure (Vec d)) ≤ volume)))
  obtain ⟨ui, w, η, hui, hFC, haff, huF, hw, hη, hwη, hEq⟩ := hexp u (p ω) hu huC
  let uiQ := fun i => (ui i).restrict hQo hQU
  let uaff := ∑ i, p ω i • uiQ i
  let F := fun x => (u.toFun x - volumeAverage Q u.toFun) •
    blockColumnDivergence (fun y => s • finiteShellIncrement ω (m + h₀) (m + h) y) x
  have hQμ := ae_mono (Measure.restrict_mono hQU (le_rfl : (volume : Measure (Vec d)) ≤ volume))
  have hgu : uQ.grad =ᵐ[volume.restrict Q] g ω := hu.filter_mono hQμ
  have hga : uaff.grad =ᵐ[volume.restrict Q] ga ω :=
    omission_affine_gradient_ae p Fᵢ ω uiQ (fun i => (hui i).filter_mono hQμ)
  have hgr : (η + w.toH1Function).grad =ᵐ[volume.restrict Q] gr ω := by
    change η + w.toH1Function = uQ - uaff at hEq
    rw [hEq, H1Function.sub_grad]
    exact hgu.sub hga
  let Aa := ((a ω).coeffOn (originCube d b)).toCoeffField
  let As : CoeffField d := fun x => ν.1 • (1 : Mat d) + s • retainedShellSum m ∅ ∅ ω x
  have hAa : Aa = As := funext (omission_centered_cutoff_apply ν m adjoint ω (originCube d b))
  have hOrient : A ω = As := funext fun x => omission_orientation_eq adjoint ν _ (retainedShellSum_skew m ∅ ∅ ω x)
  have hs : ∀ᵐ x ∂volume.restrict Q, symmPart (Aa x) = ν.1 • (1 : Mat d) := by
    rw [hAa]
    refine ae_of_all _ fun x => DivergenceFormProcess.Decay.symmPart_scalar_add_skew rfl ?_
    change (s • retainedShellSum m ∅ ∅ ω x).transpose = -(s • retainedShellSum m ∅ ∅ ω x)
    rw [Matrix.transpose_smul, retainedShellSum_skew m ∅ ∅ ω x, smul_neg]
  have hosc := hxω u ui hu hui
  have hfun : (η + w.toH1Function).toFun = (u - ∑ i, p ω i • ui i).toFun := by
    rw [hEq]
    simp only [H1Function.sub_toFun, H1Function.sum_toFun, H1Function.smul_toFun]
    rfl
  have hwa : IsZeroTraceDirichletRhsWeakSolution Aa Q w (-F) := by
    rw [hAa]
    exact hw
  have hηa : IsDivFormWeakSolutionOn Aa Q η 0 := by
    rw [hAa]
    exact hη
  have hbound := hDp ω F w η hs hwa hηa hFC hload (by simpa only [hfun] using hosc)
  have hIQ : I ⊆ Q := Dirmean.dirichlet_openCube_mono 0 (show b - 1 ≤ b by omega)
  have hDcongr := omission_patch_energy_congr I ν σ
    (hgr.filter_mono (ae_mono (Measure.restrict_mono hIQ le_rfl)))
  exact ⟨hDcongr ▸ hbound.1, uQ, uaff, η + w.toH1Function, F, hgu, hga, hgr,
    hOrient.symm ▸ huF, hOrient.symm ▸ haff, hOrient.symm ▸ hwη, hFC, hload,
    w, η, rfl, hOrient.symm ▸ hw, hOrient.symm ▸ hη, hbound.2⟩

end SpontaneousStochasticity.Omit
