module

public import SpontaneousStochasticity.Omit.FluxEstimate
public import SpontaneousStochasticity.Omit.MeanGradient
public import SpontaneousStochasticity.Interfaces.Omit
import SpontaneousStochasticity.Omit.DerivativeGap
import SpontaneousStochasticity.Omit.DefectMoment
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Blocksetup.BlockEllipticityMoments
import SpontaneousStochasticity.Fixed.Membership
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The two flux-error inputs on an eligible neutral block -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Energy
open CoarseObservables Blocks Grad Diffstat
open scoped ENNReal

private theorem omission_translate_cutoff_zero {d : ℕ} (ω : CutoffSample d) :
    translateCutoffSample 0 ω = ω := by
  apply Subtype.ext
  funext k
  apply ShellField.ext
  intro x
  change ω.1 k (x + 0) = ω.1 k x
  rw [add_zero]

private theorem omission_cast_quarter (h h₀ : ℤ) (hh : 4 * h₀ ≤ h) :
    (h₀ : ℝ) ≤ (h : ℝ) / 4 := by
  have hh' : 4 * (h₀ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  linarith

/-- On the omitted-shell field, the centered flux residual has order-eight
size `ε√γ` and the mean gradient has a uniform order-sixteen moment. The
first estimate uses the base-field inverse ellipticity. The second uses
the neutral-field inverse ellipticity. Uses `e.contraction.energy`, `l.block.holder` (ellipticity),
and `e.cg.poincare`. -/
theorem exists_omission_block_residual
    (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH Chom : ℝ)
    (hCreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) :
    ∃ C : ℝ, 0 < C ∧
      ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, gamma ≤ gamma0 → IsContractionRegime gamma Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ),
          let K := contractionBlockK K1 Creg cH
          let h := blockWidth c1 gamma
          let h₀ := omissionLowerWidth d Chom eps gamma
          let n₁ := m + omissionFirstWidth Chom eps
          IsActiveEnergyBlock gamma cstar ν K⁻¹ m c1 h₀ →
          let κ := fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
          ∀ {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ) (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
            let F := stationaryCorrection hP hκ ν e
            let G := fun ω => HilbertVec.ofVec e + omissionBoxAverage hP n₁ F ω
            ∃ J : ShellGradientL2 P,
              (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
                shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω) ∧
              J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ ∧
              let R := omissionBoxResidual hP ν m h h₀ n₁ e F J
              MemLp R 8 P.toMeasure ∧
                eLpNorm R 8 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) ∧
                MemLp G 16 P.toMeasure ∧ eLpNorm G 16 P.toMeasure ≤ ENNReal.ofReal C := by
  let K := contractionBlockK K1 Creg cH
  have hCreg₁ : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hCreg
    exact h
  have hK : 1 ≤ K := hCreg₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨gD, hgD, hgD₃₂, _, _, hD⟩ := Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH hconstants Creg hCreg
  obtain ⟨gL, hgL, _, _, _, hL⟩ :=
    Blocksetup.blockHolderEllipticityStmt_cond Fixed.fixedCutoffIStmt_holds d cstar hd hcstar Creg hCreg K1 cH hconstants
  obtain ⟨CL, hCL, hL⟩ := hL 32 (by norm_num)
  obtain ⟨gH, CH, hgH, _, hCH, hH⟩ := exists_omission_upper_derivative_moment d hd cstar hcstar
  obtain ⟨E, _, hE⟩ := exists_omission_intermediate_defect_moment d cstar hcstar
  obtain ⟨CE, hCE, hE⟩ := hE 32 (by norm_num)
  obtain ⟨CR, hCR, hR⟩ := exists_omission_stationary_residual_moment d hd
  obtain ⟨CG, hCG, hG⟩ := exists_omission_mean_gradient_moment d hd
  let A := CL + CH * Real.sqrt 32 + CE + K
  have hCHnn := mul_nonneg hCH.le (Real.sqrt_nonneg (32 : ℝ))
  have hA_K : K ≤ A := by dsimp only [A]; linarith only [hCL.le, hCE.le, hCHnn]
  have hA_L : CL ≤ A := by dsimp only [A]; linarith only [hK, hCE.le, hCHnn]
  have hA_E : CE ≤ A := by dsimp only [A]; linarith only [hK, hCL.le, hCHnn]
  have hA_H : CH * Real.sqrt 32 ≤ A := by dsimp only [A]; linarith only [hK, hCL.le, hCE.le]
  have hA : 0 ≤ A := (zero_le_one.trans hK).trans hA_K
  let C := CR * (1 + 4 * A) ^ 4 + CG * (1 + A) * A
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro eps heps
  let gHom := Chom⁻¹ * ((E : ℝ)⁻¹) ^ 2 * eps ^ 2
  have hChom_pos : 0 < Chom := zero_lt_one.trans_le hChom.1
  have hE_pos : 0 < (E : ℝ) := zero_lt_one.trans_le E.2
  have hHom : 0 < gHom := mul_pos
    (mul_pos (inv_pos.mpr hChom_pos) (pow_pos (inv_pos.mpr hE_pos) 2)) (pow_pos heps.1 2)
  let g := min gD (min gL (min gH (min (((E : ℝ)⁻¹) ^ 10) gHom)))
  have hg : 0 < g :=
    lt_min hgD (lt_min hgL (lt_min hgH (lt_min (pow_pos (inv_pos.mpr hE_pos) 10) hHom)))
  refine ⟨g, hg, (min_le_left _ _).trans hgD₃₂, ?_⟩
  intro gamma hgamma hreg P hP ν m c1 K' h h₀ n₁ hblock κ ρ hκ e he F G
  have hg0 := hreg.1
  have hg₃₂ := hgamma.trans ((min_le_left _ _).trans hgD₃₂)
  have hg₁ : gamma ≤ 1 := hg₃₂.trans (by norm_num)
  have hc1 : c1 ≤ 1 := hblock.2.2.1.trans (inv_le_one_of_one_le₀ hK)
  have hq := omission_cast_quarter h h₀ hblock.2.2.2.2.2
  have H := omission_scale_admissibility d hChom.1 hg0 hg₁ hc1 m hq
  obtain ⟨hh₀, hh, _, hlimit, hmn, hn⟩ := H
  have hnh : n₁ ≤ m + h := by omega
  have hn₀ : n₁ ≤ m + h₀ + 1 := by omega
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let δ := eps * Real.sqrt gamma
  have hδ : 0 < δ := mul_pos heps.1 (Real.sqrt_pos.mpr hg0)
  have hδ₁ : δ ≤ 1 := (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (heps.2.trans (by norm_num))).trans ((Real.sqrt_le_one).2 hg₁)
  have hgparts : gamma ≤ gD ∧ gamma ≤ gL ∧ gamma ≤ gH ∧ gamma ≤ ((E : ℝ)⁻¹) ^ 10 ∧ gamma ≤ gHom := by
    simpa only [g, le_min_iff] using hgamma
  have hFs := stationaryCorrection_spec hP hκ ν e
  have hmem : κ ∈ blockSkewChoices d m h h₀ := by
    simp [κ, Interfaces.Common.blockSkewChoices]
  obtain ⟨hDm, hDb⟩ := hD gamma hgparts.1 hreg P hP ν m c1 h₀ hblock κ hmem false e he
    0 n₁ (by exact_mod_cast hmn) (by exact_mod_cast hnh) F hFs
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨J, hJ, hJorth⟩ := exists_omission_stationary_flux hP hκ ν.1 σ ν.2 hσ e F n₁ hFs
    (by simpa only [Real.rpow_intCast] using hDm)
  refine ⟨J, hJ, hJorth, ?_⟩
  have hD₃₂ := (eLpNorm_le_eLpNorm_of_exponent_le (p := 32) (q := 64) (by norm_num)).trans hDb
  have hD' : eLpNorm (fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n₁))
        (blockGradientRealization e F ω)) 32 P.toMeasure ≤ ENNReal.ofReal A := by
    rw [← Real.rpow_intCast]
    exact hD₃₂.trans (ENNReal.ofReal_le_ofReal hA_K)
  have hLow := hL gamma hgparts.2.1 hreg P hP ν m c1 h₀ hblock 0 n₁ hmn m ∅ ∅
    (Or.inl ⟨rfl, rfl, rfl⟩) false
  rw [ENNReal.ofReal_ofNat] at hLow
  have hBase := (omission_cutoff_inverse_ellipticity hP hg0 ν m n₁ 32 _ hLow).2
  have hNeutral := (hL gamma hgparts.2.1 hreg P hP ν m c1 h₀ hblock 0 n₁ hmn (m + h)
    (Finset.Ioc m (m + h₀)) ∅ (Or.inr (Or.inr ⟨rfl, hn₀, rfl, rfl⟩)) false).2
  rw [ENNReal.ofReal_ofNat] at hNeutral
  have hE' := (hE Chom hChom eps heps gamma hgparts.2.2.2.1 hg₃₂ hgparts.2.2.2.2 P hP ν m 0).2
  simp only [ENNReal.ofReal_ofNat, omission_translate_cutoff_zero] at hE'
  have hH' := (hH Chom eps gamma c1 hChom heps hg0 hgparts.2.2.1 hc1 P hP ν m hq
    n₁ (by omega) 0 32 (by norm_num)).2
  rw [ENNReal.ofReal_ofNat] at hH'
  have hsmall : CH * Real.sqrt (32 : ℝ) * eps ^ 2 * gamma ^ (5 / 2 : ℝ) ≤ A * δ := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + (2 : ℝ) by norm_num, Real.rpow_add hg0, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    have heps₁ : eps ≤ 1 := heps.2.trans (by norm_num)
    have hε : eps ^ 2 ≤ eps := by nlinarith only [mul_nonneg heps.1.le (sub_nonneg.mpr heps₁)]
    have hγ : gamma ^ 2 ≤ 1 := pow_le_one₀ hg0.le hg₁
    calc
      _ = (CH * Real.sqrt (32 : ℝ)) * ((eps ^ 2 * gamma ^ 2) * Real.sqrt gamma) := by ring
      _ ≤ A * ((eps * 1) * Real.sqrt gamma) := by
        gcongr
        exact heps.1.le
      _ = _ := by rw [mul_one]
  have hR' := hR hP hg0 ν m h h₀ n₁ hh₀ hh.le e hκ J hJ hδ hδ₁ hA
    (hH'.trans (ENNReal.ofReal_le_ofReal hsmall))
    (hBase.trans (ENNReal.ofReal_le_ofReal hA_L))
    (hE'.trans (ENNReal.ofReal_le_ofReal (by
      calc _ = CE * δ := by dsimp only [δ]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hA_E hδ.le)))
    hD'
  have hG' := hG hP hκ ν σ hσ n₁ e A A hA
    (hNeutral.trans (ENNReal.ofReal_le_ofReal hA_L)) hD'
  refine ⟨hR'.1, hR'.2.trans (ENNReal.ofReal_le_ofReal ?_), hG'.1,
    hG'.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hle : CR * (1 + 4 * A) ^ 4 ≤ C := le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ C * δ := mul_le_mul_of_nonneg_right hle hδ.le
      _ = _ := by dsimp only [δ]; ring
  · exact le_add_of_nonneg_left (by positivity)

end SpontaneousStochasticity.Omit
