module

public import SpontaneousStochasticity.Omit.BaseBox
public import SpontaneousStochasticity.Interfaces.Omit
public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm
import SpontaneousStochasticity.Omit.BaseEnergy
import SpontaneousStochasticity.Omit.DerivativeGap
import SpontaneousStochasticity.Omit.DefectMoment
import SpontaneousStochasticity.Blocksetup.BlockEllipticityMoments
import SpontaneousStochasticity.Fixed.Membership
import Algsuperdiff.Section4.Provider.GoodEvents.Translate

/-! # The unperturbed flux error at the first omission width -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory Interfaces.Omit Interfaces.Energy Interfaces.Blocksetup
open CoarseObservables Blocks Grad Diffstat Compare Riesz
open scoped ENNReal

/-- At the first omission width the base cutoff gradient error is the
negative projected residual, with a bound of order `ε√γ` in order eight. -/
theorem exists_omission_base_projection_at_width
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
          let h₀ := omissionLowerWidth d Chom eps gamma
          let n₁ := m + omissionFirstWidth Chom eps
          IsActiveEnergyBlock gamma cstar ν K⁻¹ m c1 h₀ →
          ∀ e : Vec d, vecNormSq e = 1 →
          let hκ := retainedShellSum_cutoff_isStationarySkewField hP m
          let F := stationaryCorrection hP hκ ν e
          let V := omissionBoxAverage hP n₁ F
          ∃ (J r : ShellGradientL2 P),
            (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
              shellSkewFlux ν (fun ω x => retainedShellSum m ∅ ∅ ω x)
                (fun ω => HilbertVec.ofVec e + F ω) ∧
            (r : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] omissionBoxResidual hP ν m 0 0 n₁ e F J ∧
            V = -comparisonProjection P r ∧ MemLp (⇑V) 8 P.toMeasure ∧
              eLpNorm (⇑V) 8 P.toMeasure ≤ euclideanGradientProjectionLpNorm d 8 *
                ENNReal.ofReal (C * eps * Real.sqrt gamma) ∧
              MemLp (⇑r) 8 P.toMeasure ∧
                eLpNorm (⇑r) 8 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) := by
  obtain ⟨gD, CD, hgD, hgD32, hCD, hD⟩ := exists_omission_cutoff_energy d cstar hcstar
  obtain ⟨gL, hgL, _, _, _, hL⟩ :=
    Blocksetup.blockHolderEllipticityStmt_cond Fixed.fixedCutoffIStmt_holds d cstar hd hcstar Creg hCreg K1 cH hconstants
  obtain ⟨CL, hCL, hL⟩ := hL 32 (by norm_num)
  obtain ⟨E, _, hE⟩ := exists_omission_intermediate_defect_moment d cstar hcstar
  obtain ⟨CE, hCE, hE⟩ := hE 32 (by norm_num)
  obtain ⟨C, hC, hbase⟩ := exists_omission_base_box_projection d hd
  let A := CL + CE + CD
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C * (1 + 4 * A) ^ 4, by positivity, ?_⟩
  intro eps heps
  let gHom := Chom⁻¹ * ((E : ℝ)⁻¹) ^ 2 * eps ^ 2
  have hHom : 0 < gHom := by
    refine mul_pos (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hChom.1)) ?_) (pow_pos heps.1 2)
    exact pow_pos (inv_pos.mpr (zero_lt_one.trans_le E.2)) _
  let g := min gD (min gL (min (((E : ℝ)⁻¹) ^ 10) gHom))
  have hg : 0 < g := lt_min hgD (lt_min hgL
    (lt_min (pow_pos (inv_pos.mpr (zero_lt_one.trans_le E.2)) _) hHom))
  refine ⟨g, hg, (min_le_left _ _).trans hgD32, ?_⟩
  intro gamma hgamma hreg P hP ν m c1 K h₀ n₁ hblock e he hκ F V
  have hγ := hreg.1
  have hγ32 := hgamma.trans ((min_le_left _ _).trans hgD32)
  have hgparts : gamma ≤ gD ∧ gamma ≤ gL ∧ gamma ≤ ((E : ℝ)⁻¹) ^ 10 ∧ gamma ≤ gHom := by
    simpa only [g, le_min_iff] using hgamma
  have hCreg₁ : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, hh, _⟩ := hCreg
    exact hh
  have hK : 1 ≤ K := hCreg₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hc1 : c1 ≤ 1 := hblock.2.2.1.trans (inv_le_one_of_one_le₀ hK)
  have hquarter : (h₀ : ℝ) ≤ (blockWidth c1 gamma : ℝ) / 4 := by
    have hh : 4 * (h₀ : ℝ) ≤ (blockWidth c1 gamma : ℝ) := by exact_mod_cast hblock.2.2.2.2.2
    linarith only [hh]
  have hmn : m ≤ n₁ := (omission_scale_admissibility d hChom.1 hγ (hγ32.trans (by norm_num)) hc1 m hquarter).2.2.2.2.1
  have hLo := hL gamma hgparts.2.1 hreg P hP ν m c1 h₀ hblock 0 n₁ hmn m ∅ ∅
    (Or.inl ⟨rfl, rfl, rfl⟩) false
  rw [ENNReal.ofReal_ofNat] at hLo
  have hL' := (omission_cutoff_inverse_ellipticity hP hγ ν m n₁ 32 _ hLo).2
  have hE' := (hE Chom hChom eps heps gamma hgparts.2.2.1 hγ32 hgparts.2.2.2 P hP ν m 0).2
  simp only [ENNReal.ofReal_ofNat,
    Algsuperdiff.Section4.Provider.GoodEvents.translateCutoffSample_zero] at hE'
  have hD' := (hD gamma hγ hgparts.1 P hP ν m n₁ hmn e he).1
  let δ := eps * Real.sqrt gamma
  have hδ : 0 < δ := mul_pos heps.1 (Real.sqrt_pos.mpr hγ)
  have hδ₁ : δ ≤ 1 := (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (heps.2.trans (by norm_num))).trans ((Real.sqrt_le_one).2 (hγ32.trans (by norm_num)))
  obtain ⟨J, r, hJ, hr, hproj, hV, hnorm, hr₈, hrnorm⟩ := hbase hP hγ ν m n₁ e hδ hδ₁ hA
    (hL'.trans (ENNReal.ofReal_le_ofReal (by dsimp only [A]; linarith only [hCE.le, hCD.le])))
    (hE'.trans (ENNReal.ofReal_le_ofReal (by
      calc _ = CE * δ := by dsimp only [δ]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only [hCL.le, hCD.le]) hδ.le)))
    hD'.1 (hD'.2.trans (ENNReal.ofReal_le_ofReal (by dsimp only [A]; linarith only [hCL.le, hCE.le])))
  have hsize : C * (1 + 4 * A) ^ 4 * δ = C * (1 + 4 * A) ^ 4 * eps * Real.sqrt gamma := by
    dsimp only [δ]
    ring
  rw [hsize] at hnorm hrnorm
  exact ⟨J, r, hJ, hr, hproj, hV, hnorm, hr₈, hrnorm⟩

end SpontaneousStochasticity.Omit
