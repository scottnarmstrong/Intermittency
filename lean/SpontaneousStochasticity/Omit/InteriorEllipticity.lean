module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.Membership
import SpontaneousStochasticity.Defect.Transpose
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # The common harmonic interior ellipticity majorant -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open CoarseObservables Blocks Grad Interfaces.Fixed
open scoped ENNReal

private theorem omission_interior_ellipticity_mono {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (s : {v : ℝ // 0 < v}) :
    LambdaS Q (1 / 4) a / (s : ℝ) + (s : ℝ) / lambdaS Q (1 / 4) a ≤
      relativeCoarseEllipticity Q a (1 / 32) s := by
  have hh : (1 / 32 : ℝ) < 1 / 4 := by norm_num
  have hq : (1 : ℝ) ≤ 1 := le_rfl
  change LambdaSq Q (1 / 4) (.finite 1) a / (s : ℝ) + (s : ℝ) / lambdaSq Q (1 / 4) (.finite 1) a ≤ _
  unfold relativeCoarseEllipticity
  apply add_le_add
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (LambdaSq_finite_antitone Q a (by norm_num) hh hq) (inv_nonneg.mpr s.2.le)
  · rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ s.2.le
    exact (inv_le_inv₀ (lambdaSq_finite_pos Q a (by norm_num) hq)
      (lambdaSq_finite_pos Q a (by norm_num) hq)).mpr (lambdaSq_finite_mono Q a (by norm_num) hh hq)

/-- The cutoff defect estimate controls a common ellipticity majorant
for both signed harmonic interior problems, at every scale above the cutoff. -/
theorem exists_omission_interior_ellipticity (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ p : ℝ, 1 ≤ p →
      ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m j : ℤ), m ≤ j → ∀ (z : Vec d),
          let Q := originCube d j
          let σ := effectiveDiffusivity P hP m ν
          let hk := retainedShellSum_cutoff_isStationarySkewField hP m
          let F := fun ω => Defect.finiteRangeCoeffFamily hk ν (ShellField.translateSequence z ω)
          let Ft := fun ω => Defect.finiteRangeCoeffFamily (stationarySkewField_neg hk) ν
            (ShellField.translateSequence z ω)
          let Z := fun ω => relativeCoarseEllipticity Q (F ω) (1 / 32) σ
          MemLp Z (ENNReal.ofReal p) P.toMeasure ∧
            eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C ∧
            ∀ ω,
              LambdaS Q (1 / 4) (F ω) / σ.1 + σ.1 / lambdaS Q (1 / 4) (F ω) ≤ Z ω ∧
              LambdaS Q (1 / 4) (Ft ω) / σ.1 + σ.1 / lambdaS Q (1 / 4) (Ft ω) ≤ Z ω := by
  obtain ⟨A₁, c, _α, _B, γ₀, Cp, _nδ, _, hdefect, hγ₀, hγ₀32, hfield⟩ :=
    Fixed.fixedCutoffIStmt_holds d cstar hcstar
  obtain ⟨_, _, _, hCp, hdecay⟩ := hdefect
  refine ⟨γ₀, hγ₀, hγ₀32, fun p hp => ⟨Cp p, hCp p hp, ?_⟩⟩
  intro γ hγ hsmall P hP ν m j hm z Q σ hk F Ft Z
  let κ : ShellSequence d → Vec d → Mat d := fun ω x => retainedShellSum m ∅ ∅ ω x
  let G : {s : MeasurableSpace (ShellSequence d) // s ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel _⟩
  have hclass : Defect.IsFixedCutoffClass P κ ν m A₁ 4 c := by
    have hIs : isFixedCutoffField γ m m κ G := by
      refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
      simp [κ]
    exact (hfield γ hγ hsmall P hP ν m m κ G hIs).1
  have heff := retainedCutoff_shellEffectiveConductivity_eq hP m ν
  dsimp only at heff
  have hσ : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hk) := heff.symm ▸ σ.2
  have hz := ((hdecay γ cstar P hP κ ν m).1 p hp).1 hclass hk hσ j hm z
  have href : (⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hk), hσ⟩ :
    {s : ℝ // 0 < s}) = σ := Subtype.ext heff
  have hZ : eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cp p) := by
    simpa only [href] using hz.2.1
  refine ⟨hZ.trans_lt ENNReal.ofReal_lt_top, hZ, fun ω => ⟨
    omission_interior_ellipticity_mono Q (F ω) σ, ?_⟩⟩
  refine (omission_interior_ellipticity_mono Q (Ft ω) σ).trans_eq ?_
  exact (Defect.finiteCutoff_sample_gauges_neg hk ν Q (1 / 32) σ (ShellField.translateSequence z ω)).1

end SpontaneousStochasticity.Omit
