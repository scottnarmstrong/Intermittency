module

public import SpontaneousStochasticity.Omit.BaseEnergy
import SpontaneousStochasticity.Omit.BoxShift
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Cutoff energy moments on all translated pairing and moving windows -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Interfaces.Energy
open Algsuperdiff.Section4.Support Diffstat
open scoped ENNReal

/-- Translating the observation cube amounts to translating the shell
sample. The viscosity and cutoff diffusivity in the energy stay fixed. -/
theorem omission_gradient_energy_shift {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (ν σ r : ℝ) (z : Vec d) (e : Vec d) (F : ShellGradientL2 P) (ω : ShellSequence d) :
    blockNormalizedEnergy ν σ (openCube z r) (blockGradientRealization e F ω) =
      blockNormalizedEnergy ν σ (openCube 0 r) (blockGradientRealization e F
        (ShellField.translateSequence z ω)) := by
  have he (x : Vec d) : shellRealization F (ShellField.translateSequence z ω) x =
      shellRealization F ω (x + z) := by
    apply congrArg (⇑F)
    funext i
    apply ShellField.ext
    intro t
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]
  unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On
  rw [← omission_translate_openCube_origin z r, Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
  simp only [Interfaces.Common.blockGradientRealization, he]

/-- At every center the annealed order-64 energy is bounded by the same
base-cutoff constant for both orientations. -/
theorem exists_omission_cutoff_energy_shift (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m n : ℤ), m ≤ n → ∀ (e z : Vec d), vecNormSq e = 1 →
        let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
        let F := stationaryCorrection hP hκ ν e
        let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let D (W : ShellGradientL2 P) (ω : ShellSequence d) :=
          blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ n)) (blockGradientRealization e W ω)
        (MemLp (D F) 64 P.toMeasure ∧ eLpNorm (D F) 64 P.toMeasure ≤ ENNReal.ofReal K) ∧
          (MemLp (D H) 64 P.toMeasure ∧ eLpNorm (D H) 64 P.toMeasure ≤ ENNReal.ofReal K) := by
  obtain ⟨g, K, hg, hg32, hK, H⟩ := exists_omission_cutoff_energy d cstar hcstar
  refine ⟨g, K, hg, hg32, hK, ?_⟩
  intro γ hγ hsmall P hP ν m n hmn e z he hκ F Ft σ D
  let D₀ (W : ShellGradientL2 P) (ω : ShellSequence d) :=
    blockNormalizedEnergy ν σ (openCube 0 ((3 : ℝ) ^ n)) (blockGradientRealization e W ω)
  have heq (W : ShellGradientL2 P) : D W = D₀ W ∘ ShellField.translateSequence z :=
    funext (omission_gradient_energy_shift ν σ _ z e W)
  have hmp := Shell.measurePreserving_translate hP z
  have H₀ := H γ hγ hsmall P hP ν m n hmn e he
  have htransfer (W : ShellGradientL2 P)
      (hm : MemLp (D₀ W) 64 P.toMeasure) (hn : eLpNorm (D₀ W) 64 P.toMeasure ≤ ENNReal.ofReal K) :
      MemLp (D W) 64 P.toMeasure ∧ eLpNorm (D W) 64 P.toMeasure ≤ ENNReal.ofReal K := by
    rw [heq W]
    exact ⟨hm.comp_measurePreserving hmp, (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmp).le.trans hn⟩
  exact ⟨htransfer F H₀.1.1 H₀.1.2, htransfer Ft H₀.2.1 H₀.2.2⟩

end SpontaneousStochasticity.Omit
