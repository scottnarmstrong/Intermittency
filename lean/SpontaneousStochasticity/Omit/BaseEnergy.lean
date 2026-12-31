module

public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Fixed.IntegratedEnergy
import SpontaneousStochasticity.Energy.StationaryMoment
import Algsuperdiff.Section3.Cutoff.ShellIndependence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The two cutoff-gradient energies on the omission scales -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Fixed Interfaces.Energy Grad Diffstat Energy
open scoped ENNReal

private theorem omission_cutoff_sq_energy {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (ν σ : ℝ) (hνσ : 0 ≤ ν / σ)
    (Q : Set (Vec d)) (hQ : volume Q < ∞) (e : Vec d) (F H : ShellGradientL2 P) :
    let D (W : ShellGradientL2 P) (ω : ShellSequence d) := blockNormalizedEnergy ν σ Q (blockGradientRealization e W ω)
    (fun ω => D F ω ^ 2 + D H ω ^ 2) =ᵐ[P.toMeasure]
      fun ω => (ν / σ) * volumeAverage Q (fun x =>
        ‖HilbertVec.ofVec e + shellRealization F ω x‖ ^ 2 +
          ‖HilbertVec.ofVec e + shellRealization H ω x‖ ^ 2) := by
  intro D
  let η := volume.restrict Q
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr hQ.ne
  let G (W : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + W ω
  have hi (W : ShellGradientL2 P) :
      ∀ᵐ ω ∂P.toMeasure, Integrable (fun x => ‖shellRealization (G W) ω x‖ ^ 2) η := by
    have hg : MemLp (G W) 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp W)
    have hm : Measurable (G W) := measurable_const.add (Lp.stronglyMeasurable W).measurable
    filter_upwards [ae_memLp_two_shellRealization hP hm hg η] with ω hω
    exact (memLp_two_iff_integrable_sq_norm hω.aestronglyMeasurable).mp hω
  filter_upwards [hi F, hi H] with ω hF hH
  dsimp only [D]
  rw [block_normalized_energy_sq hνσ, block_normalized_energy_sq hνσ, ← mul_add]
  congr 1
  exact (volumeAverage_add hF hH).symm

/-- Both cutoff orientations have bounded order-64 energy on all scales
above the cutoff, with the diffusivity of that cutoff as normalization. -/
theorem exists_omission_cutoff_energy (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m n : ℤ), m ≤ n → ∀ e : Vec d, vecNormSq e = 1 →
        let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
        let F := stationaryCorrection hP hκ ν e
        let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let D (W : ShellGradientL2 P) (ω : ShellSequence d) :=
          blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n)) (blockGradientRealization e W ω)
        (MemLp (D F) 64 P.toMeasure ∧ eLpNorm (D F) 64 P.toMeasure ≤ ENNReal.ofReal K) ∧
          (MemLp (D H) 64 P.toMeasure ∧ eLpNorm (D H) 64 P.toMeasure ≤ ENNReal.ofReal K) := by
  obtain ⟨γ₀, hg₀, hg32, H⟩ := Fixed.fixedCutoffEnergyStmt_holds d cstar hcstar
  obtain ⟨C, hC, HC⟩ := H 128 (by norm_num)
  refine ⟨γ₀, Real.sqrt C, hg₀, hg32, Real.sqrt_pos.mpr hC, ?_⟩
  intro γ hγ hsmall P hP ν m n hmn e he hκ F H σ D
  let G : {x : MeasurableSpace (ShellSequence d) // x ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel _⟩
  let κ : ShellSequence d → Vec d → Mat d := fun ω x => Blocks.retainedShellSum m ∅ ∅ ω x
  have hfield : isFixedCutoffField γ m m κ G := by
    refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
    simp [κ]
  have hF := stationaryCorrection_spec hP hκ ν e
  have hH : IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e H := by
    have heq : (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) =
        fun ω => ν.1 • (1 : Mat d) + -κ ω 0 := by
      funext ω
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
    rw [heq]
    exact stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν e
  have hpair := HC γ hγ hsmall P hP ν m m κ G hfield e 0 he n hmn F H hF hH
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have hQ : volume Q < ∞ := by
    change volume (openCube (0 : Vec d) ((3 : ℝ) ^ n)) < ∞
    rw [Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_lt_top
  have hνσ : 0 ≤ ν.1 / σ := div_nonneg ν.2.le (effectiveDiffusivity P hP m ν).2.le
  have hai := omission_cutoff_sq_energy hP ν.1 σ hνσ Q hQ e F H
  rw [ENNReal.ofReal_ofNat] at hpair
  change eLpNorm (fun ω => ν.1 / σ * volumeAverage Q (fun x =>
    ‖HilbertVec.ofVec e + shellRealization F ω x‖ ^ 2 +
      ‖HilbertVec.ofVec e + shellRealization H ω x‖ ^ 2)) 128 P.toMeasure ≤ ENNReal.ofReal C at hpair
  rw [← eLpNorm_congr_ae hai] at hpair
  have hm (W : ShellGradientL2 P) := block_normalized_energy_aestronglyMeasurable hP ν.1 σ Q hQ e W
  have hF' := block_top_energy_of_square_sum _ (D F) (D H) (hm F) hC.le hpair
  have hH' := block_top_energy_of_square_sum _ (D H) (D F) (hm H) hC.le
    (by simpa only [add_comm] using hpair)
  exact ⟨⟨hF'.1.mono_exponent (by norm_num), (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans hF'.2⟩,
    ⟨hH'.1.mono_exponent (by norm_num), (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans hH'.2⟩⟩

end SpontaneousStochasticity.Omit
