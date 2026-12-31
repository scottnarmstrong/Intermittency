module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Fixed.Membership
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Grad.EffectiveConductivity
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Ergodic.ShellStationarity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The cutoff ellipticity factor in the forced energy estimate -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks Interfaces.Fixed
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff CoarseObservables
open scoped ENNReal

/-- The order-q=1 caps at index 3/16 follow directly from the
relative cutoff ellipticity at the smaller index 1/32. -/
theorem reinsertion_cutoff_caccioppoli_caps {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (σ : {v : ℝ // 0 < v}) :
    let M := 1 + relativeCoarseEllipticity Q a (1 / 32) σ
    1 ≤ M ∧ LambdaS Q (3 / 16) a ≤ M * σ.1 ∧ (lambdaS Q (3 / 16) a)⁻¹ ≤ M * σ.1⁻¹ := by
  intro M
  let U := (σ : ℝ)⁻¹ * LambdaSq Q (1 / 32) (.finite 1) a
  let L := (σ : ℝ) * (lambdaSq Q (1 / 32) (.finite 1) a)⁻¹
  have hU : 0 ≤ U := mul_nonneg (inv_nonneg.mpr σ.2.le)
    (LambdaSq_finite_nonneg Q a (by norm_num) (by norm_num))
  have hL : 0 ≤ L := mul_nonneg σ.2.le
    (inv_nonneg.mpr (lambdaSq_finite_nonneg Q a (by norm_num) (by norm_num)))
  have hUM : U ≤ M := by change U ≤ 1 + (U + L); linarith only [hL]
  have hLM : L ≤ M := by change L ≤ 1 + (U + L); linarith only [hU]
  refine ⟨le_add_of_nonneg_right (add_nonneg hU hL), ?_, ?_⟩
  · have H := mul_le_mul_of_nonneg_right hUM σ.2.le
    have hUσ : U * σ.1 = LambdaSq Q (1 / 32) (.finite 1) a := by
      dsimp only [U]
      field_simp [σ.2.ne']
    rw [hUσ] at H
    exact (LambdaSq_finite_antitone Q a (by norm_num) (by norm_num : (1 / 32 : ℝ) < 3 / 16)
      (by norm_num : (1 : ℝ) ≤ 1)).trans H
  · have H := mul_le_mul_of_nonneg_right hLM (inv_nonneg.mpr σ.2.le)
    have hLσ : L * σ.1⁻¹ = (lambdaSq Q (1 / 32) (.finite 1) a)⁻¹ := by
      dsimp only [L]
      field_simp [σ.2.ne']
    rw [hLσ] at H
    exact (inv_anti₀ (lambdaSq_finite_pos Q a (by norm_num) (by norm_num))
      (lambdaSq_finite_mono Q a (by norm_num) (by norm_num : (1 / 32 : ℝ) < 3 / 16)
        (by norm_num : (1 : ℝ) ≤ 1))).trans H

/-- The order-forty moment of the squared Caccioppoli factor is uniform
over the active fixed cutoff and every translated observation center. -/
theorem exists_reinsertion_cutoff_caccioppoli_moment (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP m
    let a (ω : ShellSequence d) := Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)
    let σ := effectiveDiffusivity P hP m ν
    let Q := originCube d (m + 2)
    let M (ω : ShellSequence d) := 1 + relativeCoarseEllipticity Q (a ω) (1 / 32) σ
    let S (ω : ShellSequence d) := M ω ^ 2
    MemLp S 40 P.toMeasure ∧ eLpNorm S 40 P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨A₁, c, α, B, γ₀, Cp, nδ, _, hdefect, hγ₀, h32, H⟩ := Fixed.fixedCutoffIStmt_holds d cstar hcstar
  obtain ⟨_, _, _, hCp, HD⟩ := hdefect
  have hCp80 : 0 < Cp 80 := hCp 80 (by norm_num)
  refine ⟨(1 + Cp 80) ^ 2, γ₀, by positivity, hγ₀, h32, ?_⟩
  intro γ hg hγ P hP ν m z hκ a σ Q M S
  let κ : ShellSequence d → Vec d → Mat d := fun ω x => retainedShellSum m ∅ ∅ ω x
  let G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel _⟩
  have hIs : isFixedCutoffField γ m m κ G := by
    refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
    simp only [Bool.false_eq_true, ite_false, one_smul, κ]
  have hclass := (H γ hg hγ P hP ν m m κ G hIs).1
  have heff := Grad.retainedCutoff_shellEffectiveConductivity_eq hP m ν
  dsimp only at heff
  have hσ : 0 < Grad.shellEffectiveConductivity (Grad.shellSkewCoeffLaw P ν hκ) := heff.symm ▸ σ.2
  have heσ : (⟨Grad.shellEffectiveConductivity (Grad.shellSkewCoeffLaw P ν hκ), hσ⟩ :
      {v : ℝ // 0 < v}) = σ := Subtype.ext heff
  have hn := ((HD γ cstar P hP κ ν m).1 80 (by norm_num)).1 hclass hκ hσ (m + 2) (by omega) z
  dsimp only at hn
  let R (ω : ShellSequence d) := relativeCoarseEllipticity Q (a ω) (1 / 32) σ
  have hRn : eLpNorm R 80 P.toMeasure ≤ ENNReal.ofReal (Cp 80) := by
    simpa only [heσ, ENNReal.ofReal_ofNat] using hn.2.1
  have hR : MemLp R 80 P.toMeasure := memLp_iff.mpr (hRn.trans_lt ENNReal.ofReal_lt_top)
  have hM : MemLp M 80 P.toMeasure := (memLp_const (1 : ℝ)).add hR
  have hMn : eLpNorm M 80 P.toMeasure ≤ ENNReal.ofReal (1 + Cp 80) := by
    rw [ENNReal.ofReal_add zero_le_one hCp80.le, ENNReal.ofReal_one]
    change eLpNorm ((fun _ : ShellSequence d => (1 : ℝ)) + R) 80 P.toMeasure ≤ _
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    have h1 : eLpNorm (fun _ : ShellSequence d => (1 : ℝ)) 80 P.toMeasure = 1 := by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, enorm_one]
    rw [h1]
    exact add_le_add_right hRn _
  let : ENNReal.HolderTriple 80 80 40 := by
    have hT : (80 : ℝ).HolderTriple 80 40 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using hT.ennrealOfReal
  have hS : S = M • M := by funext ω; exact pow_two _
  rw [hS]
  refine ⟨hM.smul hM, (eLpNorm_smul_le_mul_eLpNorm (p := 80) (q := 80) (r := 40)
    hM.aestronglyMeasurable hM.aestronglyMeasurable).trans ?_⟩
  rw [pow_two, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' hMn hMn

end SpontaneousStochasticity.Reinsert
