module

public import SpontaneousStochasticity.Energygood.CutoffAgreement
import SpontaneousStochasticity.DefectTail.Enlarged
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import Algsuperdiff.Section4.Support.FluxCorrectedTwoScaleCarrier
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Translation
import SpontaneousStochasticity.Gridholder.ABK

/-! # The uniform signed local defect tail -/

public section

namespace SpontaneousStochasticity.Energygood

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Energygood
open scoped ENNReal

private theorem translateCube_zero_block {d : ℕ} (Q : TriadicCube d) :
    translateCube (0 : Fin d → ℤ) Q = Q := by
  cases Q
  simp [translateCube]

private theorem descendantShift_zero_block {d : ℕ} (l : ℕ) :
    descendantTranslationShift l (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [descendantTranslationShift]

/-- At the parent cube, agreement of coefficients on the parent yields
agreement of the defect, by locality on each descendant. -/
theorem blockDefect_eq_of_agree {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F G : TriadicCoeffFamily d) (σ : ℝ)
    (h : ∀ R : TriadicCube d, openCubeSet R ⊆ openCubeSet Q →
      CoeffOn.AEEq (F.coeffOn R) (G.coeffOn R)) :
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) F (scalarMatrix σ) =
      HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) G (scalarMatrix σ) := by
  have he := HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
    F G 0 Q (1 / 32) .infinity (.finite 2) (scalarMatrix σ) (fun l R hR => by
      rw [descendantShift_zero_block, translateCube_zero_block]
      exact normalizedBlockResponseMax_congr_of_aeeq R _
        (h R (openCubeSet_subset_of_mem_descendantsAtScale
          (sub_le_self _ (Int.natCast_nonneg l)) hR)))
  simpa only [translateCube_zero_block] using he

/-- Identify the two local defects with the defects of the signed ABK
cutoff on the enlarged origin cube. -/
theorem blockLocalDefect_eq_cutoff {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : CutoffSample d) (adjoint : Bool) :
    let M := CoarseObservables.cutoffABKModel P hP ν
    let ω' := if adjoint then negateCutoffSample ω else ω
    let σ : ℝ := effectiveDiffusivity P hP m ν
    blockLocalDefect ν σ m (m + 3) adjoint ω.1 =
      HomogenizationErrorOnCube (originCube d (m + 3)) (1 / 32) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m ω') (scalarMatrix σ) := by
  let Q := originCube d (m + 3)
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
  let : CompactSpace (closure U) := Pairing.compactSpace_pairingCubeClosure 0 (m + 3)
  have hU : openCubeSet Q = U :=
    (cubeSetAt_zero_eq_openCubeSet (d := d) (m + 3)).symm.trans
      (Gridholder.gridholder_cubeSetAt_eq_openCube 0 (m + 3))
  intro M ω' σ
  unfold blockLocalDefect
  refine blockDefect_eq_of_agree Q _ _ σ fun R hR => ?_
  change (∀ᵐ x ∂volumeMeasureOn (openCubeSet R), _ = _)
  filter_upwards [ae_restrict_mem (measurableSet_openCubeSet R)] with x hx
  have hxU : x ∈ U := hU ▸ hR hx
  have hxκ : (blockLocalSkew m ω.1).1 x = cutoff m ω x :=
    (blockLocalSkew_eq_localCutoff m ω.1 hxU).trans
      (CoarseObservables.localCutoff_eq_abk_cutoff U m ω ⟨x, subset_closure hxU⟩)
  let κ := blockLocalSkew m ω.1
  cases adjoint with
  | false =>
    change (ν : ℝ) • (1 : Mat d) + κ.1 (x + 0) = coefficientCutoff M.nu m ω x
    rw [add_zero, hxκ, coefficientCutoff_apply]
    rfl
  | true =>
    change (ν : ℝ) • (1 : Mat d) + (κ.1 (x + 0)).transpose =
      coefficientCutoff M.nu m (negateCutoffSample ω) x
    rw [add_zero, hxκ, coefficientCutoff_negateCutoffSample_eq_adjoint]
    change _ = (coefficientCutoff M.nu m ω x).transpose
    rw [coefficientCutoff_apply, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    rfl

private theorem block_translateCutoffSample_zero {d : ℕ} (ω : CutoffSample d) :
    translateCutoffSample 0 ω = ω := by
  apply Subtype.ext
  rw [translateCutoffSample_val]
  funext k
  apply Algsuperdiff.Frozen.Assumptions.ShellField.ext
  intro x
  simp [Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence_apply]

/-- Uniform in the tolerance in `(0,1]`, the signed local cutoff defect
fails with probability at most a dimension-dependent prefactor times
`exp(-c η²/γ)`, as in sections/06-rate.tex:156. -/
theorem block_uniform_defect_tail {d : ℕ} [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ c C : ℝ, 0 < γ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (η : ℝ), 0 < η → η ≤ 1 →
      let σ : ℝ := effectiveDiffusivity P hP m ν
      P.toMeasure {ω | η < max (blockLocalDefect ν σ m (m + 3) false ω)
        (blockLocalDefect ν σ m (m + 3) true ω)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * η ^ (2 : ℕ) / γ))) := by
  obtain ⟨γ₀, c, hγ₀, hc, htail⟩ :=
    SpontaneousStochasticity.DefectTail.signed_cutoff_defect_tail (d := d) hcstar
  let C : ℝ := 4 * Real.exp 1 * 3 ^ (3 * d)
  refine ⟨γ₀, c, C, hγ₀, hc, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m η hη hη₁ σ
  obtain ⟨a, _, ha, htail⟩ := htail η hη
  let M := CoarseObservables.cutoffABKModel P hP ν
  let Q := originCube d (m + 3)
  let E (ω : CutoffSample d) := HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
    (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ)
  let B : Set (ShellSequence d) := (Subtype.val : CutoffSample d → ShellSequence d) ''
    {ω | ω.1 ∈ OmegaReg d γ ∧ η < max (E ω) (E (negateCutoffSample ω))}
  have hB : P.toMeasure.real B ≤ C * Real.exp (-(a / γ)) := by
    have hσ : Observable.isotropicComparatorMatrix (d := d)
        (effectiveDiffusivity P hP m ν) = scalarMatrix σ := rfl
    simpa only [B, E, M, Q, C, block_translateCutoffSample_zero, hσ] using
      htail hsmall P hP ν m (0 : Vec d)
  let A : Set (ShellSequence d) := {ω | η < max (blockLocalDefect ν σ m (m + 3) false ω)
    (blockLocalDefect ν σ m (m + 3) true ω)}
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  have hAB : A ≤ᵐ[P.toMeasure] B := by
    filter_upwards [hreg] with ω hω hωA
    let ω₀ := Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hω⟩
    refine ⟨ω₀, ⟨hω, ?_⟩, rfl⟩
    have h₁ : blockLocalDefect ν σ m (m + 3) false ω = E ω₀ :=
      blockLocalDefect_eq_cutoff P hP ν m ω₀ false
    have h₂ : blockLocalDefect ν σ m (m + 3) true ω = E (negateCutoffSample ω₀) :=
      blockLocalDefect_eq_cutoff P hP ν m ω₀ true
    change η < max _ _ at hωA
    rwa [h₁, h₂] at hωA
  change P.toMeasure A ≤ _
  refine (measure_mono_ae hAB).trans ?_
  rw [← ofReal_measureReal (measure_ne_top P.toMeasure B)]
  exact ENNReal.ofReal_le_ofReal (hB.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right (ha hη₁) hγ.le))) (by positivity)))

end SpontaneousStochasticity.Energygood
