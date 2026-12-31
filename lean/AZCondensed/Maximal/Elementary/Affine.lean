module

public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Frozen.Defs.solutionFun
public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Frozen.coeffField_isUniformlyElliptic
public import AZCondensed.Model.Basic.Domains
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Maximal.Elementary.Maximum
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy

/-! # The affine defect in terms of the homogenization error -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem affine_cutoff_symmPart (ν : ℝ) (j : ℤ) (ω : ℤ → ShellField d) (x : Vec d) :
    symmPart (coeffField ν j ω x) = ν • (1 : Mat d) := by
  classical
  unfold coeffField
  split_ifs with h
  · exact Cutoff.symmPart_coefficientCutoff ν j ⟨ω, h⟩ x
  · rw [RegCoeffField.constRegCoeffField_apply, symmPart_eq_smul_add_transpose]
    change (1 / 2 : ℝ) • (ν • (1 : Mat d) + (ν • (1 : Mat d)).transpose) = ν • 1
    rw [Matrix.transpose_smul, Matrix.transpose_one, ← add_smul, smul_smul]
    congr 1
    ring

/-- Lemma 6.1 (comparison). For small homogenization error the scaled oscillation of the affine
defect is bounded by the error times the affine slope. -/
theorem affine_solution_defect_of_inputs [NeZero d]
  (hcomparison : ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)),
      IsDivFormWeakSolutionOn a (cube y n) u 0 →
      IsWeaklyHarmonicOn (cube y n) v →
      HasZeroTraceDifferenceOn (cube y n) u v →
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad)
  (henergy : ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ ξ : Vec d,
      ∃ ha : IsUniformlyElliptic (cube y n) a,
      Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n)
        (solutionGrad (cube y n) ⟨(Model.cube_isDomain y n).1, (Model.cube_isDomain y n).2.1⟩ a ha ξ 0) ≤
        (1 + Real.sqrt (2 * homogenizationAtom (cube y n) a σ)) * Book.Ch02.vecNorm ξ)
  (hinherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
    (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
    (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
    (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
    (_hs : 0 < s) (_hst : s ≤ t)
    (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
    let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
    Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
      homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
      homogenizationError y l s a σ ≤
        (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    : ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (y : Vec d) (j : ℤ)
      (ξ : Vec d),
      let U := cube y j
      let a := coeffField M.nu j ω
      let σ := sigmaBar M j
      let F := solutionFun U ⟨(Model.cube_isDomain y j).1, (Model.cube_isDomain y j).2.1⟩ a
        (coeffField_isUniformlyElliptic M.nu_pos j ω (Model.cube_isDomain y j).2.1) ξ 0
      homogenizationError y j (1 / 16) a σ ≤ 1 →
      oscillationScaled j U (fun x ↦ F x - vecDot ξ x) ≤
        C * Book.Ch02.vecNorm ξ * homogenizationError y j (1 / 16) a σ := by
  obtain ⟨C, hC, HC⟩ := hcomparison
  refine ⟨C * (1 + Real.sqrt 2), by positivity, ?_⟩
  intro M ω y j ξ U a σ u he
  let ν := M.nu
  have hν : 0 < ν := M.nu_pos
  have hσ : 0 < σ := (Annealed.sigmaBar M j).2
  have ha := coeffField_isUniformlyElliptic M.nu_pos j ω (Model.cube_isDomain y j).2.1
  have hs : ∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d) :=
    Filter.Eventually.of_forall (affine_cutoff_symmPart ν j ω)
  have hU := affine_cube_domain y j
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let hD : IsOpen U ∧ Bornology.IsBounded U := ⟨hU.isOpen, hU.isBoundedDomain.isBounded⟩
  obtain ⟨w, hwf, hwg, hsol⟩ := affine_solution_rep hU hD a ha ξ
  let L := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ
  let F : H1Function U := L + w.toH1Function
  have hL (x) : L x = vecDot ξ x := H1Function.affineOnIsSobolevRegularDomain_apply _ _ _
  have hharm : IsWeaklyHarmonicOn U L :=
    isWeaklyHarmonicOn_of_grad_const (H1Function.affineOnIsSobolevRegularDomain_grad _ _)
  have htrace : HasZeroTraceDifferenceOn U F L := ⟨w, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hs' : ∀ᵐ x ∂volume.restrict U, a x + matTranspose (a x) = (2 * ν) • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [symmPart_eq_smul_add_transpose] at hx
    have hh := congrArg (fun A : Mat d ↦ (2 : ℝ) • A) hx
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using hh
  have hcmp := HC y j ν σ hν hσ a ha.1 hs' F L hsol hharm htrace
  obtain ⟨ha', hE⟩ := henergy y j ν σ hν hσ a ha.1 hs' ξ
  have hgrad : vectorNormalizedL2On U F.grad =
      vectorNormalizedL2On U (solutionGrad U hD a ha' ξ 0) := by
    unfold vectorNormalizedL2On normalizedL2On volumeAverage
    congr 2
    apply integral_congr_ae
    filter_upwards [hwg] with x hx
    rw [hx]
  have hi : (0 : Fin d → ℤ) ∈ cellIndex d j j := by
    rw [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.zero_apply, Int.cast_zero, show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, Pi.zero_apply]
    exact ⟨by linarith only [zpow_pos (show (0 : ℝ) < 3 by norm_num) j], by positivity⟩
  have hatom := (hinherit y j j le_rfl 0 hi a ha ν σ (1 / 16) (1 / 16)
    hν hσ (by norm_num) le_rfl hs).1
  simp only [Pi.zero_apply, Int.cast_zero, show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, add_zero] at hatom
  have hroot : Real.sqrt (2 * homogenizationAtom U a σ) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hatom.trans he)
  have henergy' : Real.sqrt (ν / σ) * vectorNormalizedL2On U F.grad ≤
      (1 + Real.sqrt 2) * Book.Ch02.vecNorm ξ := by
    rw [hgrad]
    exact hE.trans (mul_le_mul_of_nonneg_right (add_le_add_right hroot 1) (Book.Ch02.vecNorm_nonneg _))
  have hre : u =ᵐ[volume.restrict U] F.toFun := hwf.symm
  have hf : MemLp (fun x ↦ u x - vecDot ξ x) 2 (volume.restrict U) := by
    refine (F.memL2.sub L.memL2).ae_eq ?_
    filter_upwards [hre] with x hx
    change F x - L x = u x - vecDot ξ x
    rw [hx, hL]
  have hL2 : normalizedL2On U (fun x ↦ u x - vecDot ξ x) =
      normalizedL2On U (fun x ↦ F x - L x) := by
    unfold normalizedL2On volumeAverage
    congr 2
    apply integral_congr_ae
    filter_upwards [hre] with x hx
    rw [hx, hL]
  have hfin : volume U ≠ ⊤ := hU.isBoundedDomain.isBounded.measure_lt_top.ne
  have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos
    (hU.isOpen.measure_pos volume (Model.cube_isDomain y j).2.2).ne' hfin
  have hosc : oscillationScaled j U (fun x ↦ u x - vecDot ξ x) ≤
      (3 : ℝ) ^ (-j) * normalizedL2On U (fun x ↦ F x - L x) := by
    unfold oscillationScaled
    rw [← hL2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sub_zero] using normalizedL2On_sub_volumeAverage_le hU.isOpen.measurableSet
      hpos hfin (hf.integrable one_le_two) hf.integrable_sq 0
  have herror : 0 ≤ homogenizationError y j (1 / 16) a σ := Real.sqrt_nonneg _
  calc
    _ ≤ _ := hosc
    _ ≤ C * homogenizationError y j (1 / 16) a σ *
        (Real.sqrt (ν / σ) * vectorNormalizedL2On U F.grad) := by simpa only [mul_assoc] using hcmp
    _ ≤ C * homogenizationError y j (1 / 16) a σ *
        ((1 + Real.sqrt 2) * Book.Ch02.vecNorm ξ) :=
      mul_le_mul_of_nonneg_left henergy' (mul_nonneg hC.le herror)
    _ = _ := by ring

end AZCondensed.Maximal
