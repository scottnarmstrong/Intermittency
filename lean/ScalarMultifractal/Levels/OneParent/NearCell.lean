module

public import ScalarMultifractal.Levels.OneParent.Patch
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Levels.OneParent.UpperNorm

/-!
# A cell with energy near a surface

Source: `sections/07-levels.tex:120` (proof of Proposition 7.5, Step 5). If the coefficient tests and the bounds of
the supremum hold near one surface, a cell of scale `v` near the surface has an energy density at least `W^{-K}` times
that of `I`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The mean energy of a subcube. -/
theorem meanEnergy_le_of_subset [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {q c : Vec d} {i k : ℤ}
    (h : cube q i ⊆ cube c k) (hc : cube c k ⊆ cube 0 0) :
    meanEnergy M ω ξ q i ≤ ((3 : ℝ) ^ (k - i)) ^ d * meanEnergy M ω ξ c k := by
  have h1 : ∫ x in cube q i, energyDensity M ω ξ x ≤ ∫ x in cube c k, energyDensity M ω ξ x :=
    setIntegral_mono_set ((integrableOn_energyDensity M ω ξ).mono_set hc) (.of_forall fun x ↦ energyDensity_nonneg M ω ξ x) h.eventuallyLE
  have e : ((3 : ℝ) ^ (k - i)) ^ d * meanEnergy M ω ξ c k = (∫ x in cube c k, energyDensity M ω ξ x) / ((3 : ℝ) ^ i) ^ d := by
    rw [meanEnergy, zpow_sub₀ three_ne_zero, div_pow]
    field_simp
  rw [e, meanEnergy]
  gcongr

/-- **A cell with energy near one surface.** -/
theorem exists_near_cell (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ K : ℕ, ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ c : Vec d)
    (m j : ℕ), j ≤ m → cube c (4 - (m : ℤ)) ⊆ cube 0 0 → ∀ W E : ℝ, 3 ≤ W → 0 < E →
    1 + homogErrorS (1 / 32) 1 c (2 - (m : ℤ)) (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube c (2 - (m : ℤ))) (shellBand ω (2 - (m : ℤ)) 0)) (sigmaBar M (2 - (m : ℤ))) ≤ W →
    (∀ z ∈ nearCells c m j, 1 + homogErrorS (1 / 32) 1 (latticePt (boxScale d m) z) (boxScale d m + 1) (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (shellBand ω (boxScale d m + 1) 0))
        (sigmaBar M (boxScale d m + 1)) ≤ W) →
    (∀ z ∈ nearCells c m j, ∀ u : H1Function (cube (latticePt (boxScale d m) z) (boxScale d m + 1)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u 0 →
      ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
        |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
          W * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
            volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)) →
    sigmaBar M (2 - (m : ℤ)) ≤ W * sigmaBar M (boxScale d m + 1) → E ≤ W * meanEnergy M ω ξ c (-(m : ℤ)) →
    ∃ z : Fin d → ℤ, |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m ∧
      E ≤ W ^ K * meanEnergy M ω ξ (latticePt (boxScale d m) z) (boxScale d m) := by
  obtain ⟨C, hC, H⟩ := exists_meanEnergy_le_of_near d hd
  obtain ⟨k, hk⟩ := exists_le_pow C
  refine ⟨k + 11, fun M ω ξ c m j hj hc W E hW hE hWc hWz hB hσ hI ↦ ?_⟩
  by_contra! hcon
  have hW0 : 0 < W := by linarith
  have hσ0 : 0 < sigmaBar M (boxScale d m + 1) := (Annealed.sigmaBar M _).2
  have h := H M ω ξ c m j hj hc W W (E / W ^ (k + 11)) (by linarith) (by positivity) hWc hWz hB fun z hz ↦ by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (hcon z hz).le
  have h1 : meanEnergy M ω ξ c (-(m : ℤ)) ≤ W ^ k * W ^ 6 * W ^ 2 * W * (E / W ^ (k + 11)) := by
    refine h.trans ?_
    have h2 : sigmaBar M (2 - (m : ℤ)) / sigmaBar M (boxScale d m + 1) ≤ W := (div_le_iff₀ hσ0).2 hσ
    have h3 : 0 ≤ sigmaBar M (2 - (m : ℤ)) / sigmaBar M (boxScale d m + 1) := div_nonneg (Annealed.sigmaBar M _).2.le hσ0.le
    have := hk W hW
    gcongr
  have h2 : W * (W ^ k * W ^ 6 * W ^ 2 * W * (E / W ^ (k + 11))) = E / W := by
    field_simp
    ring
  have h3 : E ≤ E / W := hI.trans ((mul_le_mul_of_nonneg_left h1 hW0.le).trans_eq h2)
  rw [le_div_iff₀ hW0] at h3
  nlinarith

end ScalarMultifractal.Levels.OneParent
