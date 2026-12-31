module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairIndex
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.meanFactor
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Proof.Recurrence.Cells
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Objects.Scales

/-! # The mean of the coarse slope (Theorem 4.3(5))

`sections/03-block.tex:70` (Step 1): AZ Theorem 3.15 (`coarse_slope_mean`) on `bkobjSig`, with
`meanFactor M s = 1 + β_s`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

/-- Theorem 4.3(5): the coarse slope `Σ_i` is integrable, its mean is at most `C γ h⁴`, and the
average of the means is `μ I` with `b_{L'} μ ≈ b_m − b_L`. -/
theorem bkfac_mean (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      (∀ i ∈ pairIndex d nflat L' L m,
        Integrable (bkobjSig M m L L' (latticePt nflat i.1, latticePt nflat i.2)) M.P.toMeasure ∧
        Book.Ch02.matrixOperatorNorm
            (∫ ω, bkobjSig M m L L' (latticePt nflat i.1, latticePt nflat i.2) ω ∂M.P.toMeasure) ≤
          C * γ * h ^ 4) ∧
      ∃ μ : ℝ, ((Nat.card (pairIndex d nflat L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d nflat L' L m,
            ∫ ω, bkobjSig M m L L' (latticePt nflat i.1.1, latticePt nflat i.1.2) ω
              ∂M.P.toMeasure) = μ • (1 : Mat d) ∧
        |meanFactor M L' * μ - (meanFactor M m - meanFactor M L)| ≤ C * γ := by
  obtain ⟨J₁, hJ⟩ := coarse_slope_mean d hd cstar hcstar κ hκ
  refine ⟨1, le_rfl, J₁, fun J j₀ j₁ hJ₁ _ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₁, hγ₁, hmain⟩ := hJ J j₀ j₁ hJ₁ hj₀ hj₁
  obtain ⟨γ₂, hγ₂, hγ₂1, hth⟩ := bkfac_threshold hκ.1 one_pos
  refine ⟨C, min (min γ₁ γ₂) (1 / 256), lt_min (lt_min hγ₁ hγ₂) (by norm_num),
    fun R _ γ hγ hγle _ M hM hrot nflat _ m hm ↦ ?_⟩
  have hγM : M.gamma = γ := hM.1
  subst hγM
  have hγ₁' : M.gamma ≤ γ₁ := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ₂' : M.gamma ≤ γ₂ := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ256 := hγle.trans (min_le_right _ _)
  obtain ⟨hh, -⟩ := hth M.gamma hγ hγ₂'
  obtain ⟨r, b, hb, hmr, hL, hL'⟩ := bkobj_residue (j₀ := j₀) hh hm
  have hs := bkfac_scale_le hh.le (by omega : j₀ + 1 ≤ j₁) hm
  intro h L L'
  obtain ⟨hint, hmean, -, hbound, hβ⟩ :=
    hmain M.gamma hγ hγ₁' hγ256 M hM hrot nflat r b hb m L L' hmr hL hL' hs
  have hSig (i : pairIndex d nflat L' L m) :
      bkobjSig M m L L' (latticePt nflat i.1.1, latticePt nflat i.1.2) = coarseSlope M hs i :=
    bkobj_eq_coarseSlope M hs i
  refine ⟨fun i hi ↦ ?_, meanSlope M hs, ?_, ?_⟩
  · have e : bkobjSig M m L L' (latticePt nflat i.1, latticePt nflat i.2) = coarseSlope M hs ⟨i, hi⟩ :=
      hSig ⟨i, hi⟩
    rw [e]
    have := AnomalousScaling.Proof.finite_pairIndex d nflat L' L m
    exact ⟨hint _, (le_ciSup (Set.finite_range _).bddAbove (⟨i, hi⟩ : pairIndex d nflat L' L m)).trans
      hbound⟩
  · simpa only [hSig] using hmean
  · simp only [meanFactor]
    convert hβ using 2
    ring

end IntermittentField
