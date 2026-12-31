module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.betaAt
public import AnomalousScaling.Frozen.Defs.residueScale
import AnomalousScaling.FirstOrder.Mean.Balance
import AnomalousScaling.FirstOrder.Mean.Expectation
import AnomalousScaling.FirstOrder.Mean.TwoLevelInput
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.TwoLevel.C.Main
import AnomalousScaling.FirstOrder.OneShellA.Sign

/-! # The mean of the coarse slope

AZ Theorem 3.15 (proof at 13:502–525), conditional on the statement of Theorem 9.2(a).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

/-- AZ Theorem 3.15, with the two-level remainder input of Theorem 9.2(a). -/
theorem coarse_slope_mean_of_if (hTwo : AnomalousScaling.Interfaces.TwoLevelAStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure =
        meanSlope M hs • (1 : Mat d) ∧
      |meanSlope M hs| ≤ ⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ∧
      (⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) ≤
        C * γ * blockLength κ γ ^ 4 ∧
      |(1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L| ≤ C * γ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Jexp, Hexp⟩ := coarse_slope_expectation_bound d hd cstar hcstar κ hκ
  obtain ⟨Jx, Hx⟩ := fo_oneShell_a d hd cstar hcstar κ hκ
  obtain ⟨CI, γI, hCI, hγI, HI⟩ := exists_innerMatrix_centered_moment d hcstar.1
  obtain ⟨δ, hδ, -, Hδ⟩ := Range.exists_block_length_threshold hκ.1 0
    (a := 1) (by norm_num) 9 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max 1 (max Jexp Jx), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨Cexp, γexp, hγexp, Hexp⟩ := Hexp J j J₀ (by omega) hj hJ₀
  obtain ⟨Cx, γx, hγx, Hx⟩ := Hx J j J₀ (by omega) hj hJ₀
  obtain ⟨Cr, γr, hCr, hγr, Hr⟩ := exists_mean_remainder_of_if (TwoLevel.two_level_c_of_if hTwo) d hd cstar κ hcstar hκ
    J j J₀ (by omega) (by omega)
  let γ₀ := min (min γexp γx) (min γI (min γr δ))
  have hγ₀ : 0 < γ₀ := lt_min (lt_min hγexp hγx) (lt_min hγI.1 (lt_min hγr hδ))
  let C := max Cexp 0 + (d : ℝ) * CI * max Cx 0 + Cr
  have hCcov : 0 ≤ (d : ℝ) * CI * max Cx 0 := by positivity
  have hCexp : Cexp ≤ C := by dsimp [C]; linarith only [le_max_left Cexp 0, hCcov, hCr]
  refine ⟨C, γ₀, hγ₀, ?_⟩
  intro γ hγ hsmall hγ256 M hM hR n r b hb m L L' hm hL hL' hs
  have hγexp' := (le_min_iff.1 (le_min_iff.1 hsmall).1).1
  have hγx' := (le_min_iff.1 (le_min_iff.1 hsmall).1).2
  have hγI' := (le_min_iff.1 (le_min_iff.1 hsmall).2).1
  have hγr' := (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 hsmall).2).2).1
  have hδ' := (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 hsmall).2).2).2
  obtain ⟨hint, hsup⟩ := Hexp γ hγ hγexp' hγ256 M hM hR n r b hb m L L' hm hL hL' hs
  have Hx := Hx γ hγ hγx' hγ256 M hM hR n r b hb m L L' hm hL hL' hs
  have HI := HI γ M hM hR hγI' L'
  have Hr := Hr γ hγ hγr' M hM hR n r b hb m L L' hm hL hL' hs
  refine ⟨hint, average_integral_coarseSlope_eq M hs hint, abs_meanSlope_le_iSup M hs,
    hsup.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCexp hγ.le) (by positivity)
  have hB (i : pairIndex d n L' L m) :
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (condSlope M hs i ω)) 2 (completedLaw M) ≤
        ENNReal.ofReal (max Cx 0 * γ * blockLength κ γ ^ 4) :=
    (Hx i).2.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have hmeas (i : pairIndex d n L' L m) : AEMeasurable (coarseSlope M hs i) M.P.toMeasure :=
    (measurable_osaG M hs i m).aemeasurable.congr (osaG_top_ae M hs i)
  have H := abs_coarseSlope_mean_balance_le M hd hcstar hM hR hs hint
    (A := CI * Real.sqrt γ) (B := max Cx 0 * γ * blockLength κ γ ^ 4) (K := CI) (E := Cr * γ)
    (by positivity) (by positivity)
    (fun i ↦ .of_forall (HI (latticePt n i.1.2)).1) (fun i ↦ (HI (latticePt n i.1.2)).2)
    hB (fun i a ↦ Hr i (hmeas i) a a)
  refine H.trans ?_
  have hκpos : 0 < κ := (show (0 : ℝ) < 2 / 3 by norm_num).trans hκ.1
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (by unfold blockLength; exact Int.ceil_nonneg (by positivity))
  have hh1 : (1 : ℝ) ≤ h := by
    have := Range.four_le_block_length hγ hγ256 hκ.1 hh
    exact_mod_cast (show 1 ≤ h by omega)
  have h9 : γ * (h : ℝ) ^ 9 ≤ 1 := by
    rw [← Real.rpow_natCast]
    simpa only [Real.rpow_one, Nat.cast_ofNat] using (Hδ γ hγ hδ' h hh).2
  have h8 : γ * (h : ℝ) ^ 8 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by norm_num : 8 ≤ 9)) hγ.le).trans h9
  have hpr : Real.sqrt γ * (blockLength κ γ : ℝ) ^ 4 ≤ 1 := by
    rw [← hh, Int.cast_natCast, ← sq_le_sq₀ (by positivity) zero_le_one,
      mul_pow, Real.sq_sqrt hγ.le, ← pow_mul]
    simpa only [show 4 * 2 = 8 by norm_num, one_pow] using h8
  calc
    _ = ((d : ℝ) * CI * max Cx 0 * γ) * (Real.sqrt γ * (blockLength κ γ : ℝ) ^ 4) + Cr * γ := by ring
    _ ≤ ((d : ℝ) * CI * max Cx 0 * γ) * 1 + Cr * γ :=
      add_le_add (mul_le_mul_of_nonneg_left hpr (mul_nonneg hCcov hγ.le)) le_rfl
    _ ≤ C * γ := by
      dsimp [C]
      rw [mul_one, add_mul, add_mul, add_assoc]
      exact le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) hγ.le)

end AnomalousScaling.FirstOrder
