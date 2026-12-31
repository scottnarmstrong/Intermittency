module

public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Cellprob.CellEvent
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The subcritical cell cost on a fixed viscosity subsequence -/

public section

namespace SpontaneousStochasticity.Domain

open Cellprob Filter Homogenization Homogenization.Book.Ch02
open Interfaces.Oplimit
open scoped ENNReal Topology

/-- On the cell event, for a fixed cube and exponent increment, choose one
viscosity subsequence before any resolvent data. The cost bound holds for
every descendant and both signs. -/
theorem domain_cell_subsequence {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (M : ℕ+) {A : Set (ShellSequence d)} (hA : isCurrentsCellEvent hg M A) (hs : s.1 ∈ A)
    (eta : ℝ) (heta : 0 < eta) :
    let Q := originCube d (M : ℤ)
    ∃ (indices : ℕ → ℕ) (K : ℝ), StrictMono indices ∧ 1 ≤ K ∧
      Tendsto (fun n => cellDyadicViscosity (indices n)) atTop
        (comap Subtype.val (𝓝[Set.Ioi 0] (0 : ℝ))) ∧
      ∀ n l : ℕ, ∀ R ∈ descendantsAtDepth Q l, ∀ reverse : Bool,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (Cellpair.anchoredCellCoeff hg s (cubeDomain R) (cellDyadicViscosity (indices n)) reverse)) ≤
          K * cubeScaleFactor R ^ (-(gamma + eta)) := by
  intro Q
  obtain ⟨B, indices, hB, hmono, hb⟩ :=
    cellprob_bounded_dyadic_subsequence ((hA s hs).2.2.2 eta heta)
  have hB1 : 1 ≤ B := le_sup_left.trans (hb 0)
  have ht : Tendsto cellDyadicViscosity atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    rw [tendsto_comap_iff]
    change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] (0 : ℝ))
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨indices, B.toReal, hmono, ?_, ht.comp hmono.tendsto_atTop, ?_⟩
  · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hB.ne hB1
  intro n l R hR reverse
  let r := cubeScaleFactor R
  let b := matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
    (Cellpair.anchoredCellCoeff hg s (cubeDomain R) (cellDyadicViscosity (indices n)) reverse))
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  have hb₀ : 0 ≤ b := norm_nonneg _
  have hweight : ENNReal.ofReal (r ^ (gamma + eta) * b) ≤ B := by
    refine le_trans ?_ (hb n)
    apply le_trans _ le_sup_right
    refine le_iSup_of_le (⟨l, ⟨R, hR⟩⟩ : CellIndex Q) ?_
    exact le_iSup (fun rev : Bool => ENNReal.ofReal (r ^ (gamma + eta) *
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
        (Cellpair.anchoredCellCoeff hg s (cubeDomain R) (cellDyadicViscosity (indices n)) rev)))) reverse
  have hreal : r ^ (gamma + eta) * b ≤ B.toReal := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hr.le _) hb₀)] using
      ENNReal.toReal_mono hB.ne hweight
  change b ≤ B.toReal * r ^ (-(gamma + eta))
  rw [Real.rpow_neg hr.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).2 ((mul_comm _ _).trans_le hreal)

end SpontaneousStochasticity.Domain
