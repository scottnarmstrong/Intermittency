module

public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Cellprob.CurrentEstimate

/-! # The uniform polynomial growth bound on current cell constants -/

public section

namespace SpontaneousStochasticity.Current

open Cellprob Homogenization
open Interfaces.Oplimit
open scoped ENNReal

/-- On the cell event, both the cell factor and its square root are
bounded by one fixed multiple of the squared index. -/
theorem current_cellFactor_growth {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (M : ℕ+) {A : Set (ShellSequence d)}
    (hA : isCurrentsCellEvent hg M A) (j : OmegaReg d gamma) (hj : j.1 ∈ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ,
      let K := cellDyadicFactor hg j (originCube d M.val) i
      K < ⊤ ∧ Real.sqrt K.toReal ≤ K.toReal ∧ K.toReal ≤ B * (1 + (i : ℝ)) ^ 2 := by
  let K := cellDyadicFactor hg j (originCube d M.val)
  obtain ⟨hfin, _, hquad, _⟩ := hA j hj
  let C := ⨆ i : ℕ, K i / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun i => ⟨hfin i, ?_, ?_⟩⟩
  · have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have h1 : 1 ≤ (K i).toReal := (one_le_pow₀ hd).trans
      (cellprob_sq_dimension_le_dyadicFactor hg j (originCube d M.val) i (hfin i).ne)
    exact Real.sqrt_le_iff.mpr ⟨le_trans zero_le_one h1, le_self_pow₀ h1 (by decide)⟩
  · let scale := (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)
    have hs0 : scale ≠ 0 := by dsimp only [scale]; positivity
    have hsT : scale ≠ ⊤ := by dsimp only [scale]; finiteness
    have h := (ENNReal.div_le_iff hs0 hsT).mp (le_iSup
      (fun i : ℕ => K i / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) i)
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top hquad.ne hsT) h
    change (K i).toReal ≤ (C * scale).toReal at H
    simpa only [scale, ENNReal.toReal_mul, ENNReal.toReal_pow,
      show (1 + (i : ℝ≥0∞)).toReal = 1 + (i : ℝ) by
        rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.natCast_ne_top i),
          ENNReal.toReal_one, ENNReal.toReal_natCast]] using H

end SpontaneousStochasticity.Current
