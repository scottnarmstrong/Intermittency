module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
import AnomalousScaling.Frozen.tau_properties
import IntermittentField.Frozen.structureFn_almost_monotone
import IntermittentField.Frozen.structureFn_eq_structureFunction

/-! # Residues and the second-moment hypothesis for a block

Euclidean division places a block on its residue. The crossover estimate
gives AZ's almost monotonicity on that residue at order two.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- Decompose the block scale into its residue and step. Predecessor indices are integers,
as in `residueScale`. -/
theorem bkobj_residue {h : ℤ} (hh : 0 < h) {n m : ℤ} {j₀ j₁ : ℕ}
    (hm : n + 2 + j₁ * h ≤ m) :
    ∃ (r : Fin h.toNat) (b : ℕ), j₁ ≤ b ∧ m = residueScale n h r b ∧
      m - h = residueScale n h r ((b : ℤ) - 1) ∧
      m - h - j₀ * h = residueScale n h r ((b : ℤ) - 1 - j₀) := by
  let k := m - (n + 2)
  have hj : (j₁ : ℤ) ≤ k / h := (Int.le_ediv_iff_mul_le hh).2 (by dsimp [k]; omega)
  have hk : 0 ≤ k / h := (Int.natCast_nonneg j₁).trans hj
  have hr₀ := Int.emod_nonneg k hh.ne'
  have hrh := Int.emod_lt_of_pos k hh
  let r : Fin h.toNat := ⟨(k % h).toNat, by omega⟩
  let b := (k / h).toNat
  have hrc : ((r : ℕ) : ℤ) = k % h := Int.toNat_of_nonneg hr₀
  have hbc : (b : ℤ) = k / h := Int.toNat_of_nonneg hk
  have hsplit : (r : ℕ) + (b : ℤ) * h = k := by
    rw [hrc, hbc, mul_comm]
    exact Int.emod_add_mul_ediv k h
  refine ⟨r, b, by omega, ?_, ?_, ?_⟩
  · unfold residueScale
    dsimp [k] at hsplit
    omega
  · unfold residueScale
    rw [sub_mul, one_mul]
    dsimp [k] at hsplit
    omega
  · unfold residueScale
    rw [sub_mul, sub_mul, one_mul]
    dsimp [k] at hsplit
    omega

/-- Proposition 4.1(1) supplies AZ's `AlmostMonotone` at moment order and comparison
constant two for every residue and every step bound above the crossover. -/
theorem bkobj_almostMonotone (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    (2 : ℝ) ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (n : ℤ), nflat ≤ n → ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 →
    Book.Ch02.vecNorm e' = 1 → ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n e e' 2 κ r 2 b := by
  obtain ⟨c, γhat, C, Hstar, hc, hc₁, hγhat, hγhat₁, _, hHstar, hcross⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  refine ⟨c, γhat, Hstar, hc, hc₁, hγhat, hγhat₁, hHstar, ?_⟩
  intro R hR γ hγ hγle hH M hM hrot nflat hflat hp n hn e e' he he' r b
  have hγ₁ := hγle.trans hγhat₁
  have hratio := (tau_properties cstar hcstar γ ⟨hγ, hγ₁⟩ M.nu M.nu_pos).2.2.2
  obtain ⟨hfin, hmono, htwo⟩ := hcross R hR γ hγ hγle hH M hM hrot n
    ((hratio (show nflat + 2 ≤ n + 2 by omega)).trans hflat) 2 le_rfl hp e' he'
  let h := blockLength κ M.gamma
  have hEq : h = blockLength κ γ := congrArg (blockLength κ) hM.1
  have hh : 0 ≤ h := by
    unfold h blockLength
    exact Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  let s (a : ℕ) : ℤ := n + 2 + (r : ℕ) + a * h
  have hs (a : ℕ) : n + 2 ≤ s a := calc
    _ ≤ n + 2 + (r : ℕ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
    _ ≤ s a := le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hh)
  have hbridge (l : ℤ) (hl : n + 2 ≤ l) :=
    structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ₁⟩ M hM hrot n
      e e' he he' 2 le_rfl l hl
  intro a a' haa' _
  change 0 < structureFunction M n e e' 2 (s a) ∧
    structureFunction M n e e' 2 (s a) < ⊤ ∧
    structureFunction M n e e' 2 (s a) ≤ ENNReal.ofReal 2 * structureFunction M n e e' 2 (s a') ∧
    structureFunction M n e e' 2 (n + 2) ≤ ENNReal.ofReal 2 * structureFunction M n e e' 2 (s a')
  have hss : s a ≤ s a' := add_le_add_right
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 haa') hh) _
  have hdvd : blockLength κ γ ∣ s a' - s a := by
    rw [← hEq]
    refine ⟨(a' : ℤ) - a, ?_⟩
    dsimp [s]
    ring
  have hK := ENNReal.ofReal_le_ofReal htwo.le
  rw [← hbridge (s a) (hs a), ← hbridge (s a') (hs a'), ← hbridge (n + 2) le_rfl]
  refine ⟨(hfin _ _).1, (hfin _ _).2,
    (hmono _ _ (hs a) hss (Or.inl hdvd)).trans ?_,
    (hmono _ _ le_rfl (hs a') (Or.inr rfl)).trans ?_⟩ <;> gcongr

end IntermittentField
