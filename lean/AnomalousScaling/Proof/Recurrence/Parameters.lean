module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.Defs.sideCube
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Step.Tau.Basic
import Mathlib.Tactic.Linarith

/-! # Range, clock and almost-monotonicity estimates for Proposition 4.1 -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Proof

theorem recurrence_blockLength_range {κ c γ₀ γ p : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < c)
    (hc1 : c ≤ 1) (hγ₀ : γ₀ ≤ 1 / 256) (hr : (γ, p) ∈ admissibleRange κ c γ₀) :
    let h := (blockLength κ γ).toNat
    (h : ℤ) = blockLength κ γ ∧ 4 ≤ h ∧ p ^ 2 * γ * h ≤ c ^ 2 ∧
      p ^ 2 * γ ≤ 1 ∧ p * Real.sqrt γ ≤ 1 ∧ (p + 5) * γ ≤ 1 := by
  obtain ⟨hγ, hγle, hp, hr⟩ := hr
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    ((Int.le_ceil _).trans' (show 0 ≤ κ * |Real.logb 3 γ| by
      exact mul_nonneg (by linarith) (abs_nonneg _)) |> fun h0 ↦ by
        exact_mod_cast h0)
  have h4 : 4 ≤ h := Range.four_le_block_length hγ (hγle.trans hγ₀) hκ hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hr' : p ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by rwa [hhR] at hr
  have hpos : 0 < γ * (h : ℝ) := mul_pos hγ (by linarith)
  have hmul : p * Real.sqrt (γ * h) ≤ c := by
    refine (mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_one]
  have hsquare := pow_le_pow_left₀ (show 0 ≤ p * Real.sqrt (γ * h) by positivity) hmul 2
  rw [mul_pow, Real.sq_sqrt hpos.le, ← mul_assoc] at hsquare
  have hpγ : p ^ 2 * γ ≤ 1 :=
    ((le_mul_of_one_le_right (mul_nonneg (sq_nonneg p) hγ.le) hh1).trans hsquare).trans
      (pow_le_one₀ hc.le hc1)
  have hsqrt : p * Real.sqrt γ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hγ.le, one_pow]
    exact hpγ
  have hp5 : (p + 5) * γ ≤ 1 := by
    have hab := mul_le_mul_of_nonneg_right (show p ≤ p ^ 2 / 2 by nlinarith only [hp]) hγ.le
    have hγmax := hγle.trans hγ₀
    linarith only [hab, hpγ, hγmax]
  exact ⟨hh, h4, hsquare, hpγ, hsqrt, hp5⟩

theorem recurrence_tau_nonneg (ν γ cstar : ℝ) (hγ : 0 < γ) (hcstar : 0 < cstar)
    (L : ℤ) (h : ℕ) :
    0 ≤ tau ν γ cstar L h := by
  have hτ := Tau.tau_bounds (ν := ν) (ϱ := molecularRatio ν γ cstar) (τ := tau ν γ cstar)
    hcstar hγ (fun _ ↦ rfl) (fun _ _ ↦ rfl) L h
  have hρ : 0 ≤ molecularRatio ν γ cstar L := by
    unfold molecularRatio
    positivity
  exact (div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) hγ.le)
    (Nat.cast_nonneg _)) (by linarith)).trans hτ.1

theorem recurrence_almostMonotone_bounds {d : ℕ} (M : ABKModel d)
    {n L' L : ℤ} {e e' : Vec d} {p κ : ℝ}
    (r : Fin (blockLength κ M.gamma).toNat) {b j : ℕ} (hb : j + 1 ≤ b)
    (hAM : AlmostMonotone M n e e' p κ r 2 (b - 1))
    (hL : L = residueScale n (blockLength κ M.gamma) r (b - 1))
    (hL' : L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j)) :
    structureFunction M n e e' p L < ⊤ ∧ structureFunction M n e e' p L' < ⊤ ∧
    (structureFunction M n e e' p L').toReal ≤ 2 * (structureFunction M n e e' p L).toReal := by
  have h1 := hAM (b - 1) (b - 1) le_rfl le_rfl
  have h2 := hAM (b - 1 - j) (b - 1) (Nat.sub_le ..) le_rfl
  have h₁ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
  have h₂ : ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j := by omega
  rw [residueScale] at hL hL'
  rw [h₁, ← hL] at h1
  rw [h₁, h₂, ← hL, ← hL'] at h2
  refine ⟨h1.2.1, h2.2.1, ?_⟩
  have hfin : ENNReal.ofReal 2 * structureFunction M n e e' p L ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.2.1).ne
  have hreal := ENNReal.toReal_mono hfin h2.2.2.1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hreal
  exact hreal

private theorem freshMatrix_domain_congr {d : ℕ} (M : ABKModel d) (x : Vec d) (m : ℤ)
    (g : ℕ) {D E : Set (Vec d)} (h : D = E)
    (hD : MeasurableSet D ∧ D ⊆ cube x m ∧ 0 < volume D)
    (hE : MeasurableSet E ∧ E ⊆ cube x m ∧ 0 < volume E) :
    freshMatrix M x m g D hD = freshMatrix M x m g E hE := by
  subst E
  rfl

theorem recurrence_freshMatrix_eq_blockFresh {d : ℕ} {n L' L m : ℤ} (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (g : ℕ)
    (hg : (m - L).toNat = g)
    (h : sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2)) = cube (latticePt n i.1.1) (L - 2))
    (hQ : MeasurableSet (sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2))) ∧
      sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2)) ⊆ cube (latticePt n 0) m ∧
      0 < volume (sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2)))) :
    freshMatrix M (latticePt n 0) m g (sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2))) hQ =
      blockFresh M hs i := by
  unfold blockFresh
  rw [hg]
  exact freshMatrix_domain_congr M _ m g h hQ _

end AnomalousScaling.Proof
