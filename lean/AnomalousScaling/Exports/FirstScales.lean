module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Frozen.tau_properties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first scales of a residue

AZ (e.pf.first), `sections/04-proof.tex:151-154`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Exports

/-- **AZ (4.6)**, `e.pf.first`: comparison of the structure functions at the first `J₀` scales of a
residue. The hypothesis `hfirst` is hypothesis (i) of Lemma 4.2, the conclusion of Proposition 3.9
with the constant `C`. -/
theorem firstScales_log_comparison {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (n : ℤ) (e e' : Vec d) {p : ℝ} (hp : 2 ≤ p)
    (r : Fin (blockLength κ M.gamma).toNat) {J₀ : ℕ} {C : ℝ}
    (hfirst : ∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      0 < structureFunction M n e e' p (n + 2 + g) ∧
      structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
      |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ)
    {a a' : ℕ} (haa' : a ≤ a') (ha' : a' < J₀) :
    let x : ℕ → ℝ≥0∞ := fun b ↦
      structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b)
    0 < x a ∧ x a < ⊤ ∧ 0 < x a' ∧ x a' < ⊤ ∧
      -(2 * C * p * Real.sqrt γ) ≤ Real.log ((x a').toReal / (x a).toReal) ∧
      Real.log ((x a').toReal / (x a).toReal) ≤
        ((a' : ℝ) - a) * Real.log 3 * growthExponent d p * γ * blockLength κ γ +
          2 * C * p * Real.sqrt γ ∧
      -(C * p * Real.sqrt γ) ≤
        Real.log ((x a').toReal / (structureFunction M n e e' p (n + 2)).toReal) := by
  intro x
  let h := (blockLength κ γ).toNat
  have hhr : (r : ℕ) < h := by simpa only [h, hM.1] using r.isLt
  have hhγ : blockLength κ γ = (h : ℤ) := by dsimp only [h] at hhr ⊢; omega
  let g : ℕ → ℕ := fun b ↦ (r : ℕ) + b * h
  have hscale (b : ℕ) :
      residueScale n (blockLength κ M.gamma) r b = n + 2 + (g b : ℤ) := by
    simp only [residueScale, hM.1, hhγ, g, Nat.cast_add, Nat.cast_mul]
    ring
  have hg (b : ℕ) (hb : b < J₀) : (g b : ℤ) ≤ J₀ * blockLength κ γ := by
    have : g b ≤ J₀ * h := calc
      g b ≤ (b + 1) * h := by dsimp only [g]; rw [Nat.add_mul, one_mul]; omega
      _ ≤ J₀ * h := Nat.mul_le_mul_right h hb
    rw [hhγ]
    exact_mod_cast this
  obtain ⟨hτadd, hτbd, -, -⟩ := tau_properties cstar hcstar γ hγ M.nu M.nu_pos
  have hτ₀ (l : ℤ) (k : ℕ) : 0 ≤ tau M.nu γ cstar l k := by
    refine (div_nonneg ?_ ?_).trans (hτbd l k).1
    · have := hγ.1
      have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
      positivity
    · have : 0 ≤ molecularRatio M.nu γ cstar l := by
        have := hγ.1
        have := hcstar.1
        unfold molecularRatio
        positivity
      linarith only [this]
  have hA : 0 ≤ growthExponent d p := by
    have : 0 ≤ p := by linarith only [hp]
    unfold growthExponent
    positivity
  obtain ⟨hpos, hfin, herr⟩ := hfirst _ (hg a (haa'.trans_lt ha'))
  obtain ⟨hpos', hfin', herr'⟩ := hfirst _ (hg a' ha')
  obtain ⟨hpos₀, hfin₀, -⟩ := hfirst 0 (by rw [hhγ]; positivity)
  simp only [Nat.cast_zero, add_zero] at hpos₀ hfin₀
  dsimp only [x]
  rw [hscale a, hscale a']
  refine ⟨hpos, hfin, hpos', hfin', ?_⟩
  have hS := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  have hS' := (ENNReal.toReal_pos hpos'.ne' hfin'.ne).ne'
  have hS₀ := (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne).ne'
  have hsplit : g a' = g a + (a' - a) * h := by
    dsimp only [g]
    rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' haa']
  have hτ := hτadd (n + 2) (g a) ((a' - a) * h)
  rw [← hsplit] at hτ
  have hlo := mul_nonneg hA (hτ₀ (n + 2 + (g a : ℤ)) ((a' - a) * h))
  have hhi := mul_le_mul_of_nonneg_left (hτbd (n + 2 + (g a : ℤ)) ((a' - a) * h)).2 hA
  have hcast : (((a' - a) * h : ℕ) : ℝ) = ((a' : ℝ) - a) * h := by
    rw [Nat.cast_mul, Nat.cast_sub haa']
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by rw [hhγ, Int.cast_natCast]
  rw [hcast] at hhi
  rw [Real.log_div hS' hS, hhR]
  rw [Real.log_div hS hS₀] at herr
  rw [Real.log_div hS' hS₀] at herr' ⊢
  have h₁ := abs_le.mp herr
  have h₂ := abs_le.mp herr'
  rw [hτ, mul_add] at h₂
  have h₀ := mul_nonneg hA (hτ₀ (n + 2) (g a))
  refine ⟨by linarith only [h₁.2, h₂.1, hlo], ?_, by linarith only [h₂.1, h₀, hlo]⟩
  linarith only [h₁.1, h₂.2, hhi]

end AnomalousScaling.Exports
