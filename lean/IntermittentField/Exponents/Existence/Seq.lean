module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The structure functions as a sequence, and their logarithms (08:230-236, 08:271-272)

`exexistSeq M e' p n = 𝒮⁰_p(n)` for `n : ℕ` (any value below `2`), and the passage from inequalities
of `ENNReal` quantities in `(0, ∞)` to inequalities of their logarithms.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `𝒮⁰_p(n)` indexed by `n : ℕ` (the value `𝒮⁰_p(2)` for `n < 2`). -/
@[expose] noncomputable def exexistSeq (M : ABKModel d) (e' : Vec d) (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  inviscidStructureFn M e' p (max (n : ℤ) 2) (le_max_right _ _)

/-- The structure function at an integer `N = n` is `exexistSeq M e' p n`. -/
theorem exexistSeq_eq (M : ABKModel d) (e' : Vec d) (p : ℝ) {N : ℤ} {n : ℕ} (hN : 2 ≤ N)
    (h : N = n) : inviscidStructureFn M e' p N hN = exexistSeq M e' p n := by
  unfold exexistSeq
  have : N = max (n : ℤ) 2 := by omega
  subst this
  rfl

/-- The structure function depends on the depth `N` only. -/
theorem exexist_inv_congr (M : ABKModel d) (e' : Vec d) (p : ℝ) {N N' : ℤ} (h : N = N')
    (hN : 2 ≤ N) (hN' : 2 ≤ N') :
    inviscidStructureFn M e' p N hN = inviscidStructureFn M e' p N' hN' := by
  subst h; rfl

/-- Hölder in the order, on the logarithms. -/
theorem exexist_log_convex {a b c : ℝ≥0∞} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha : 0 < a ∧ a < ⊤) (hb : 0 < b ∧ b < ⊤) (hc : 0 < c ∧ c < ⊤) (h : c ≤ a ^ t * b ^ (1 - t)) :
    Real.log c.toReal ≤ t * Real.log a.toReal + (1 - t) * Real.log b.toReal := by
  have hrhs : a ^ t * b ^ (1 - t) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ht0.le ha.2.ne)
      (ENNReal.rpow_ne_top_of_nonneg (sub_pos.2 ht1).le hb.2.ne)
  have h1 := ENNReal.toReal_mono hrhs h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1
  have hpa : 0 < a.toReal := ENNReal.toReal_pos ha.1.ne' ha.2.ne
  have hpb : 0 < b.toReal := ENNReal.toReal_pos hb.1.ne' hb.2.ne
  have hpc : 0 < c.toReal := ENNReal.toReal_pos hc.1.ne' hc.2.ne
  have := Real.log_le_log hpc h1
  rwa [Real.log_mul (Real.rpow_pos_of_pos hpa _).ne' (Real.rpow_pos_of_pos hpb _).ne',
    Real.log_rpow hpa, Real.log_rpow hpb] at this

/-- Lyapunov's inequality on the logarithms. -/
theorem exexist_log_mono {a c : ℝ≥0∞} {s : ℝ} (hs : 0 < s) (ha : 0 < a ∧ a < ⊤)
    (hc : 0 < c ∧ c < ⊤) (h : c ≤ a ^ s) : Real.log c.toReal ≤ s * Real.log a.toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hs.le ha.2.ne) h
  rw [← ENNReal.toReal_rpow] at h1
  have hpa : 0 < a.toReal := ENNReal.toReal_pos ha.1.ne' ha.2.ne
  have hpc : 0 < c.toReal := ENNReal.toReal_pos hc.1.ne' hc.2.ne
  have := Real.log_le_log hpc h1
  rwa [Real.log_rpow hpa] at this

/-- Two quantities in `(0, ∞)` comparable up to a factor `D` have logarithms within `log D`. -/
theorem exexist_abs_log_sub_le {a b : ℝ≥0∞} {D : ℝ} (hD : 0 < D) (ha : 0 < a ∧ a < ⊤)
    (hb : 0 < b ∧ b < ⊤) (h1 : a ≤ ENNReal.ofReal D * b) (h2 : b ≤ ENNReal.ofReal D * a) :
    |Real.log a.toReal - Real.log b.toReal| ≤ Real.log D := by
  have hpa : 0 < a.toReal := ENNReal.toReal_pos ha.1.ne' ha.2.ne
  have hpb : 0 < b.toReal := ENNReal.toReal_pos hb.1.ne' hb.2.ne
  have k1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.2.ne) h1
  have k2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha.2.ne) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at k1 k2
  have l1 := Real.log_le_log hpa k1
  have l2 := Real.log_le_log hpb k2
  rw [Real.log_mul hD.ne' hpb.ne'] at l1
  rw [Real.log_mul hD.ne' hpa.ne'] at l2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IntermittentField
