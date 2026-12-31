module

public import QuenchedIntermittency.Separation.Background.Errors.Good
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_addShells
import QuenchedIntermittency.Separation.Background.Errors.Meas
import QuenchedIntermittency.Separation.Background.Errors.Read
import QuenchedIntermittency.Separation.General.Locality
import AnomalousScaling.Exports.MatrixOperatorNormP3

/-!
# The background bounds after a small perturbation of finitely many shells

`sections/13-bshells.tex:124-163`: in the swap of the shells the new bumps differ from the fixed profile by a
field supported in `□_k`, of size at most one in the weighted `C²` norm. Such a field is seen only by the
central term of `Y_{k+D_*}`, so the bounds `Y_i ≤ T/w_i` become `Y_i ≤ (2T + 2)/w_i`.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- Adding a field of size at most one adds at most one to `M_k(V)`. -/
private theorem qib_countShellSup_add_le (γ : ℝ) (k : ℤ) (V : Set (Vec d)) (j g : ShellField d)
    (hg : ∀ x, countShellSize γ k g x ≤ 1) :
    countShellSup γ k V (ShellField.add j g) ≤ countShellSup γ k V j + 1 := by
  refine iSup₂_le fun x hx ↦ ?_
  have h₀ : matrixOperatorNorm (j x + g x) ≤ matrixOperatorNorm (j x) + matrixOperatorNorm (g x) := by
    simpa only [add_sub_cancel_left] using
      Book.Ch02.matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (j x + g x) (j x)
  have h₁ := ShellField.matrixDerivativeNorm_add_le (ShellField.deriv j x) (ShellField.deriv g x)
  have h₂ := ShellField.matrixSecondDerivativeNorm_add_le (ShellField.secondDeriv j x)
    (ShellField.secondDeriv g x)
  have h : countShellSize γ k (ShellField.add j g) x ≤ countShellSize γ k j x + 1 := by
    refine le_trans ?_ (add_le_add_right (hg x) _)
    simp only [countShellSize, ShellField.add_apply, ShellField.add_deriv, ShellField.add_secondDeriv]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg three_pos.le _)
    linarith only [h₀, mul_le_mul_of_nonneg_left h₁ (zpow_pos three_pos k).le,
      mul_le_mul_of_nonneg_left h₂ (zpow_pos three_pos (2 * k)).le]
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_one]
  exact add_le_add_left (le_iSup₂ (f := fun y (_ : y ∈ V) ↦ ENNReal.ofReal (countShellSize γ k j y)) x hx) 1

private theorem qib_add_one_sq_le (a : ℝ≥0∞) : (a + 1) ^ 2 ≤ 2 * a ^ 2 + 2 := by
  induction a with
  | top => simp
  | coe a =>
    have h : (a + 1) ^ 2 ≤ 2 * a ^ 2 + 2 := by
      have := add_sq_le (a := a) (b := 1)
      rwa [one_pow, mul_add, mul_one] at this
    exact_mod_cast h

private theorem qib_sum_le (a b c : ℝ≥0∞) : a + (2 * b + 2) + c ≤ 2 * (a + b + c) + 2 :=
  (le_self_add (b := a + c)).trans_eq (by ring)

variable [NeZero d]

/-- A cube `□_k`, `k ≤ i - N`, does not meet the annulus `R_i`. -/
private theorem qib_notMem_cube {i k : ℤ} (hk : k ≤ i - qibN d) {x : Vec d} (hx : x ∈ qibAnn d i) :
    x ∉ cube (0 : Vec d) k := fun h ↦ by
  have hN : qibN d ≠ 0 := fun h0 ↦ by
    have := qibCd_ge_hundred (d := d)
    rw [qibCd, h0, pow_zero] at this
    norm_num at this
  have h₁ := mem_cube_iff_norm_sub_lt.1 h
  have h₂ : (3 : ℝ) ^ k ≤ 3 ^ (i - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [sub_zero] at h₁
  linarith only [h₁, h₂, hx.1, zpow_pos (three_pos : (0 : ℝ) < 3) (i - 1)]

/-- Let the shells `k ∈ I` of a sample in the convergence event be changed by fields `g_k` which
vanish off `□_k` and have weighted `C²` size at most one. The new sample is in the convergence event, and
the bounds `Y_i ≤ T/w_i` of the old sample give `Y_i ≤ (2T + 2)/w_i` for the new one. -/
theorem qibYBound_add_small (M : ABKModel d) {ω g : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (I : Finset ℤ) (hI : ∀ k ∉ I, ∀ x, g k x = 0)
    (hsupp : ∀ k, ∀ x ∉ cube (0 : Vec d) k, g k x = 0)
    (hsize : ∀ k x, countShellSize M.gamma k (g k) x ≤ 1) :
    Cutoff.LowerTailGood (qicm_addShells ω g) ∧ ∀ (T : ℝ) (n i : ℤ), 0 ≤ T →
      QibYBound M ω T n i → QibYBound M (qicm_addShells ω g) (2 * T + 2) n i := by
  have hgood : Cutoff.LowerTailGood (qicm_addShells ω g) :=
    lowerTailGood_of_eqOn_compl I hω fun k hk ↦ ShellField.ext fun x ↦ by
      change ω k x + g k x = ω k x
      rw [hI k hk x, add_zero]
  refine ⟨hgood, fun T n i hT hY ↦ ?_⟩
  have heq : ∀ k ≤ i - qibN d, ∀ x ∈ qibAnn d i, qicm_addShells ω g k x = ω k x := fun k hk x hx ↦ by
    change ω k x + g k x = ω k x
    rw [hsupp k x (qib_notMem_cube hk hx), add_zero]
  have hD : qibDs d = qibN d + 2 := rfl
  have hle : qibY M (qicm_addShells ω g) i ≤ 2 * qibY M ω i + 2 := by
    have hc := (pow_le_pow_left₀ zero_le (qib_countShellSup_add_le M.gamma (i - qibDs d) (cube 0 i)
      (ω (i - qibDs d)) (g (i - qibDs d)) (hsize _)) 2).trans (qib_add_one_sq_le _)
    have ht (r : ℕ) := qib_countShellSup_congr M.gamma (i - qibDs d - r) (qibAnn_isOpen i)
      (heq (i - qibDs d - r) (by omega))
    unfold qibY
    rw [qib_countZS_congr M hgood hω heq]
    simp only [ht]
    exact (add_le_add_left (add_le_add_right hc _) _).trans (qib_sum_le _ _ _)
  have hw : (1 : ℝ) ≤ (3 : ℝ) ^ (qibS * max ((n : ℝ) - i) 0 / 2) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (mul_nonneg (by norm_num [qibS]) (le_max_right _ _))
      zero_le_two)
  unfold QibYBound at hY ⊢
  set w := (3 : ℝ) ^ (qibS * max ((n : ℝ) - i) 0 / 2)
  refine (hle.trans (add_le_add_left (mul_le_mul_right hY 2) 2)).trans ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two (mul_nonneg hT (by linarith only [hw]))) zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hw])

end QuenchedIntermittency.Separation
