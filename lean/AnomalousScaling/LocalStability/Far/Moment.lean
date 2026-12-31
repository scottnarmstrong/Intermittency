module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Integrating the good-event bound

The good-event bound `e.loc.farbound` and the exceptional-set estimate give
the unweighted second moment in AZ `sections/12-local-stability.tex:367`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.LocalStability

private theorem far_add_one_sq_le (n : ℕ) : (1 + (n : ℝ)) ^ 2 ≤ 4 * (3 : ℝ) ^ n := by
  cases n with
  | zero => norm_num
  | succ n =>
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      push_cast at ih ⊢
      calc
        _ ≤ 3 * (1 + ((n : ℝ) + 1)) ^ 2 := by nlinarith only [sq_nonneg (n : ℝ), hn]
        _ ≤ 3 * (4 * (3 : ℝ) ^ (n + 1)) := mul_le_mul_of_nonneg_left ih zero_le_three
        _ = _ := by rw [pow_succ (3 : ℝ) (n + 1)]; ring

/-- On the good event the square of the far-adjoint bound is at most
(2 C^2 gamma (1+4mathsf F^2)). The geometric decay absorbs the linear length of the chain. -/
private theorem far_good_sq_le {d n : ℕ} (hd : 2 ≤ d) {γ C F ε : ℝ}
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 8) (hε : 0 ≤ ε)
    (hscale : (3 : ℝ) ^ (-(n : ℝ)) ≤ γ)
    (hgood : ε ≤ C * (3 : ℝ) ^ ((n : ℝ) / 8) *
      ((3 : ℝ) ^ (-(d : ℝ) * n / 2) +
        Real.sqrt γ * (1 + n) * (3 : ℝ) ^ (-(1 - γ) * n) * F)) :
    ε ^ 2 ≤ 2 * C ^ 2 * γ * (1 + 4 * F ^ 2) := by
  let a := (3 : ℝ) ^ ((n : ℝ) / 8) * (3 : ℝ) ^ (-(d : ℝ) * n / 2)
  let b := (3 : ℝ) ^ ((n : ℝ) / 8) * Real.sqrt γ * (1 + n) *
    (3 : ℝ) ^ (-(1 - γ) * n) * F
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : a ^ 2 ≤ γ := by
    refine le_trans ?_ hscale
    dsimp [a]
    rw [mul_pow, ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_mul_natCast zero_le_three,
      ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith only [mul_nonneg (sub_nonneg.2 hd') hn, hn]
  have h₂ : b ^ 2 ≤ 4 * γ * F ^ 2 := by
    dsimp [b]
    simp only [mul_pow, Real.sq_sqrt hγ]
    calc
      _ ≤ ((3 : ℝ) ^ ((n : ℝ) / 8)) ^ 2 * γ * (4 * (3 : ℝ) ^ n) *
          ((3 : ℝ) ^ (-(1 - γ) * n)) ^ 2 * F ^ 2 := by
        gcongr
        exact far_add_one_sq_le n
      _ = 4 * γ * F ^ 2 * (3 : ℝ) ^
          (((n : ℝ) / 8) * 2 + n + -(1 - γ) * n * 2) := by
        rw [← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_mul_natCast zero_le_three,
          ← Real.rpow_natCast, Real.rpow_add three_pos, Real.rpow_add three_pos]
        push_cast
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by nlinarith only [mul_nonneg (sub_nonneg.2 hγ₁) hn, hn]))
  have hgood' : ε ≤ C * (a + b) := hgood.trans_eq (by dsimp [a, b]; ring)
  calc
    ε ^ 2 ≤ (C * (a + b)) ^ 2 := pow_le_pow_left₀ hε hgood' 2
    _ ≤ 2 * C ^ 2 * (a ^ 2 + b ^ 2) := by
      rw [mul_pow]
      nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (a - b))]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2 * C ^ 2)
      convert h using 1
      ring

/-- Integrating the square on the good event and using the deterministic cap on its
complement gives a second moment of order (gamma). -/
theorem loc_far_second_moment_of_good_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S)
    {d n : ℕ} (hd : 2 ≤ d) {γ C K B : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 8)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    {ε F : Ω → ℝ} (hF : Measurable F) (hε : ∀ ω, 0 ≤ ε ω)
    (hcap : ∀ ω, ε ω ≤ C)
    (hmom : (∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ) ≤ ENNReal.ofReal K)
    (htail : μ Sᶜ ≤ ENNReal.ofReal (B * γ)) (hscale : (3 : ℝ) ^ (-(n : ℝ)) ≤ γ)
    (hgood : ∀ ω ∈ S, ε ω ≤ C * (3 : ℝ) ^ ((n : ℝ) / 8) *
      ((3 : ℝ) ^ (-(d : ℝ) * n / 2) +
        Real.sqrt γ * (1 + n) * (3 : ℝ) ^ (-(1 - γ) * n) * F ω)) :
    (∫⁻ ω, ENNReal.ofReal (ε ω ^ 2) ∂μ) ≤
      ENNReal.ofReal ((2 * C ^ 2 * (1 + 4 * K) + C ^ 2 * B) * γ) := by
  let a := 2 * C ^ 2 * γ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hgood' (ω : Ω) (hω : ω ∈ S) :
      ENNReal.ofReal (ε ω ^ 2) ≤ ENNReal.ofReal a * (1 + 4 * ENNReal.ofReal (F ω ^ 2)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_four,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (far_good_sq_le hd hγ hγ₁ (hε ω) hscale (hgood ω hω))
  rw [← lintegral_add_compl _ hS]
  have hg := (setLIntegral_mono' (μ := μ) hS hgood').trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hc' : (∫⁻ ω in Sᶜ, ENNReal.ofReal (ε ω ^ 2) ∂μ) ≤
      ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (B * γ) := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hε ω) (hcap ω) 2)).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_mul_right htail _
  have hFm : Measurable (fun ω ↦ ENNReal.ofReal (F ω ^ 2)) :=
    (hF.pow_const 2).ennreal_ofReal
  have h4 : Measurable (fun ω ↦ 4 * ENNReal.ofReal (F ω ^ 2)) := measurable_const.mul hFm
  have hA : Measurable (fun ω ↦ 1 + 4 * ENNReal.ofReal (F ω ^ 2)) := measurable_const.add h4
  rw [lintegral_const_mul _ hA,
    lintegral_add_left (f := fun _ : Ω ↦ (1 : ℝ≥0∞)) measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hFm] at hg
  refine (add_le_add (hg.trans (mul_le_mul_right (add_le_add_right (mul_le_mul_right hmom _) _) _))
    hc').trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_four,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (sq_nonneg C), ← ENNReal.ofReal_add
      (by dsimp [a]; positivity) (by positivity)]
  congr 1
  dsimp [a]
  ring

end AnomalousScaling.LocalStability
