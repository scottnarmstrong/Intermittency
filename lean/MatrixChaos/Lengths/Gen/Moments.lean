module

public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.MeasureTheory.Function.L2Space
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Lengths.Gen.VolumeBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform second moments of real powers of the image volume -/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos.Lengths

variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ}

/-- The real power of the image volume is measurable, including for negative powers. -/
theorem measurable_wedgeNorm_rpow_mulVec (e : Fin k → Fin d → ℝ) (p : ℝ) :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => wedgeNorm (fun a => M *ᵥ e a) ^ p) := by
  have hc : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ =>
      wedgeNorm (fun a => M *ᵥ e a)) := by
    apply Real.continuous_sqrt.comp
    apply Continuous.matrix_det
    change Continuous (fun M : Matrix (Fin d) (Fin d) ℝ =>
      Matrix.of fun a b => ∑ i, (∑ j, M i j * e a j) * (∑ j, M i j * e b j))
    fun_prop
  exact hc.measurable.pow_const p

private theorem rpow_le_one_add_rpow_of_exponent_le {x a b : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    x ^ a ≤ 1 + x ^ b := by
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_one hx h ha).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hab).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem wedgeNorm_rpow_sq_le (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det)
    (e : Fin k → Fin d → ℝ) (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (p : ℝ) :
    (wedgeNorm (fun a => M *ᵥ e a) ^ p) ^ 2 ≤
      (if 0 ≤ p then frobNorm M else frobNorm M⁻¹) ^ ((k : ℝ) * (2 * |p|)) := by
  let w := wedgeNorm (fun a => M *ᵥ e a)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨hu, hl⟩ := wedgeNorm_mulVec_bounds M e he
  have hl := hl hM
  change (w ^ p) ^ (2 : ℕ) ≤ _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
  norm_num only [Nat.cast_ofNat]
  by_cases hp : 0 ≤ p
  · rw [ite_eq_left hp, abs_of_nonneg hp, mul_comm 2 p, Real.rpow_mul (frobNorm_nonneg _),
      Real.rpow_natCast]
    exact Real.rpow_le_rpow hw hu (mul_nonneg hp (by norm_num))
  · have hpos : 0 < w := by
      by_contra! h
      change 1 ≤ frobNorm M⁻¹ ^ k * w at hl
      rw [le_antisymm h hw, mul_zero] at hl
      norm_num at hl
    have hInv : w⁻¹ ≤ frobNorm M⁻¹ ^ k := (inv_le_iff_one_le_mul₀ hpos).2 hl
    have hn : 0 ≤ 2 * -p := by linarith
    rw [ite_eq_right hp, abs_of_neg (lt_of_not_ge hp), Real.rpow_mul (frobNorm_nonneg _),
      Real.rpow_natCast, show p * 2 = -(2 * -p) by ring, Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hw) hInv hn

/-- Uniform second moments on `[0,1]`, valid for all real powers.
The determinant identity and the adjugate control negative powers. -/
theorem exists_wedgeNorm_rpow_leftBrownian_sq_le (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2)
    (β p : ℝ) (e : Fin k → Fin d → ℝ) (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 →
      let f := fun ω => wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ e a) ^ p
      MemLp f 2 P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ C := by
  let a := (k : ℝ) * (2 * |p|)
  let q := max 2 (max a ((d - 1 : ℕ) * a))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hq : 2 ≤ q := le_max_left _ _
  have hqa : a ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqa' : (d - 1 : ℕ) * a ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  let c := Real.exp |(d : ℝ) * β ^ 2 * tensorH σS2 σΩ2 / 2| *
    ((d : ℝ) * (Nat.factorial (d - 1) : ℝ))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let m := (d : ℝ) ^ (q / 2) *
    Real.exp |q * (q - 1) / 2 * (β ^ 2 * tensorC σS2 σΩ2)|
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  refine ⟨(1 + c ^ a) * (1 + m), by positivity, ?_⟩
  intro t ht f
  let X := leftBrownian hG β t
  have hX := (leftBrownian_spec hG β t).1
  have hv := hG.integral_frobNorm_rpow_dyadicLimit_le hd β t hq hX
  have hdet := Brownian.ae_det_dyadicLimit hd hG β t hX
  have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have time_mul_le_abs (b : ℝ) : b * t ≤ |b| :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) (NNReal.coe_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) ht')
  have hv' : (∫ ω, frobNorm (X ω) ^ q ∂P) ≤ m :=
    hv.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (time_mul_le_abs _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hbound : ∀ᵐ ω ∂P, f ω ^ 2 ≤ (1 + c ^ a) * (1 + frobNorm (X ω) ^ q) := by
    filter_upwards [hdet] with ω hω
    have hunit : IsUnit (X ω).det :=
      isUnit_iff_ne_zero.mpr (hω.trans_ne (Real.exp_ne_zero _))
    have hInv : frobNorm (X ω)⁻¹ ≤ c * frobNorm (X ω) ^ (d - 1) := by
      refine (frobNorm_inv_le_of_det _).trans ?_
      rw [hω, abs_of_pos (Real.exp_pos _), ← Real.exp_neg]
      dsimp only [c]
      rw [← mul_assoc, neg_div, neg_neg]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (frobNorm_nonneg _) _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      convert time_mul_le_abs ((d : ℝ) * β ^ 2 * tensorH σS2 σΩ2 / 2) using 1
      ring
    change (wedgeNorm (fun j => X ω *ᵥ e j) ^ p) ^ 2 ≤ _
    refine (wedgeNorm_rpow_sq_le (X ω) hunit e he p).trans ?_
    by_cases hp : 0 ≤ p
    · rw [ite_eq_left hp]
      exact (rpow_le_one_add_rpow_of_exponent_le (frobNorm_nonneg _) ha hqa).trans
        (le_mul_of_one_le_left (add_nonneg zero_le_one (Real.rpow_nonneg (frobNorm_nonneg _) _))
          (le_add_of_nonneg_right (Real.rpow_nonneg hc _)))
    · rw [ite_eq_right hp]
      calc
        _ ≤ (c * frobNorm (X ω) ^ (d - 1)) ^ a :=
          Real.rpow_le_rpow (frobNorm_nonneg _) hInv ha
        _ = c ^ a * frobNorm (X ω) ^ ((d - 1 : ℕ) * a) := by
          rw [Real.mul_rpow hc (pow_nonneg (frobNorm_nonneg _) _), Real.rpow_mul (frobNorm_nonneg _), Real.rpow_natCast]
        _ ≤ _ := mul_le_mul
          (le_add_of_nonneg_left zero_le_one)
          (rpow_le_one_add_rpow_of_exponent_le (frobNorm_nonneg _) (by positivity) hqa')
          (Real.rpow_nonneg (frobNorm_nonneg _) _) (by positivity)
  have hf : AEMeasurable f P := (measurable_wedgeNorm_rpow_mulVec e p).comp_aemeasurable hX.aemeasurable
  have hI : Integrable (fun ω => (1 + c ^ a) * (1 + frobNorm (X ω) ^ q)) P :=
    (integrable_const (1 : ℝ) |>.add hv.1).const_mul _
  have hIf : Integrable (fun ω => f ω ^ 2) P :=
    hI.mono' (hf.pow_const 2).aestronglyMeasurable (hbound.mono fun ω hw => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hw)
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hIf, ?_⟩
  refine (integral_mono_ae hIf hI hbound).trans ?_
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hv.1,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hv' _) (by positivity)

end MatrixChaos.Lengths
