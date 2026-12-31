module

public import AnomalousScaling.Root.ExpB.FarMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Root.Moments.Maximum
import AnomalousScaling.Prelim.Pullback.Ellipticity
import AnomalousScaling.Prelim.Measurability.Cutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The maximum over far cubes at a fixed level

The two enlarged moment orders in AZ §7, line 342.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem root_iSup_moment_le_card {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ≥0∞}
    {q r : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r) {B A : ℝ≥0∞}
    (hcard : (Fintype.card ι : ℝ≥0∞) ≤ A ^ r) (hX : ∀ i, Measurable (X i))
    (h : ∀ i, ∫⁻ ω, X i ω ^ r ∂μ ≤ B ^ r) :
    eLpNorm (fun ω ↦ ⨆ i, X i ω) (ENNReal.ofReal q) μ ≤ A * B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hr : 0 < r := zero_lt_one.trans_le (hq.trans hqr)
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqr)).trans
    (rootMoment_lp_le (Measurable.iSup hX) hr ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  calc
    _ ≤ ∫⁻ ω, ∑ i, X i ω ^ r ∂μ := by
      apply lintegral_mono fun ω ↦ ?_
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ X i ω)
      rw [← hi]
      exact Finset.single_le_sum (f := fun i ↦ X i ω ^ r) (fun _ _ ↦ zero_le)
        (Finset.mem_univ i)
    _ = ∑ i, ∫⁻ ω, X i ω ^ r ∂μ := lintegral_finsetSum _ fun i _ ↦ (hX i).pow_const _
    _ ≤ ∑ _ : ι, B ^ r := Finset.sum_le_sum fun i _ ↦ h i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_left hcard _

/-- At scales within (H=N_*h) below (l_1) the far maximum is uniformly bounded. Below that
band it costs at most an extra (3^{(l_1-l)/8}). The enlarged order must lie in the range of
the per-cube moment bound. -/
theorem root_inverseEllipticity_far_max_moment (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 8) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (l m L l₁ l₃ : ℤ) (H : ℕ), l ≤ m → m ≤ l + 1 → l + 1 ≤ L →
          l₃ ≤ l₁ + H → ∀ (q : ℝ), 1 ≤ q →
            (if l₁ - H ≤ l then q + 2 * d * H else q + 16 * d) ≤ (C * γ)⁻¹ →
              ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
                ∀ (ι : Type) [Fintype ι], ∀ x : ι → Vec d, ∀ C_Q : ℝ, 1 ≤ C_Q →
                  (Fintype.card ι : ℝ) ≤ (3 : ℝ) ^ d * C_Q *
                    (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l)) →
                  eLpNorm (fun ω ↦ ⨆ i, ENNReal.ofReal ((Annealed.sigmaBar M l : ℝ) *
                    (lowerEllipticity (1 / 8) (.finite 2) R (x i) m (coeffField M.nu L ω))⁻¹))
                    (ENNReal.ofReal q) M.P.toMeasure ≤
                  ENNReal.ofReal (((3 : ℝ) ^ d * C_Q * C) *
                    if l₁ - H ≤ l then 3 else (3 : ℝ) ^ (((l₁ : ℝ) - l) / 8)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hm⟩ := root_inverseEllipticity_moment d cstar hcstar
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro γ M hM hrot hγ l m L l₁ l₃ H hlm hml hL hspan q hq horder R hR ι _ x C_Q hCQ hcard
  let G := (3 : ℝ) ^ d * C_Q
  let r := if l₁ - H ≤ l then q + 2 * d * H else q + 16 * d
  let a := if l₁ - H ≤ l then (3 : ℝ) else (3 : ℝ) ^ (((l₁ : ℝ) - l) / 8)
  let X (i : ι) (ω : ℤ → ShellField d) := ENNReal.ofReal ((Annealed.sigmaBar M l : ℝ) *
    (lowerEllipticity (1 / 8) (.finite 2) R (x i) m (coeffField M.nu L ω))⁻¹)
  have hqr : q ≤ r := by
    dsimp only [r]
    split <;> exact le_add_of_nonneg_right (by positivity)
  have hr : 1 ≤ r := hq.trans hqr
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hCQ
  have hcard' : (Fintype.card ι : ℝ) ≤ (G * a) ^ r := by
    have hGr : G ≤ G ^ r := by
      conv_lhs => rw [← Real.rpow_one G]
      exact Real.rpow_le_rpow_of_exponent_le hG hr
    rw [Real.mul_rpow (zero_le_one.trans hG) (by dsimp only [a]; split <;> positivity)]
    refine hcard.trans (mul_le_mul hGr ?_ (Real.rpow_nonneg three_pos.le _) (by positivity))
    by_cases hband : l₁ - H ≤ l
    · have hgap : max 0 ((l₃ : ℝ) - l) ≤ 2 * (H : ℝ) := by
        refine max_le (by positivity) ?_
        exact_mod_cast (show l₃ - l ≤ 2 * (H : ℤ) by omega)
      rw [show a = 3 from ite_eq_left hband]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      rw [show r = q + 2 * (d : ℝ) * H from ite_eq_left hband]
      linarith only [this, hq]
    · have hgap : max 0 ((l₃ : ℝ) - l) ≤ 2 * ((l₁ : ℝ) - l) := by
        refine max_le ?_ ?_
        · exact mul_nonneg zero_le_two (sub_nonneg.mpr (by exact_mod_cast (show l ≤ l₁ by omega)))
        · exact_mod_cast (show l₃ - l ≤ 2 * (l₁ - l) by omega)
      rw [show a = (3 : ℝ) ^ (((l₁ : ℝ) - l) / 8) from ite_eq_right hband,
        ← Real.rpow_mul three_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ (d : ℝ) * (2 * ((l₁ : ℝ) - l)) :=
          mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
        _ = ((l₁ : ℝ) - l) / 8 * (16 * d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by rw [show r = q + 16 * (d : ℝ) from ite_eq_right hband]; linarith)
          (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show l ≤ l₁ by omega))) (by norm_num))
  have ha : 0 ≤ a := by dsimp only [a]; split <;> positivity
  have hcard'' : (Fintype.card ι : ℝ≥0∞) ≤ ENNReal.ofReal (G * a) ^ r := by
    rw [ENNReal.ofReal_rpow_of_nonneg (p := r) (mul_nonneg (zero_le_one.trans hG) ha)
      (zero_le_one.trans hr), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard'
  have hν := M.nu_pos
  have hX (i : ι) : Measurable (X i) := by
    have hm' := (measurable_ellipticity_of (A := fun ω ↦ (coeffField M.nu L ω).toFun)
      hν hR (fun ω j k ↦ (continuous_coeffField M.nu L ω).matrix_elem j k)
      (fun ω y j k ↦ coeffField_add_swap M.nu L ω y j k)
      (fun y _ j k ↦ (measurable_apply_entry y j k).comp (measurable_coeffField M.nu L))
      (fun ω ↦ coeffField_isUniformlyElliptic hν L ω (rotCube_isDomain hR (x i) m).2.1)
      (1 / 8) (.finite 2)).1
    exact ENNReal.measurable_ofReal.comp (hm'.inv.const_mul _)
  have he := root_iSup_moment_le_card hq hqr hcard'' hX
    (fun i ↦ hm γ M hM hrot hγ l m L hlm hml hL r hr horder R hR (x i))
  refine he.trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hG) ha)]
  exact congrArg ENNReal.ofReal (mul_right_comm G a C)

end AnomalousScaling.Root
