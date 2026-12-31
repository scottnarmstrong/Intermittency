module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The sum of the uniform approximation errors at depths (n_t=lceil C_2t
ceil) (`12-spectra.tex:161`). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MatrixChaos.Spectra

/-- A sufficiently deep approximant gives a summably small probability of violating the
total error bound over the grid. The exponent (d+2) is the tolerance in `12-spectra.tex:161`. -/
theorem ae_eventually_tiltErrorSum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) {t : ℕ → ℝ} (ht : ∀ j : ℕ, (j : ℝ) ≤ t j)
    {C decay C₂ : ℝ} (hC : 0 ≤ C) (hdecay : 0 < decay) (hC₂ : 2 * (d : ℝ) + 3 ≤ decay * C₂)
    (Q : ℕ → Finset ι) (hQ : ∀ j, ((Q j).card : ℝ) ≤ C * Real.exp (d * t j))
    {A : ℝ≥0∞} (hA : A < ⊤) (E : ℕ → ℕ → ι → Ω → ℝ≥0∞)
    (hEm : ∀ j i, i ∈ Q j → AEMeasurable (E j ⌈C₂ * t j⌉₊ i) P)
    (hE : ∀ j i, i ∈ Q j → (∫⁻ ω, E j ⌈C₂ * t j⌉₊ i ω ∂P) ≤
      A * ENNReal.ofReal (Real.exp (-decay * (⌈C₂ * t j⌉₊ : ℕ)))) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop,
      (∑ i ∈ Q j, E j ⌈C₂ * t j⌉₊ i ω) ≤ ENNReal.ofReal (Real.exp (-((d : ℝ) + 2) * t j)) := by
  let F (j : ℕ) (ω : Ω) := ∑ i ∈ Q j, E j ⌈C₂ * t j⌉₊ i ω
  let r (j : ℕ) := Real.exp (-((d : ℝ) + 2) * t j)
  let bad (j : ℕ) := {ω | ENNReal.ofReal (r j) < F j ω}
  have hF (j : ℕ) : AEMeasurable (F j) P :=
    Finset.aemeasurable_fun_sum _ (fun i hi => hEm j i hi)
  have hM (j : ℕ) : (∫⁻ ω, F j ω ∂P) ≤ (Q j).card *
      (A * ENNReal.ofReal (Real.exp (-decay * (⌈C₂ * t j⌉₊ : ℕ)))) := by
    change (∫⁻ ω, ∑ i ∈ Q j, E j ⌈C₂ * t j⌉₊ i ω ∂P) ≤ _
    rw [lintegral_finsetSum' _ (fun i hi => hEm j i hi)]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun i hi => hE j i hi)
  have hbad (j : ℕ) : P (bad j) ≤ (A * ENNReal.ofReal C) *
      ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
    have hr : 0 < r j := Real.exp_pos _
    have ht0 : 0 ≤ t j := (Nat.cast_nonneg _).trans (ht j)
    have hceil : C₂ * t j ≤ (⌈C₂ * t j⌉₊ : ℕ) := Nat.le_ceil _
    have hexp : (d : ℝ) * t j + (-decay * (⌈C₂ * t j⌉₊ : ℕ)) - (-((d : ℝ) + 2) * t j) ≤
        -(j : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left hceil hdecay.le
      have h₂ := mul_le_mul_of_nonneg_right hC₂ ht0
      linarith only [h₁, h₂, ht j]
    calc
      _ ≤ P {ω | ENNReal.ofReal (r j) ≤ F j ω} := measure_mono (fun ω (hw : ENNReal.ofReal (r j) < F j ω) =>
        (show ENNReal.ofReal (r j) ≤ F j ω from hw.le))
      _ ≤ (∫⁻ ω, F j ω ∂P) / ENNReal.ofReal (r j) :=
        meas_ge_le_lintegral_div (hF j) (by positivity) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * Real.exp (d * t j)) *
          (A * ENNReal.ofReal (Real.exp (-decay * (⌈C₂ * t j⌉₊ : ℕ)))) /
            ENNReal.ofReal (r j) := by
        gcongr
        refine (hM j).trans ?_
        gcongr 1
        exact ENNReal.ofReal_natCast (n := (Q j).card) ▸ ENNReal.ofReal_le_ofReal (hQ j)
      _ = (A * ENNReal.ofReal C) * ENNReal.ofReal
          (Real.exp ((d : ℝ) * t j + (-decay * (⌈C₂ * t j⌉₊ : ℕ)) - (-((d : ℝ) + 2) * t j))) := by
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hr,
          ENNReal.ofReal_mul hC]
        dsimp only [r]
        simp only [← Real.exp_neg, sub_eq_add_neg, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
        ac_rfl
      _ ≤ _ := by gcongr
  have hs : (∑' j, P (bad j)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _)
      Real.summable_exp_neg_nat]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hA.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  exact (ae_eventually_notMem hs).mono fun _ h => h.mono fun _ h => le_of_not_gt h

end MatrixChaos.Spectra
