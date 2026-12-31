module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MatrixChaos.Spectra.TiltUniform.Nets
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Net cardinalities and the expected bad-cell bound give a summable common event
(`12-spectra.tex:163`). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MatrixChaos.Spectra

private theorem tiltNet_mass_majorant_summable (d : ℕ) {a c C : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c) (hC : 0 ≤ C) :
    (∑' n : ℕ, ENNReal.ofReal (C * (1 + a * ((n : ℝ) + 1)) ^ d *
      Real.exp (-c * (a * ((n : ℝ) + 1))))) ≠ ⊤ := by
  let f (n : ℕ) := C * (1 + a * ((n : ℝ) + 1)) ^ d * Real.exp (-c * (a * ((n : ℝ) + 1)))
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have H := Real.summable_pow_mul_exp_neg_nat_mul d (mul_pos hc ha0)
  have H' := ((summable_nat_add_iff 1).2 H).mul_left (C * (1 + a) ^ d)
  have hh (n : ℕ) : 1 + a * ((n : ℝ) + 1) ≤ (1 + a) * ((n : ℝ) + 1) := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hnon (n : ℕ) : 0 ≤ f n := by dsimp only [f]; positivity
  have hs : Summable f := H'.of_nonneg_of_le hnon fun n => by
    dsimp only [f]
    push_cast
    rw [show -(c * a) * ((n : ℝ) + 1) = -c * (a * ((n : ℝ) + 1)) by ring]
    calc
      _ ≤ C * (((1 + a) * ((n : ℝ) + 1)) ^ d) * Real.exp (-c * (a * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hh n) d) hC)
          (Real.exp_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  change (∑' n, ENNReal.ofReal (f n)) ≠ ⊤
  rw [← ENNReal.ofReal_tsum_of_nonneg hnon hs]
  exact ENNReal.ofReal_ne_top

/-- A polynomial-size net can be fixed at each positive depth. An exponential first-moment
bound for the bad mass at each net tilt gives finite total bad mass over all depths and
all net tilts on one full-measure event. Take `a = Real.log 3` for triadic depths. -/
theorem exists_tiltNets_ae_summable_badMass {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Bornology.IsBounded K) {a : ℝ} (ha : 1 ≤ a) :
    let t (n : ℕ) := a * ((n : ℝ) + 1)
    ∃ C > (0 : ℝ), ∃ T : ℕ → Finset (Fin d → ℝ),
      (∀ n, (↑(T n) : Set (Fin d → ℝ)) ⊆ K) ∧
      (∀ n, ((T n).card : ℝ) ≤ C * (1 + t n) ^ d) ∧
      (∀ n x, x ∈ K → ∃ y ∈ T n, dist x y ≤ 1 / t n) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (badMass : ℕ → (Fin d → ℝ) → Ω → ℝ≥0∞) {M c : ℝ},
        0 ≤ M → 0 < c →
        (∀ n θ, θ ∈ T n → AEMeasurable (badMass n θ) P ∧
          (∫⁻ ω, badMass n θ ω ∂P) ≤ ENNReal.ofReal (M * Real.exp (-c * t n))) →
        ∀ᵐ ω ∂P, (∑' n, ∑ θ ∈ T n, badMass n θ ω) ≠ ⊤ := by
  intro t
  obtain ⟨C, hC, hnet⟩ := exists_tiltNet_card_le hK
  have ht (n : ℕ) : 1 ≤ t n := by
    exact one_le_mul_of_one_le_of_one_le ha (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  choose T hTK hcard hcover using fun n => hnet (t n) (ht n)
  refine ⟨C, hC, T, hTK, hcard, hcover, ?_⟩
  intro Ω _ P badMass M c hM hc hb
  have hm (n : ℕ) : AEMeasurable (fun ω => ∑ θ ∈ T n, badMass n θ ω) P :=
    Finset.aemeasurable_fun_sum _ (fun θ hθ => (hb n θ hθ).1)
  have hsum (n : ℕ) : (∫⁻ ω, ∑ θ ∈ T n, badMass n θ ω ∂P) ≤
      ENNReal.ofReal ((C * M) * (1 + t n) ^ d * Real.exp (-c * t n)) := by
    rw [lintegral_finsetSum' _ (fun θ hθ => (hb n θ hθ).1)]
    calc
      _ ≤ ∑ _θ ∈ T n, ENNReal.ofReal (M * Real.exp (-c * t n)) :=
        Finset.sum_le_sum (fun θ hθ => (hb n θ hθ).2)
      _ = (T n).card * ENNReal.ofReal (M * Real.exp (-c * t n)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          calc
            _ ≤ (C * (1 + t n) ^ d) * (M * Real.exp (-c * t n)) :=
              mul_le_mul_of_nonneg_right (hcard n) (by positivity)
            _ = _ := by ring)
  refine (ae_lt_top' (AEMeasurable.tsum hm) ?_).mono fun _ h => h.ne
  rw [lintegral_tsum hm]
  exact ne_top_of_le_ne_top (tiltNet_mass_majorant_summable d ha hc (mul_nonneg hC.le hM))
    (ENNReal.tsum_le_tsum hsum)

end MatrixChaos.Spectra
