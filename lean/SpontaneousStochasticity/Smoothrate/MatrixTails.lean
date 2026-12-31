module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summable matrix tails and the bound on every viscosity block -/

public section

namespace SpontaneousStochasticity.Smoothrate

open MeasureTheory Set Filter
open scoped ENNReal

private theorem summable_smoothrate_geometric {k : ℝ} (hk : 0 < k) (C : ℝ) :
    Summable (fun i : ℕ => C * (2 : ℝ) ^ (-k * (i : ℝ) / 4)) := by
  have he (i : ℕ) : (2 : ℝ) ^ (-k * (i : ℝ) / 4) = ((2 : ℝ) ^ (-k / 4)) ^ i := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  simp_rw [he]
  refine (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) ?_).mul_left C
  have hk' : -k / 4 < 0 := by linarith only [hk]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hk'

/-- Markov and Borel–Cantelli give the eventual bound and the finiteness
of every individual entry envelope. -/
theorem ae_smoothrate_matrix_tails {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (Z : ℕ → X → ℝ≥0∞) (hZ : ∀ i, Measurable (Z i))
    (hEZ : ∀ i, (∫⁻ x, Z i x ∂μ) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-k * (i : ℝ) / 2))) :
    ∀ᵐ x ∂μ, (∀ᶠ i : ℕ in atTop, Z i x ≤ ENNReal.ofReal ((2 : ℝ) ^ (-k * (i : ℝ) / 4))) ∧
      ∀ i, Z i x < ⊤ := by
  let a (i : ℕ) := (2 : ℝ) ^ (-k * (i : ℝ) / 4)
  have ha (i : ℕ) : 0 < a i := Real.rpow_pos_of_pos (by norm_num) _
  let B (i : ℕ) := {x | ENNReal.ofReal (a i) < Z i x}
  have hB (i : ℕ) : μ (B i) ≤ ENNReal.ofReal (C * a i) := by
    have hprod :=
      (mul_le_mul_right (measure_mono (show B i ⊆ {x | ENNReal.ofReal (a i) ≤ Z i x}
        from fun x hx => (show ENNReal.ofReal (a i) < Z i x from hx).le)) (ENNReal.ofReal (a i))).trans
        ((mul_meas_ge_le_lintegral (hZ i) (ENNReal.ofReal (a i))).trans (hEZ i))
    have hscale : ENNReal.ofReal (C * (2 : ℝ) ^ (-k * (i : ℝ) / 2)) =
        ENNReal.ofReal (a i) * ENNReal.ofReal (C * a i) := by
      rw [← ENNReal.ofReal_mul (ha i).le]
      congr 1
      rw [mul_left_comm, show (2 : ℝ) ^ (-k * (i : ℝ) / 2) = a i * a i by
        dsimp only [a]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring]
    rw [hscale] at hprod
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (ha i)).ne'
      ENNReal.ofReal_ne_top).mp hprod
  have hsum : (∑' i, μ (B i)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hC (ha i).le)
      (summable_smoothrate_geometric hk C)]
    exact ENNReal.ofReal_ne_top
  have he := ae_eventually_notMem hsum
  have hf : ∀ᵐ x ∂μ, ∀ i, Z i x < ⊤ :=
    ae_all_iff.mpr fun i => ae_lt_top (hZ i) ((hEZ i).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [he, hf] with x hx hfin
  exact ⟨hx.mono fun i hi => le_of_not_gt hi, hfin⟩

/-- Finitely many earlier blocks can be absorbed into the same sample constant. -/
theorem exists_smoothrate_matrix_constant (Z : ℕ → ℝ≥0∞) (a : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (he : ∀ᶠ i : ℕ in atTop, Z i ≤ ENNReal.ofReal (a i))
    (hfin : ∀ i, Z i < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, Z i ≤ ENNReal.ofReal (B * a i) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  let b := fun i => (Z i).toReal / a i
  have hb (i) : 0 ≤ b i := div_nonneg ENNReal.toReal_nonneg (ha i).le
  let S := ∑ i ∈ Finset.range n, b i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hb i
  refine ⟨1 + S, by positivity, fun i => ?_⟩
  by_cases hi : n ≤ i
  · exact (hn i hi).trans (ENNReal.ofReal_le_ofReal (by
      have hh := mul_le_mul_of_nonneg_right (show 1 ≤ 1 + S by linarith only [hS]) (ha i).le
      simpa only [one_mul] using hh))
  · have hbS : b i ≤ S :=
      Finset.single_le_sum (fun j _ => hb j) (Finset.mem_range.mpr (lt_of_not_ge hi))
    have hx : (Z i).toReal ≤ (1 + S) * a i :=
      (div_le_iff₀ (ha i)).mp (hbS.trans (by linarith only [hS]))
    exact (ENNReal.ofReal_toReal (hfin i).ne).symm.trans_le (ENNReal.ofReal_le_ofReal hx)

end SpontaneousStochasticity.Smoothrate
