module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Energygood.DefectTail
import SpontaneousStochasticity.Blocks.DerivativeTails
import SpontaneousStochasticity.Compare.Tail

/-! # Failure probability for the common block good event -/

public section

namespace SpontaneousStochasticity.Energygood

open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces Interfaces.Energygood
open scoped ENNReal

/-- The good-event failure bound in sections/06-rate.tex:132–136 and :156. -/
theorem blockGoodTailStmt_cond : blockGoodTailStmt := by
  intro d hd cstar hdim hcstar
  obtain ⟨gD, cD, CD, hgD, hcD, hCD, hdefect⟩ := block_uniform_defect_tail (d := d) cstar hcstar
  obtain ⟨gH, CH, hgH, hgH32, hCH, hderiv⟩ := Blocks.upperBlock_derivative_tail d cstar hcstar
  obtain ⟨gB, csg, hgB, _, hcsg, hcenter⟩ :=
    SpontaneousStochasticity.Compare.comparison_probability_tail d cstar hcstar
  let c := min cD CH⁻¹
  let g := min gD (min gH gB)
  refine ⟨CD + Real.exp 1, c, csg, g, by positivity, lt_min hcD (inv_pos.mpr hCH), hcsg,
    lt_min hgD (lt_min hgH hgB), (min_le_right _ _).trans ((min_le_left _ _).trans hgH32), ?_⟩
  intro gamma hg hsmall P hP ν m c1 h0 hact η hη hη₁ h ρ
  have hgH' : gamma ≤ gH := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hquarter : (h0 : ℝ) ≤ (h : ℝ) / 4 := by
    have H : (4 : ℝ) * (h0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hact.2.2.2.2.2
    linarith only [H]
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let A : Set (ShellSequence d) := {ω | η < max (blockLocalDefect ν σ m (m + 3) false ω)
    (blockLocalDefect ν σ m (m + 3) true ω)}
  let H : Set (ShellSequence d) := {ω | η < Blocks.upperBlockDerivativeSize P hP ν m h h0 ω}
  let B : Set (ShellSequence d) := {ω | ρ / 2 < matrixFrobeniusNorm (Blocks.normalizedUpperBlock P hP ν m h h0 ω 0)}
  have hcD' : c ≤ cD := min_le_left _ _
  have hcH' : c ≤ CH⁻¹ := min_le_right _ _
  have hexp {a : ℝ} (ha : c ≤ a) :
      Real.exp (-(a * η ^ (2 : ℕ) / gamma)) ≤ Real.exp (-(c * η ^ (2 : ℕ) / gamma)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) hg.le))
  have hA : P.toMeasure A ≤ ENNReal.ofReal (CD * Real.exp (-(c * η ^ (2 : ℕ) / gamma))) :=
    (hdefect gamma hg (hsmall.trans (min_le_left _ _)) P hP ν m η hη hη₁).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hexp hcD') hCD.le))
  have hH : P.toMeasure H ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(c * η ^ (2 : ℕ) / gamma))) := by
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure H)]
    refine ENNReal.ofReal_le_ofReal
      ((hderiv gamma hg hgH' P hP ν m c1 hact.2.1 hact.2.2.1 h0 hact.2.2.2.2.1
        hact.2.2.2.1 hquarter η hη).trans ?_)
    rw [div_mul_eq_div_div, div_eq_mul_inv (η ^ (2 : ℕ)) CH, mul_comm (η ^ (2 : ℕ))]
    exact mul_le_mul_of_nonneg_left (hexp hcH') (Real.exp_pos _).le
  have hB : P.toMeasure B ≤ ENNReal.ofReal (Real.exp 1 *
      Real.exp (-csg * ρ ^ (2 : ℕ) / (c1 * Real.sqrt gamma))) := by
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure B)]
    have hb := hcenter gamma hg (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
      P hP ν m c1 hact.2.1 hact.2.2.1 h0 hact.2.2.2.2.1 hact.2.2.2.1 hquarter hdim
    have hr : SpontaneousStochasticity.Compare.comparisonRadius hdim = ρ := rfl
    rw [hr] at hb
    have hex : -csg * ρ ^ (2 : ℕ) / (c1 * Real.sqrt gamma) =
        -(csg * ρ ^ (2 : ℕ) / (c1 * Real.sqrt gamma)) := by ring
    rw [hex]
    exact ENNReal.ofReal_le_ofReal hb
  have hsub : (blockGoodEvent P hP ν m h h0 ρ η)ᶜ ⊆ (A ∪ H) ∪ B := by
    intro ω hω
    simp only [blockGoodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
    rcases hω with hω | hω | hω
    · exact Or.inl (Or.inl hω)
    · exact Or.inl (Or.inr hω)
    · exact Or.inr hω
  calc
    _ ≤ P.toMeasure ((A ∪ H) ∪ B) := measure_mono hsub
    _ ≤ (P.toMeasure A + P.toMeasure H) + P.toMeasure B :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by
      refine (add_le_add (add_le_add hA hH) hB).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← add_mul]
      have he : -(c * η ^ (2 : ℕ) / gamma) = -c * η ^ (2 : ℕ) / gamma := by ring
      rw [he]

end SpontaneousStochasticity.Energygood
