module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Affine perturbations of an expanded error

This is the expansion calculus used for the top-cube skew shift in
AZ, sections/07-root.tex:452–458.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

/-- An outside affine majorant preserves the allowed pure indices. -/
theorem exists_affine_majorant {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω}
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {X Y A B : Ω → ℝ≥0∞}
    (E : Expansion (m := m) ι μ outside countExp error X)
    {D a : ℕ} (hE : ∀ i, (E.index i).Admissible D a)
    (hout : outside ≤ m) (hA : Measurable[outside] A) (hB : Measurable[outside] B)
    (hle : ∀ᵐ ω ∂μ, Y ω ≤ A ω * X ω + B ω) :
    ∃ F : Expansion (m := m) (ι ⊕ Unit) μ outside countExp error Y,
      (∀ j, (F.index j).Admissible D a) ∧
      ∀ CX profile (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ →
        F.norm CX profile q ≤ eLpNorm A (2 * q) μ * E.norm CX profile (2 * q) + eLpNorm B q μ := by
  let G := E.mulOutside hA
  let H : Expansion (m := m) Unit μ outside countExp error B := Expansion.ofOutside hB
  let F := G.add H
  refine ⟨⟨F.coeff, F.measurable_coeff, F.index, ?_⟩, ?_, ?_⟩
  · filter_upwards [hle, F.dominates] with ω hω hw
    exact hω.trans hw
  · exact G.admissible_add H hE (fun _ ↦ by
      exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h ↦ False.elim (List.not_mem_nil h)⟩)
  · intro CX profile q hq hqt
    change F.norm CX profile q ≤ _
    rw [G.norm_add H, Expansion.norm_ofOutside hB]
    refine add_le_add_left ?_ _
    have hq₀ := (zero_lt_one.trans_le hq).ne'
    have h₂q := ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hqt
    let : ENNReal.HolderTriple (2 * q) (2 * q) q :=
      ⟨by rw [ENNReal.mul_inv (.inr hqt) (.inr hq₀), ← add_mul,
        ENNReal.HolderConjugate.inv_add_inv_eq_one (2 : ℝ≥0∞) 2, one_mul]⟩
    exact E.norm_mulOutside_le hA hout CX profile (zero_lt_one.trans_le hq) h₂q h₂q

end AnomalousScaling.Root.Algebra.Expansion
