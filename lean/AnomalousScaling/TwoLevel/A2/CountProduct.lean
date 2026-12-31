module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The product in the transferred count majorant

The product on the right of AZ 09:462 uses a rate-zero expansion of
the exceptional factor and an outside coefficient of the rate-one count.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

/-- The terminal count transfer preserves the degree and uses rate at most one. -/
theorem exists_twoLevel_count_product {Ω Atom ι : Type*} {m out : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} [IsProbabilityMeasure μ]
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {O P U Y : Ω → ℝ≥0∞} {N : ℕ} (hout : out ≤ m)
    (hO : Measurable[out] O) (hP : Measurable[out] P)
    (E : Expansion (m := m) ι μ out countExp error U)
    (hE : ∀ i, (E.index i).Admissible N 0)
    (hY : ∀ᵐ ω ∂μ, Y ω ≤ (1 + U ω) * (O ω + P ω * countExp ω)) :
    ∃ G : Expansion (m := m) ((Unit ⊕ ι) × (Unit ⊕ Unit)) μ out countExp error Y,
      (∀ i, (G.index i).Admissible N 1) ∧
      ∀ CX profile (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ →
        G.norm CX profile q ≤ (1 + E.norm CX profile (2 * q)) *
          (eLpNorm O (2 * q) μ + 4 * ENNReal.ofReal (Real.exp CX) * eLpNorm P (2 * q) μ) := by
  let Eone : Expansion (m := m) Unit μ out countExp error (fun _ ↦ 1) :=
    Expansion.ofOutside measurable_const
  let EO : Expansion (m := m) Unit μ out countExp error O := Expansion.ofOutside hO
  let EP : Expansion (m := m) Unit μ out countExp error (fun ω ↦ P ω * countExp ω) :=
    ⟨fun _ ↦ P, fun _ ↦ hP, fun _ ↦ ⟨1, []⟩,
      Filter.Eventually.of_forall fun ω ↦ by simp [PureIndex.eval]⟩
  let A := Eone.add E
  let B := EO.add EP
  let F := A.mul B le_rfl le_rfl
  let G : Expansion (m := m) ((Unit ⊕ ι) × (Unit ⊕ Unit)) μ out countExp error Y :=
    ⟨F.coeff, F.measurable_coeff, F.index, by
      filter_upwards [hY, F.dominates] with ω hy hf
      exact hy.trans hf⟩
  have hA : ∀ i, (A.index i).Admissible N 0 := Eone.admissible_add E
    (fun _ ↦ ⟨Nat.zero_le _, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩) hE
  have hB : ∀ j, (B.index j).Admissible 0 1 := EO.admissible_add EP (D := 0) (aStar := 1)
    (fun _ ↦ ⟨le_rfl, Nat.zero_le _, fun _ h ↦ (List.not_mem_nil h).elim⟩)
    (fun _ ↦ ⟨le_rfl, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩)
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨i, j⟩
    exact A.admissible_mul B le_rfl le_rfl
      (by have hi := (hA i).1; have hj := (hB j).1; omega)
      (by have hi := (hA i).2.1; have hj := (hB j).2.1; omega)
      (hA i).2.2 (hB j).2.2
  · intro CX profile q hq hqt
    have hq₂ : 2 * q ≠ 0 := (zero_lt_one.trans_le (hq.trans (le_mul_of_one_le_left' one_le_two))).ne'
    have hOne : Eone.norm CX profile (2 * q) = 1 := by
      dsimp only [Eone]
      rw [Expansion.norm_ofOutside, eLpNorm_const _ hq₂ (NeZero.ne μ)]
      simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
    have hnP : EP.norm CX profile (2 * q) =
        4 * ENNReal.ofReal (Real.exp CX) * eLpNorm P (2 * q) μ := by
      simp [EP, Expansion.norm, PureIndex.profile]
    change F.norm CX profile q ≤ _
    refine (A.norm_mul_le B le_rfl le_rfl hout CX profile hq hqt).trans_eq ?_
    change (Eone.add E).norm CX profile (2 * q) * (EO.add EP).norm CX profile (2 * q) = _
    rw [Expansion.norm_add, Expansion.norm_add, hOne, hnP]
    rw [Expansion.norm_ofOutside]

end AnomalousScaling.Root.Algebra.Expansion
