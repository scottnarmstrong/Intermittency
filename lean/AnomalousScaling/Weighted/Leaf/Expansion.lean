module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Expansion of the leaf weight

A rate-one drift, a rate-zero exceptional weight, and the constant excess
budget are combined as in AZ 08:682–694.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root.Algebra

/-- The drift term has just the count factor and an outside-measurable coefficient. -/
theorem exists_leaf_weight_expansion {Ω Atom ι : Type*} {m out : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] (hout : out ≤ m)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Q F : Ω → ℝ≥0∞}
    {N : ℕ} (hF : Measurable[out] F)
    (R : Expansion (m := m) ι μ out countExp error Q)
    (hR : ∀ i, (R.index i).Admissible N 0)
    (ε : ℝ≥0∞) (CX : ℝ) (profile : ℕ → ℝ≥0∞) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    ∃ E : Expansion (m := m) ((Unit ⊕ Unit) ⊕ (ι × (Unit ⊕ Unit))) μ out countExp error
      (fun ω ↦ ε + F ω * countExp ω + Q ω * (1 + 2 * (F ω * countExp ω))),
      (∀ i, (E.index i).Admissible N 1) ∧
        let b := 4 * ENNReal.ofReal (Real.exp CX) * eLpNorm F (2 * q) μ
        E.norm CX profile q ≤ ε + b + R.norm CX profile (2 * q) * (1 + 2 * b) := by
  let Z := fun ω ↦ F ω * countExp ω
  let Eε : Expansion (m := m) Unit μ out countExp error (fun _ ↦ ε) :=
    Expansion.ofOutside measurable_const
  let E1 : Expansion (m := m) Unit μ out countExp error (fun _ ↦ 1) :=
    Expansion.ofOutside measurable_const
  let EZ : Expansion (m := m) Unit μ out countExp error Z :=
    ⟨fun _ ↦ F, fun _ ↦ hF, fun _ ↦ ⟨1, []⟩,
      Filter.Eventually.of_forall fun ω ↦ by
        simp [Z, PureIndex.eval]⟩
  let E2 := EZ.mulOutside (Z := fun _ ↦ 2) measurable_const
  let EP := E1.add E2
  let ER := R.mul EP le_rfl le_rfl
  let E := (Eε.add EZ).add ER
  have hE : ∀ i, (EZ.index i).Admissible N 1 := fun _ ↦ by
    simp [EZ, PureIndex.Admissible]
  have h0 (a : ℝ≥0∞) (i : Unit) :
      ((Expansion.ofOutside (μ := μ) (countExp := countExp) (error := error)
        (Y := fun _ ↦ a) (outside := out) measurable_const).index i).Admissible N 1 := by
    simp [Expansion.ofOutside, PureIndex.Admissible]
  have h2 : ∀ i, (E2.index i).Admissible N 1 := hE
  have hEP : ∀ i, (EP.index i).Admissible N 1 := E1.admissible_add E2 (h0 1) h2
  have hER : ∀ i, (ER.index i).Admissible N 1 := by
    rintro ⟨i, j⟩
    obtain ⟨hid, hir, hiz⟩ := hR i
    obtain ⟨hjd, hjr, hjz⟩ := hEP j
    have hlen : (EP.index j).factors.length = 0 := by
      cases j <;> rfl
    change ((R.index i).append (EP.index j)).Admissible N 1
    exact PureIndex.admissible_append (by omega) (by omega) hiz hjz
  refine ⟨⟨E.coeff, E.measurable_coeff, E.index, ?_⟩,
    (Eε.add EZ).admissible_add ER (Eε.admissible_add EZ (h0 ε) hE) hER, ?_⟩
  · simpa only [E, E2, EP, ER, Z, Pi.add_apply] using E.dominates
  change E.norm CX profile q ≤ _
  dsimp only [E]
  rw [Expansion.norm_add, Expansion.norm_add]
  have hconst (a : ℝ≥0∞) {q' : ℝ≥0∞} (hq' : q' ≠ 0) :
      eLpNorm (fun _ : Ω ↦ a) q' μ = a := by
    rw [eLpNorm_const _ hq' (NeZero.ne μ)]
    simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
  have hε : Eε.norm CX profile q = ε := by
    dsimp only [Eε]
    rw [Expansion.norm_ofOutside, hconst ε (zero_lt_one.trans_le hq).ne']
  have hq₂ : 1 ≤ 2 * q := hq.trans (le_mul_of_one_le_left' one_le_two)
  have heZ (q' : ℝ≥0∞) :
      EZ.norm CX profile q' = 4 * ENNReal.ofReal (Real.exp CX) * eLpNorm F q' μ := by
    simp [EZ, Expansion.norm, PureIndex.profile]
  have hP : EP.norm CX profile (2 * q) ≤
      1 + 2 * (4 * ENNReal.ofReal (Real.exp CX) * eLpNorm F (2 * q) μ) := by
    dsimp only [EP, E1]
    rw [Expansion.norm_add, Expansion.norm_ofOutside, hconst 1 (zero_lt_one.trans_le hq₂).ne']
    exact add_le_add_right ((EZ.norm_mulOutside_const_le hout 2 CX profile (2 * q)).trans_eq (by rw [heZ])) _
  rw [hε]
  have hqle : q ≤ 2 * q := le_mul_of_one_le_left' one_le_two
  have hb := (EZ.norm_mono CX profile hqle).trans (heZ _).le
  exact add_le_add (add_le_add_right hb ε)
    ((R.norm_mul_le EP le_rfl le_rfl hout CX profile hq hqt).trans (mul_le_mul_right hP _))

end AnomalousScaling.Weighted
