module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import AnomalousScaling.Root.CountBC.SumExpansion

/-!
# Expansions of the chain majorant

The polynomial at AZ 09:430 adds one error factor in the energy term
and two in the fractional term. The fresh-band multipliers have degree
zero and do not consume the degree budget.
-/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {Ω Atom : Type} {m : MeasurableSpace Ω}
variable {μ : @Measure Ω m} {out : MeasurableSpace Ω}
variable {cExp : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞}

private theorem freshExpansion_mul_admissible {ι κ : Type} [Countable ι] [Countable κ]
    {Y Z : Ω → ℝ≥0∞} (E : Expansion ι μ out cExp err Y) (F : Expansion κ μ out cExp err Z)
    {D₁ D₂ : ℕ} (hE : ∀ i, (E.index i).Admissible D₁ 0)
    (hF : ∀ i, (F.index i).Admissible D₂ 0) :
    ∀ i, ((E.mul F le_rfl le_rfl).index i).Admissible (D₁ + D₂) 0 := by
  intro i
  exact E.admissible_mul F le_rfl le_rfl (add_le_add (hE i.1).1 (hF i.2).1)
    (by simpa only [add_zero] using add_le_add (hE i.1).2.1 (hF i.2).2.1)
    (hE i.1).2.2 (hF i.2).2.2

/-- At one chain cube, the polynomial in AZ 09:430 has degree at most
two error degrees above the window budget. The bound is the explicit
Hölder estimate at the enlarged moment orders. -/
private theorem exists_freshChain_cubeExpansion [IsProbabilityMeasure μ]
    {ι₁ ι₂ ι₀ ιν : Type} [Countable ι₁] [Countable ι₂] [Countable ι₀] [Countable ιν]
    (hout : out ≤ m) {Y₁ Y₂ Y₀ Yn X : Ω → ℝ≥0∞} (hX : Measurable[out] X)
    (E₁ : Expansion ι₁ μ out cExp err Y₁) (E₂ : Expansion ι₂ μ out cExp err Y₂)
    (E₀ : Expansion ι₀ μ out cExp err Y₀) (En : Expansion ιν μ out cExp err Yn)
    {D : ℕ} (h₁ : ∀ i, (E₁.index i).Admissible 3 0) (h₂ : ∀ i, (E₂.index i).Admissible 3 0)
    (h₀ : ∀ i, (E₀.index i).Admissible D 0) (hn : ∀ i, (En.index i).Admissible D 0)
    (a b : ℝ≥0∞) (CX : ℝ) (profile : ℕ → ℝ≥0∞) :
    ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : Expansion ι μ out cExp err
          (fun ω ↦ Y₁ ω * Y₀ ω + (a * Y₂ ω * (1 + Y₂ ω) * Y₀ ω + b * Yn ω) * X ω),
        (∀ i, (E.index i).Admissible (D + 6) 0) ∧
        ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
          E.norm CX profile q ≤
            E₁.norm CX profile (2 * q) * E₀.norm CX profile (2 * q) +
            (E₂.norm CX profile (8 * q) * (1 + E₂.norm CX profile (8 * q)) *
              E₀.norm CX profile (4 * q) *
                eLpNorm (fun ω ↦ a * X ω) (2 * q) μ +
              En.norm CX profile (2 * q) * eLpNorm (fun ω ↦ b * X ω) (2 * q) μ) := by
  let Em := E₁.mul E₀ le_rfl le_rfl
  let Eone : Expansion Unit μ out cExp err (fun _ ↦ 1) := Expansion.ofOutside measurable_const
  have heone (i : Unit) : (Eone.index i).Admissible 3 0 :=
    ⟨Nat.zero_le _, le_rfl, fun _ hj ↦ (List.not_mem_nil hj).elim⟩
  let Ea : Expansion Unit μ out cExp err (fun ω ↦ a * X ω) :=
    Expansion.ofOutside (hX.const_mul a)
  let Eb : Expansion Unit μ out cExp err (fun ω ↦ b * X ω) :=
    Expansion.ofOutside (hX.const_mul b)
  have heab (t : ℝ≥0∞) (i : Unit) :
      ((Expansion.ofOutside (μ := μ) (countExp := cExp) (error := err)
        (hX.const_mul t)).index i).Admissible 0 0 :=
    ⟨le_rfl, le_rfl, fun _ hj ↦ (List.not_mem_nil hj).elim⟩
  let F₂ := E₂.mul (Eone.add E₂) le_rfl le_rfl
  let F₃ := F₂.mul E₀ le_rfl le_rfl
  let F₄ := F₃.mul Ea le_rfl le_rfl
  let N := En.mul Eb le_rfl le_rfl
  let P := Em.add (F₄.add N)
  have hp (i : _) : (P.index i).Admissible (D + 6) 0 := by
    have widen {j : PureIndex Atom} {e : ℕ} (h : j.Admissible e 0) (he : e ≤ D + 6) :
        j.Admissible (D + 6) 0 := ⟨h.1.trans he, h.2⟩
    refine Em.admissible_add (F₄.add N) (fun j ↦
      widen (freshExpansion_mul_admissible E₁ E₀ h₁ h₀ j) (by omega)) ?_ i
    refine F₄.admissible_add N (fun j ↦ ?_) (fun j ↦
      widen (freshExpansion_mul_admissible En Eb hn (heab b) j) (by omega))
    exact widen (freshExpansion_mul_admissible F₃ Ea
      (freshExpansion_mul_admissible F₂ E₀
        (freshExpansion_mul_admissible E₂ (Eone.add E₂) h₂ (Eone.admissible_add E₂ heone h₂))
        h₀) (heab a) j) (by omega)
  refine ⟨_, inferInstance, ⟨P.coeff, P.measurable_coeff, P.index, ?_⟩, hp, ?_⟩
  · filter_upwards [P.dominates] with ω hw
    refine le_trans (le_of_eq ?_) hw
    ring
  · intro q hq hqt
    change P.norm CX profile q ≤ _
    change (Em.add (F₄.add N)).norm CX profile q ≤ _
    rw [Em.norm_add, F₄.norm_add]
    refine add_le_add (E₁.norm_mul_le E₀ le_rfl le_rfl hout _ _ hq hqt) ?_
    have hq₂ : 1 ≤ 2 * q := by calc
      _ ≤ 2 * 1 := by norm_num
      _ ≤ _ := mul_le_mul' le_rfl hq
    have hq₂t : 2 * q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hqt
    have hq₄ : 1 ≤ 2 * (2 * q) := hq₂.trans (le_mul_of_one_le_left' (by norm_num))
    have hq₄t : 2 * (2 * q) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hq₂t
    have h₄ := F₃.norm_mul_le Ea le_rfl le_rfl hout CX profile hq hqt
    have h₃ := F₂.norm_mul_le E₀ le_rfl le_rfl hout CX profile hq₂ hq₂t
    have h₂' := E₂.norm_mul_le (Eone.add E₂) le_rfl le_rfl hout CX profile hq₄ hq₄t
    have hq₈ : 2 * (2 * (2 * q)) = (8 : ℝ≥0∞) * q := by
      rw [← mul_assoc, ← mul_assoc]
      norm_num
    have hqfour : 2 * (2 * q) = (4 : ℝ≥0∞) * q := by
      rw [← mul_assoc]
      norm_num
    have hOn : Eone.norm CX profile (8 * q) = 1 := by
      rw [Expansion.norm_ofOutside measurable_const,
        eLpNorm_const (1 : ℝ≥0∞) (by positivity) (IsProbabilityMeasure.ne_zero _)]
      simp
    rw [hq₈, Eone.norm_add, hOn, hqfour] at h₂'
    rw [hqfour] at h₃
    refine add_le_add (h₄.trans (mul_le_mul' (h₃.trans (mul_le_mul' h₂' le_rfl)) ?_)) ?_
    · exact (Expansion.norm_ofOutside (hX.const_mul a) CX profile _).le
    · exact (En.norm_mul_le Eb le_rfl le_rfl hout CX profile hq hqt).trans
        (mul_le_mul' le_rfl (Expansion.norm_ofOutside (hX.const_mul b) CX profile _).le)

/-- Concatenating the cube expansions retains their common degree cap.
The consumed moments are at most eight times the target order. -/
theorem exists_freshChain_sumExpansion [IsProbabilityMeasure μ] {K ι₀ ιν : Type}
    [Countable ι₀] [Countable ιν] (hout : out ≤ m) (S : Finset K)
    {Y₀ Yn : Ω → ℝ≥0∞} (Y₁ Y₂ X : K → Ω → ℝ≥0∞)
    (hX : ∀ j ∈ S, Measurable[out] (X j))
    (E₀ : Expansion ι₀ μ out cExp err Y₀) (En : Expansion ιν μ out cExp err Yn)
    {D : ℕ} (h₀ : ∀ i, (E₀.index i).Admissible D 0) (hn : ∀ i, (En.index i).Admissible D 0)
    (a b : ℝ≥0∞) (CX : ℝ) (profile : ℕ → ℝ≥0∞) {Q : ℝ≥0∞} (hQ : Q ≠ ⊤)
    (A₁ A₂ : K → ℝ≥0∞) (A₀ An B₁ B₂ : ℝ≥0∞)
    (hY : ∀ j ∈ S, ∃ (ι₁ ι₂ : Type) (hι₁ : Countable ι₁) (hι₂ : Countable ι₂),
      let : Countable ι₁ := hι₁
      let : Countable ι₂ := hι₂
      ∃ (E₁ : Expansion ι₁ μ out cExp err (Y₁ j)) (E₂ : Expansion ι₂ μ out cExp err (Y₂ j)),
        (∀ i, (E₁.index i).Admissible 3 0) ∧ (∀ i, (E₂.index i).Admissible 3 0) ∧
        ∀ q ∈ Set.Icc 1 (8 * Q), E₁.norm CX profile q ≤ A₁ j ∧ E₂.norm CX profile q ≤ A₂ j)
    (hW : ∀ q ∈ Set.Icc 1 (4 * Q), E₀.norm CX profile q ≤ A₀ ∧ En.norm CX profile q ≤ An)
    (hB : ∀ j ∈ S, ∀ q ∈ Set.Icc 1 (2 * Q),
      eLpNorm (fun ω ↦ a * X j ω) q μ ≤ B₁ ∧ eLpNorm (fun ω ↦ b * X j ω) q μ ≤ B₂) :
    ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : Expansion ι μ out cExp err
          (fun ω ↦ ∑ j ∈ S, (Y₁ j ω * Y₀ ω +
            (a * Y₂ j ω * (1 + Y₂ j ω) * Y₀ ω + b * Yn ω) * X j ω)),
        (∀ i, (E.index i).Admissible (D + 6) 0) ∧
        ∀ q ∈ Set.Icc 1 Q, E.norm CX profile q ≤
          ∑ j ∈ S, (A₁ j * A₀ + (A₂ j * (1 + A₂ j) * A₀ * B₁ + An * B₂)) := by
  let bound (j : K) (q : ℝ≥0∞) := if q ∈ Set.Icc 1 Q then
    A₁ j * A₀ + (A₂ j * (1 + A₂ j) * A₀ * B₁ + An * B₂) else ⊤
  obtain ⟨ι, hi, E, hE, hEn⟩ := Expansion.exists_finset_sum S
    (fun j ω ↦ Y₁ j ω * Y₀ ω + (a * Y₂ j ω * (1 + Y₂ j ω) * Y₀ ω + b * Yn ω) * X j ω)
    CX profile bound (D := D + 6) (a := 0) (fun j hj ↦ by
      obtain ⟨ι₁, ι₂, hi₁, hi₂, E₁, E₂, h₁, h₂, hYq⟩ := hY j hj
      let : Countable ι₁ := hi₁
      let : Countable ι₂ := hi₂
      obtain ⟨κ, hκ, F, hF, hFn⟩ :=
        exists_freshChain_cubeExpansion hout (hX j hj) E₁ E₂ E₀ En h₁ h₂ h₀ hn a b CX profile
      refine ⟨κ, hκ, F, hF, fun q ↦ ?_⟩
      by_cases hq : q ∈ Set.Icc 1 Q
      · have ht : q ≠ ⊤ := ne_top_of_le_ne_top hQ hq.2
        have hscale {t : ℝ≥0∞} (ht : 1 ≤ t) : t * q ∈ Set.Icc 1 (t * Q) := by
          exact ⟨by simpa only [one_mul] using mul_le_mul' ht hq.1, mul_le_mul' le_rfl hq.2⟩
        have hq₂ := hscale (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hq₄ := hscale (by norm_num : (1 : ℝ≥0∞) ≤ 4)
        have hq₈ := hscale (by norm_num : (1 : ℝ≥0∞) ≤ 8)
        have hq₂₄ : 2 * q ∈ Set.Icc 1 (4 * Q) :=
          ⟨hq₂.1, hq₂.2.trans (mul_le_mul' (by norm_num) le_rfl)⟩
        have hq₂₈ : 2 * q ∈ Set.Icc 1 (8 * Q) :=
          ⟨hq₂.1, hq₂.2.trans (mul_le_mul' (by norm_num) le_rfl)⟩
        rw [show bound j q = _ from ite_eq_left hq]
        exact (hFn q hq.1 ht).trans (add_le_add
          (mul_le_mul' (hYq _ hq₂₈).1 (hW _ hq₂₄).1)
          (add_le_add (mul_le_mul' (mul_le_mul'
            (mul_le_mul' (hYq _ hq₈).2 (add_le_add le_rfl (hYq _ hq₈).2))
            (hW _ hq₄).1) (hB j hj _ hq₂).1)
            (mul_le_mul' (hW _ hq₂₄).2 (hB j hj _ hq₂).2)))
      · exact le_top.trans_eq (ite_eq_right hq).symm)
  exact ⟨ι, hi, E, hE, fun q hq ↦ (hEn q).trans_eq
    (Finset.sum_congr rfl fun j _ ↦ ite_eq_left hq)⟩

end AnomalousScaling.TwoLevel
