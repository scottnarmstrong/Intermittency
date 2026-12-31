module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Expansions with bounded degree, rate and norm

`HasLocExpansion` records that a nonnegative variable has an expansion in the sense of AZ
Definition `d.root.expansion` whose indices have base radii and at most a given degree and rate,
and whose norm at one order is at most `B`. The calculus of Lemma `l.root.calculus`(a) is then
a calculus of these four numbers, as it is used in `sections/12-local-stability.tex:398-415`.
-/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {Ω Atom : Type*} {m : MeasurableSpace Ω}

/-- `Y` has an expansion over `outside` with base radii, degree at most `deg`, rate at most
`rate` and norm at the order `q` at most `B`. -/
@[expose] def HasLocExpansion (μ : @Measure Ω m) (outside : MeasurableSpace Ω)
    (countExp : Ω → ℝ≥0∞) (error : Atom × ℕ → Ω → ℝ≥0∞) (CX : ℝ) (profile : ℕ → ℝ≥0∞)
    (deg rate : ℕ) (q : ℝ≥0∞) (Y : Ω → ℝ≥0∞) (B : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (E : Expansion (m := m) ι μ outside countExp error Y),
    (∀ α, (E.index α).Admissible deg rate) ∧ E.norm CX profile q ≤ B

variable {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞}
  {error : Atom × ℕ → Ω → ℝ≥0∞} {CX : ℝ} {profile : ℕ → ℝ≥0∞} {deg rate deg' rate' : ℕ}
  {q q' B B' : ℝ≥0∞} {Y Z : Ω → ℝ≥0∞}

/-- Domination, larger degree and rate, a smaller order and a larger bound. -/
theorem HasLocExpansion.mono [hμ : @IsProbabilityMeasure Ω m μ]
    (h : HasLocExpansion μ outside countExp error CX profile deg rate q Y B)
    (hZ : ∀ᵐ ω ∂μ, Z ω ≤ Y ω) (hdeg : deg ≤ deg') (hrate : rate ≤ rate') (hq : q' ≤ q)
    (hB : B ≤ B') :
    HasLocExpansion μ outside countExp error CX profile deg' rate' q' Z B' := by
  obtain ⟨ι, hι, E, hE, hn⟩ := h
  refine ⟨ι, hι, ⟨E.coeff, E.measurable_coeff, E.index, ?_⟩, fun α ↦ ?_, ?_⟩
  · filter_upwards [E.dominates, hZ] with ω h₁ h₂ using h₂.trans h₁
  · exact ⟨(hE α).1.trans hdeg, (hE α).2.1.trans hrate, (hE α).2.2⟩
  · exact ((E.norm_mono CX profile hq).trans hn).trans hB

/-- A variable measurable over `outside` has degree and rate zero. -/
theorem HasLocExpansion.of_outside (hY : Measurable[outside] Y) (h : eLpNorm Y q μ ≤ B) :
    HasLocExpansion μ outside countExp error CX profile 0 0 q Y B := by
  refine ⟨Unit, inferInstance, Expansion.ofOutside hY, fun _ ↦ ?_, ?_⟩
  · exact ⟨le_rfl, le_rfl, fun j hj ↦ absurd hj List.not_mem_nil⟩
  · rwa [Expansion.norm_ofOutside]

theorem HasLocExpansion.const [hμ : @IsProbabilityMeasure Ω m μ] (c : ℝ≥0∞) (hq : q ≠ 0) :
    HasLocExpansion μ outside countExp error CX profile 0 0 q (fun _ ↦ c) c := by
  refine HasLocExpansion.of_outside measurable_const ?_
  rw [eLpNorm_const c hq (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
    mul_one, enorm_eq_self]

/-- A pure factor with base radii. -/
theorem HasLocExpansion.pure [hμ : @IsProbabilityMeasure Ω m μ] (j : PureIndex Atom)
    (hj : j.Admissible deg rate) (hq : q ≠ 0) :
    HasLocExpansion μ outside countExp error CX profile deg rate q
      (j.eval countExp error) (j.profile CX profile) := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ ↦ 1, fun _ ↦ measurable_const, fun _ ↦ j,
    ae_of_all _ fun ω ↦ by simp⟩, fun _ ↦ hj, ?_⟩
  simp only [Expansion.norm, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [eLpNorm_const (1 : ℝ≥0∞) hq (IsProbabilityMeasure.ne_zero μ), measure_univ,
    ENNReal.one_rpow, mul_one, enorm_eq_self, mul_one]

theorem HasLocExpansion.add
    (h : HasLocExpansion μ outside countExp error CX profile deg rate q Y B)
    (h' : HasLocExpansion μ outside countExp error CX profile deg rate q Z B') :
    HasLocExpansion μ outside countExp error CX profile deg rate q
      (fun ω ↦ Y ω + Z ω) (B + B') := by
  obtain ⟨ι, hι, E, hE, hn⟩ := h
  obtain ⟨ι', hι', E', hE', hn'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, E.add E', E.admissible_add E' hE hE', ?_⟩
  rw [E.norm_add]
  exact add_le_add hn hn'

theorem HasLocExpansion.sum [hμ : @IsProbabilityMeasure Ω m μ] {K : Type*} (s : Finset K)
    {Y : K → Ω → ℝ≥0∞} {B : K → ℝ≥0∞} (hq : q ≠ 0)
    (h : ∀ k ∈ s, HasLocExpansion μ outside countExp error CX profile deg rate q (Y k) (B k)) :
    HasLocExpansion μ outside countExp error CX profile deg rate q
      (fun ω ↦ ∑ k ∈ s, Y k ω) (∑ k ∈ s, B k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasLocExpansion.const (0 : ℝ≥0∞) hq).mono (ae_of_all _ fun _ ↦ le_rfl)
      (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

theorem HasLocExpansion.const_mul (hout : outside ≤ m)
    (h : HasLocExpansion μ outside countExp error CX profile deg rate q Y B) (c : ℝ≥0∞) :
    HasLocExpansion μ outside countExp error CX profile deg rate q
      (fun ω ↦ c * Y ω) (c * B) := by
  obtain ⟨ι, hι, E, hE, hn⟩ := h
  exact ⟨ι, hι, E.mulOutside (Z := fun _ ↦ c) measurable_const, hE,
    (E.norm_mulOutside_const_le hout c CX profile q).trans (mul_le_mul' le_rfl hn)⟩

/-- Products: degrees and rates add, and each factor is bounded at the doubled order. -/
theorem HasLocExpansion.mul (hout : outside ≤ m) (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (h : HasLocExpansion μ outside countExp error CX profile deg rate (2 * q) Y B)
    (h' : HasLocExpansion μ outside countExp error CX profile deg' rate' (2 * q) Z B') :
    HasLocExpansion μ outside countExp error CX profile (deg + deg') (rate + rate') q
      (fun ω ↦ Y ω * Z ω) (B * B') := by
  obtain ⟨ι, hι, E, hE, hn⟩ := h
  obtain ⟨ι', hι', E', hE', hn'⟩ := h'
  refine ⟨ι × ι', inferInstance, E.mul E' le_rfl le_rfl, fun α ↦ ?_,
    (E.norm_mul_le E' le_rfl le_rfl hout CX profile hq hqt).trans (mul_le_mul' hn hn')⟩
  exact E.admissible_mul E' le_rfl le_rfl (add_le_add (hE α.1).1 (hE' α.2).1)
    (add_le_add (hE α.1).2.1 (hE' α.2).2.1) (hE α.1).2.2 (hE' α.2).2.2

/-- Powers: the factor is bounded at `n + 1` times the order. -/
theorem HasLocExpansion.pow (hout : outside ≤ m) (hq : 1 ≤ q) (hqt : q ≠ ⊤) (n : ℕ)
    (h : HasLocExpansion μ outside countExp error CX profile deg rate ((↑n + 1) * q) Y B) :
    HasLocExpansion μ outside countExp error CX profile ((n + 1) * deg) ((n + 1) * rate) q
      (fun ω ↦ Y ω ^ (n + 1)) (B ^ (n + 1)) := by
  obtain ⟨ι, hι, E, hE, hn⟩ := h
  have : Countable (Expansion.PowerIndex ι n) := inferInstance
  exact ⟨Expansion.PowerIndex ι n, this, E.power n, E.admissible_power hE n,
    (E.norm_power_le hout CX profile hq hqt n).trans (pow_le_pow_left' hn _)⟩

end AnomalousScaling.LocalStability
