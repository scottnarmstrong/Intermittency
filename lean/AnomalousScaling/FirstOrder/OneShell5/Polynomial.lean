module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The polynomial in the good-event remainder

The last two factors of (e.fo.rem) are a cubic polynomial of the sum
of the errors. Its expansion has degree at most nine.
-/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Compose a degree-three, rate-zero error expansion with the polynomial
((1+aY)^2(Y+b)) from AZ 13:421. -/
theorem exists_oneShell_remainder_polynomial {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ]
    {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside ce error Y) (hE : ∀ i, (E.index i).Admissible 3 0)
    (a b : ℝ≥0∞) :
    ∃ F : Expansion (Expansion.PowerIndex (Unit ⊕ ι) 1 × (ι ⊕ Unit))
        μ outside ce error (fun ω ↦ (1 + a * Y ω) ^ 2 * (Y ω + b)),
      (∀ j, (F.index j).Admissible 9 0) ∧
      ∀ CX rad q, 1 ≤ q → q ≠ ⊤ → ∀ A : ℝ≥0∞, E.norm CX rad (4 * q) ≤ A →
        F.norm CX rad q ≤ (1 + a * A) ^ 2 * (A + b) := by
  let : MeasurableSpace Ω := m
  let E₁ : Expansion Unit μ outside ce error (fun _ ↦ 1) := Expansion.ofOutside measurable_const
  let Eb : Expansion Unit μ outside ce error (fun _ ↦ b) := Expansion.ofOutside measurable_const
  let Ea := E.mulOutside (Z := fun _ ↦ a) measurable_const
  let S := E₁.add Ea
  let T := E.add Eb
  let F := (S.power 1).mul T le_rfl le_rfl
  have hc : (PureIndex.mk 0 ([] : List (Atom × ℕ))).Admissible 3 0 :=
    ⟨Nat.zero_le _, le_rfl, fun _ hj ↦ (List.not_mem_nil hj).elim⟩
  have hS : ∀ j, (S.index j).Admissible 3 0 :=
    E₁.admissible_add Ea (fun _ ↦ hc) hE
  have hT : ∀ j, (T.index j).Admissible 3 0 :=
    E.admissible_add Eb hE (fun _ ↦ hc)
  refine ⟨F, ?_, ?_⟩
  · intro j
    obtain ⟨hd₁, hr₁, ha₁⟩ := S.admissible_power hS 1 j.1
    obtain ⟨hd₂, hr₂, ha₂⟩ := hT j.2
    exact (S.power 1).admissible_mul T le_rfl le_rfl
      (by omega) (by omega) ha₁ ha₂
  intro CX rad q hq hqt A hA
  have h2q : 1 ≤ 2 * q := hq.trans (le_mul_of_one_le_left' one_le_two)
  have h4q : 1 ≤ 4 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h2qt : 2 * q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hqt
  have hcNorm (c r : ℝ≥0∞) (hr : 1 ≤ r) :
      eLpNorm (fun _ : Ω ↦ c) r μ = c := by
    rw [eLpNorm_const _ (zero_lt_one.trans_le hr).ne' (IsProbabilityMeasure.ne_zero _),
      enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
  have hSn : S.norm CX rad (4 * q) ≤ 1 + a * A := by
    rw [Expansion.norm_add, Expansion.norm_ofOutside, hcNorm _ _ h4q]
    exact add_le_add_right ((E.norm_mulOutside_const_le hout a CX rad _).trans
      (mul_le_mul_right hA a)) _
  have hTn : T.norm CX rad (2 * q) ≤ A + b := by
    rw [Expansion.norm_add, Expansion.norm_ofOutside, hcNorm _ _ h2q]
    refine add_le_add_left ((E.norm_mono CX rad ?_).trans hA) _
    exact mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) q
  refine ((S.power 1).norm_mul_le T le_rfl le_rfl hout CX rad hq hqt).trans
    (mul_le_mul' ?_ hTn)
  have hn := S.norm_power_le hout CX rad h2q h2qt 1
  have he : (((1 : ℕ) : ℝ≥0∞) + 1) * (2 * q) = 4 * q := by
    rw [Nat.cast_one, one_add_one_eq_two, ← mul_assoc]
    norm_num
  rw [he] at hn
  exact hn.trans (pow_le_pow_left' hSn 2)

end AnomalousScaling.FirstOrder
