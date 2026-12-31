module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Compact

/-!
# Pointwise bounds on a path and its compensator

For a continuous `f : ℝ≥0 → ℝ`, `|f t| ≤ ⨆ u ≤ s, |f u|` for `t ≤ s`; and the compensated squared
increment `D = (f v - f u)² - (a v - a u)` of a nondecreasing `a` with `a 0 = 0` satisfies
`D² ≤ 32 ((⨆ u ≤ s, |f u|)⁴ + a_s²)`.
-/

public section

open Set
open scoped NNReal

namespace LagrangianIntermittency.Laws.QuadVar

/-- A continuous function is bounded on `[0, s]` by its supremum there. -/
lemma llqv_le_sup {f : ℝ≥0 → ℝ} (hf : Continuous f) {s t : ℝ≥0} (hts : t ≤ s) :
    |f t| ≤ ⨆ u ≤ s, |f u| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) s)).bddAbove_image
    (f := fun u ↦ |f u|) hf.abs.continuousOn
  have hbdd : BddAbove (range fun u : ℝ≥0 ↦ ⨆ _ : u ≤ s, |f u|) :=
    ⟨max C 0, by
      rintro _ ⟨u, rfl⟩
      exact Real.iSup_le (fun hu ↦ (hC (mem_image_of_mem _ ⟨zero_le, hu⟩)).trans (le_max_left _ _)) (le_max_right _ _)⟩
  exact le_ciSup_of_le hbdd t (le_ciSup (f := fun _ : t ≤ s ↦ |f t|) (Set.finite_range _).bddAbove hts)

/-- A nondegenerate bound for the nonnegative compensator and the squared compensated increment. -/
lemma llqv_sq_le {f a : ℝ≥0 → ℝ} {s u v : ℝ≥0} {S : ℝ} (hS : ∀ t ≤ s, |f t| ≤ S)
    (hmono : Monotone a) (hA0 : a 0 = 0) (huv : u ≤ v) (hv : v ≤ s) :
    ((f v - f u) ^ 2 - (a v - a u)) ^ 2 ≤ 32 * (S ^ 4 + a s ^ 2) := by
  have h1 := hS v hv
  have h2 := hS u (huv.trans hv)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans h1
  have hd : |f v - f u| ≤ 2 * S := (abs_sub _ _).trans (by linarith)
  have hx : (f v - f u) ^ 2 ≤ (2 * S) ^ 2 := sq_le_sq.2 (hd.trans (le_abs_self _))
  have ha0 : 0 ≤ a v - a u := sub_nonneg.2 (hmono huv)
  have ha1 : a v - a u ≤ a s := by
    have := hmono (zero_le : (0 : ℝ≥0) ≤ u)
    have := hmono hv
    linarith
  have hx4 : ((f v - f u) ^ 2) ^ 2 ≤ ((2 * S) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hx 2
  have hy : (a v - a u) ^ 2 ≤ a s ^ 2 := pow_le_pow_left₀ ha0 ha1 2
  nlinarith [sq_nonneg ((f v - f u) ^ 2 + (a v - a u))]

/-- Domination of the error term `m² A + m⁴ + a A` of the second-moment bound. -/
lemma llqv_g_le {m a A S : ℝ} (hm : 0 ≤ m) (hmS : m ≤ 2 * S) (ha : 0 ≤ a) (haA : a ≤ 2 * A) :
    m ^ 2 * A + m ^ 4 + a * A ≤ 18 * (S ^ 4 + A ^ 2) := by
  have hA : 0 ≤ A := by nlinarith
  have hS : 0 ≤ S := by linarith
  have h1 : m ^ 2 ≤ 4 * S ^ 2 := by nlinarith
  have h2 : m ^ 4 ≤ 16 * S ^ 4 := by
    have := pow_le_pow_left₀ hm hmS 4
    nlinarith
  have h3 : m ^ 2 * A ≤ 4 * S ^ 2 * A := mul_le_mul_of_nonneg_right h1 hA
  have h4 : a * A ≤ 2 * A ^ 2 := by nlinarith
  nlinarith [sq_nonneg (S ^ 2 - A)]

end LagrangianIntermittency.Laws.QuadVar
