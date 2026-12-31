module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Existence.Holder
import IntermittentField.Exponents.Existence.Seq
import IntermittentField.Genealogy.Descent.Average

/-!
# The structure functions of orders below one: interpolation in the order

For `0 < p < 1` and `t > 0` the moment of order `p` is bounded below by the moments of orders `1` and `1 + t` (Hölder) and
above by the moment of order `1` (Lyapunov): proof of Proposition 6.3 of *The multifractal structure*
(`sections/06-pressure.tex:72`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.OrderOne.Below

/-- At positive viscosity the structure functions of all orders are the averaged moments of one finite family. -/
private theorem exists_moment_family {d : ℕ} (M : ABKModel d) (e' : Vec d) {m n : ℤ} (hm : n + 2 ≤ m)
    (h0 : 0 < structureFn M e' 1 m n hm) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → (ℤ → ShellField d) → ℝ),
      (∀ i ω, 0 ≤ g i ω) ∧ (∀ i, AEMeasurable (g i) M.P.toMeasure) ∧
      ∀ q : ℝ, structureFn M e' q m n hm = exexistMom M.P.toMeasure g q := by
  have := neZero_of_model M
  have := (finite_cellIndex d n (m - 2)).fintype
  have heq (q : ℝ) : structureFn M e' q m n hm = exexistMom M.P.toMeasure
      (fun (y : cellIndex d n (m - 2)) ω ↦ Book.Ch02.vecNorm (matVecMul (matTranspose
        (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω)) e')) q := by
    simp only [structureFn, exexistMom, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine ⟨_, inferInstance, ?_, _, fun _ _ ↦ Book.Ch02.vecNorm_nonneg _, fun y ↦ ?_, heq⟩
  · by_contra hne
    rw [not_nonempty_iff] at hne
    rw [heq] at h0
    simp [exexistMom] at h0
  · have hB : Measurable (cellMatrix M.nu_pos hm (z := 0) (z' := (y : Fin d → ℤ)) (by simp)) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ measurable_cellMatrix M.nu_pos hm _ i j
    exact ((gndesc_continuous_vecNorm_transpose e').measurable.comp hB).aemeasurable

/-- **Extrapolation to an order `p < 1`.** With `f(q) = log 𝒮_q(m; n)`,
`f(1) - (1 - p)/t (f(1 + t) - f(1)) ≤ f(p) ≤ p f(1)`. -/
theorem log_structureFn_mem_of_lt_one {d : ℕ} (M : ABKModel d) (e' : Vec d) {m n : ℤ} (hm : n + 2 ≤ m)
    (hS : ∀ q : ℝ, 0 < q → 0 < structureFn M e' q m n hm ∧ structureFn M e' q m n hm < ⊤)
    {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    Real.log (structureFn M e' 1 m n hm).toReal - (1 - p) / t *
        (Real.log (structureFn M e' (1 + t) m n hm).toReal - Real.log (structureFn M e' 1 m n hm).toReal) ≤
      Real.log (structureFn M e' p m n hm).toReal ∧
    Real.log (structureFn M e' p m n hm).toReal ≤ p * Real.log (structureFn M e' 1 m n hm).toReal := by
  have hr : 0 < 1 + t - p := by linarith only [hp1, ht]
  have ht' : 0 < 1 + t := by linarith only [ht]
  have hθ : 0 < t / (1 + t - p) := div_pos ht hr
  have hθ1 : t / (1 + t - p) < 1 := (div_lt_one hr).2 (by linarith only [hp1])
  obtain ⟨ι, _, _, g, h0, hg, heq⟩ := exists_moment_family M e' hm (hS 1 one_pos).1
  constructor
  · have h := exexistMom_convex g h0 hg hp ht' hθ hθ1
    rw [show t / (1 + t - p) * p + (1 - t / (1 + t - p)) * (1 + t) = 1 by field_simp; ring,
      ← heq, ← heq, ← heq] at h
    have h := mul_le_mul_of_nonneg_left (exexist_log_convex hθ hθ1 (hS p hp) (hS _ ht') (hS 1 one_pos) h)
      (div_pos hr ht).le
    generalize Real.log (structureFn M e' 1 m n hm).toReal = a at h ⊢
    generalize Real.log (structureFn M e' p m n hm).toReal = b at h ⊢
    generalize Real.log (structureFn M e' (1 + t) m n hm).toReal = c at h ⊢
    rw [show (1 + t - p) / t * (t / (1 + t - p) * b + (1 - t / (1 + t - p)) * c) = b + (1 - p) / t * c by
        field_simp; ring,
      show (1 + t - p) / t * a = a + (1 - p) / t * a by field_simp; ring] at h
    linarith only [h]
  · have h := exexistMom_mono g h0 hg hp hp1.le
    rw [← heq, ← heq, div_one] at h
    exact exexist_log_mono hp (hS 1 one_pos) (hS p hp) h

end ScalarMultifractal.OrderOne.Below
