module

public import LagrangianIntermittency.Laws.QuadVar.Modulus
public import Mathlib.Probability.Martingale.Basic
import LagrangianIntermittency.Laws.QuadVar.Orthogonal
import LagrangianIntermittency.Laws.QuadVar.Increment
import LagrangianIntermittency.Laws.QuadVar.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Order.Lattice

/-!
# The second-moment bound for the partition sums

For `X`, `X² − A` martingales with `A` nondecreasing, `A 0 = 0` and
`(⨆ t ≤ s, |X t|)⁴ + A_s²` integrable, the partition sum `∑ (ΔX_i)² − A_s` over the uniform
partition into `k + 1` intervals is in `L²` with `𝔼(∑ (ΔX_i)² − A_s)² ≤ 4 𝔼 g_k`,
`g_k = m_k² A_s + m_k⁴ + a_k A_s`, where `m_k`, `a_k` are the moduli of `X` and `A` over the partition.
-/

public section

open MeasureTheory Finset
open scoped NNReal

namespace LagrangianIntermittency.Laws.QuadVar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The error term `m_k² A_s + m_k⁴ + a_k A_s` of the second-moment bound. -/
@[expose] noncomputable def llqv_g (X A : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  llqv_modulus (fun t ↦ X t ω) s k ^ 2 * A s ω + llqv_modulus (fun t ↦ X t ω) s k ^ 4
    + llqv_modulus (fun t ↦ A t ω) s k * A s ω

/-- The partition sum of squared increments minus `A_s`. -/
@[expose] noncomputable def llqv_err (X A : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range (k + 1), (X (llqv_pt s k (i + 1)) ω - X (llqv_pt s k i) ω) ^ 2 - A s ω

/-- The second-moment bound: `llqv_err` is in `L²`, `llqv_g` is measurable, nonnegative and
dominated by `18 ((⨆ t ≤ s, |X t|)⁴ + A_s²)`, and `𝔼 err² ≤ 4 𝔼 g`. -/
lemma llqv_second_moment_le (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    {X A : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hXA : Martingale (fun t ω ↦ X t ω ^ 2 - A t ω) ℱ P)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) (hAmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hA0 : ∀ ω, A 0 ω = 0) (s : ℝ≥0)
    (hint : Integrable (fun ω ↦ (⨆ t ≤ s, |X t ω|) ^ 4 + A s ω ^ 2) P) (k : ℕ) :
    MemLp (llqv_err X A s k) 2 P ∧ Measurable (llqv_g X A s k) ∧
      (∀ ω, 0 ≤ llqv_g X A s k ω ∧
        llqv_g X A s k ω ≤ 18 * ((⨆ t ≤ s, |X t ω|) ^ 4 + A s ω ^ 2)) ∧
      ∫ ω, llqv_err X A s k ω ^ 2 ∂P ≤ 4 * ∫ ω, llqv_g X A s k ω ∂P := by
  set S : Ω → ℝ := fun ω ↦ ⨆ t ≤ s, |X t ω| with hS
  have hSb : ∀ ω, ∀ t ≤ s, |X t ω| ≤ S ω := fun ω t ht ↦ llqv_le_sup (hcont ω) ht
  have hA0s : ∀ ω t, t ≤ s → 0 ≤ A t ω ∧ A t ω ≤ A s ω := fun ω t ht ↦
    ⟨hA0 ω ▸ hAmono ω (zero_le : (0 : ℝ≥0) ≤ t), hAmono ω ht⟩
  have hXm : ∀ t, Measurable (X t) := fun t ↦ ((hX.1 t).mono (ℱ.le t)).measurable
  have hAmℱ : ∀ t, StronglyMeasurable[ℱ t] (A t) := fun t ↦ by
    convert ((hX.1 t).pow 2).sub (hXA.1 t) using 1
    ext ω; simp
  have hAm : ∀ t, Measurable (A t) := fun t ↦ ((hAmℱ t).mono (ℱ.le t)).measurable
  have hXL2 : ∀ t ≤ s, MemLp (X t) 2 P := fun t ht ↦ by
    refine (memLp_two_iff_integrable_sq (hXm t).aestronglyMeasurable).2 ?_
    refine (hint.add (integrable_const (1 : ℝ))).mono' ((hXm t).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have h4 : X t ω ^ 4 ≤ S ω ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hSb ω t ht) 4
      rwa [pow_abs, abs_of_nonneg (by positivity)] at this
    have : 0 ≤ S ω ^ 4 + A s ω ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    show X t ω ^ 2 ≤ S ω ^ 4 + A s ω ^ 2 + 1
    nlinarith [sq_nonneg (X t ω ^ 2 - 1), sq_nonneg (A s ω)]
  have hDL2 : ∀ u v, u ≤ v → v ≤ s →
      MemLp (fun ω ↦ (X v ω - X u ω) ^ 2 - (A v ω - A u ω)) 2 P := fun u v huv hv ↦ by
    have hm : Measurable fun ω ↦ (X v ω - X u ω) ^ 2 - (A v ω - A u ω) :=
      (((hXm v).sub (hXm u)).pow_const 2).sub ((hAm v).sub (hAm u))
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine (hint.const_mul 32).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact llqv_sq_le (hSb ω) (hAmono ω) (hA0 ω) huv hv
  have hmodm : ∀ f : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (f t)) →
      Measurable fun ω ↦ llqv_modulus (fun t ↦ f t ω) s k := fun f hf ↦
    Finset.measurable_range_sup''
      (f := fun i ω ↦ |f (llqv_pt s k (i + 1)) ω - f (llqv_pt s k i) ω|)
      fun i _ ↦ continuous_abs.measurable.comp ((hf _).sub (hf _))
  have hgm : Measurable (llqv_g X A s k) := by
    have := hmodm X hXm
    have := hmodm A hAm
    unfold llqv_g
    fun_prop
  have hg0 : ∀ ω, 0 ≤ llqv_g X A s k ω := fun ω ↦ by
    unfold llqv_g
    have := llqv_modulus_nonneg (fun t ↦ X t ω) s k
    have := llqv_modulus_nonneg (fun t ↦ A t ω) s k
    have := (hA0s ω s le_rfl).1
    positivity
  have hg_le : ∀ ω, llqv_g X A s k ω ≤ 18 * ((⨆ t ≤ s, |X t ω|) ^ 4 + A s ω ^ 2) := fun ω ↦ by
    exact llqv_g_le (llqv_modulus_nonneg _ _ _) (llqv_modulus_le (hSb ω) k)
      (llqv_modulus_nonneg _ _ _) (llqv_modulus_le (f := fun t ↦ A t ω) (B := A s ω)
        (fun t ht ↦ by
          rw [abs_of_nonneg (hA0s ω t ht).1]
          exact (hA0s ω t ht).2) k)
  have hg_int : Integrable (llqv_g X A s k) P :=
    (hint.const_mul 18).mono' hgm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]; exact hg_le ω)
  -- orthogonality of the compensated squared increments
  let D : ℕ → Ω → ℝ := fun i ω ↦
    (X (llqv_pt s k (i + 1)) ω - X (llqv_pt s k i) ω) ^ 2
      - (A (llqv_pt s k (i + 1)) ω - A (llqv_pt s k i) ω)
  have hle : ∀ i, i ≤ k → llqv_pt s k i ≤ llqv_pt s k (i + 1) := fun i _ ↦
    llqv_pt_mono s k i.le_succ
  have hDL2' : ∀ i < k + 1, MemLp (D i) 2 P := fun i hi ↦
    hDL2 _ _ (hle i (by omega)) (llqv_pt_le s (by omega))
  have horth := llqv_integral_sq_sum (P := P) (ℱ := fun i ↦ (ℱ (llqv_pt s k i) : MeasurableSpace Ω))
    (fun i j hij ↦ ℱ.mono (llqv_pt_mono s k hij)) (fun i ↦ ℱ.le _) (D := D) (k + 1)
    (fun i hi ↦ by
      have hij := hle i (by omega)
      exact ((((hX.1 _).sub ((hX.1 _).mono (ℱ.mono hij))).pow 2).sub
        ((hAmℱ _).sub ((hAmℱ _).mono (ℱ.mono hij)))))
    hDL2' fun i hi ↦ llqv_condExp_increment ℱ hX hXA (hle i (by omega))
      (hXL2 _ (llqv_pt_le s (by omega))) (hXL2 _ (llqv_pt_le s (by omega)))
  have hT : llqv_err X A s k = fun ω ↦ ∑ i ∈ range (k + 1), D i ω := by
    ext ω
    have := sum_range_sub (fun i ↦ A (llqv_pt s k i) ω) (k + 1)
    simp only [llqv_pt_last, llqv_pt_zero, hA0] at this
    simp only [llqv_err, D, sum_sub_distrib, this, sub_zero]
  have hsum : MemLp (llqv_err X A s k) 2 P := by
    rw [hT]
    have := memLp_finsetSum' (range (k + 1)) fun i hi ↦ hDL2' i (by simpa using hi)
    rwa [show (∑ i ∈ range (k + 1), D i) = fun ω ↦ ∑ i ∈ range (k + 1), D i ω by
      ext ω; simp] at this
  refine ⟨hsum, hgm, fun ω ↦ ⟨hg0 ω, hg_le ω⟩, ?_⟩
  have hV : ∫ ω, llqv_err X A s k ω ^ 2 ∂P = ∫ ω, ∑ i ∈ range (k + 1), D i ω ^ 2 ∂P := by
    rw [integral_finsetSum _ fun i hi ↦ (hDL2' i (by simpa using hi)).integrable_sq, ← horth]
    rw [hT]
  have hpt : ∀ ω, ∑ i ∈ range (k + 1), D i ω ^ 2
      ≤ 2 * llqv_g X A s k ω + llqv_err X A s k ω ^ 2 / 2 := fun ω ↦ by
    have key := llqv_sum_sq_le (k + 1) (fun i ↦ X (llqv_pt s k (i + 1)) ω - X (llqv_pt s k i) ω)
      (fun i ↦ A (llqv_pt s k (i + 1)) ω - A (llqv_pt s k i) ω)
      (m := llqv_modulus (fun t ↦ X t ω) s k) (a := llqv_modulus (fun t ↦ A t ω) s k)
      (fun i hi ↦ llqv_abs_le_modulus (fun t ↦ X t ω) s (by omega))
      (fun i hi ↦ ⟨sub_nonneg.2 (hAmono ω (llqv_pt_mono s k i.le_succ)),
        (le_abs_self _).trans (llqv_abs_le_modulus (fun t ↦ A t ω) s (by omega))⟩)
    have hAsum := sum_range_sub (fun i ↦ A (llqv_pt s k i) ω) (k + 1)
    simp only [llqv_pt_last, llqv_pt_zero, hA0] at hAsum
    have hE : llqv_err X A s k ω = ∑ i ∈ range (k + 1),
        ((X (llqv_pt s k (i + 1)) ω - X (llqv_pt s k i) ω) ^ 2
          - (A (llqv_pt s k (i + 1)) ω - A (llqv_pt s k i) ω)) := by
      simp only [llqv_err, sum_sub_distrib, hAsum, sub_zero]
    rw [hAsum, ← hE] at key
    simp only [D] at *
    unfold llqv_g
    nlinarith [sq_nonneg (2 * llqv_modulus (fun t ↦ X t ω) s k ^ 2 - |llqv_err X A s k ω|),
      sq_abs (llqv_err X A s k ω)]
  have hI1 : Integrable (fun ω ↦ ∑ i ∈ range (k + 1), D i ω ^ 2) P :=
    integrable_finsetSum _ fun i hi ↦ (hDL2' i (by simpa using hi)).integrable_sq
  have hI2 : Integrable (fun ω ↦ 2 * llqv_g X A s k ω + llqv_err X A s k ω ^ 2 / 2) P :=
    (hg_int.const_mul 2).add (hsum.integrable_sq.div_const 2)
  have := integral_mono hI1 hI2 hpt
  rw [integral_add (hg_int.const_mul 2) (hsum.integrable_sq.div_const 2), integral_const_mul,
    integral_div, ← hV] at this
  linarith

end LagrangianIntermittency.Laws.QuadVar
