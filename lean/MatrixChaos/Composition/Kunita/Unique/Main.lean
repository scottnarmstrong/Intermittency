module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Kunita.Unique.Cutoff
public import MatrixChaos.Frozen.Defs.fieldStochSum
import MatrixChaos.Composition.Kunita.Unique.Estimate
import MatrixChaos.Composition.Kunita.Unique.Fatou
import MatrixChaos.Composition.Kunita.Unique.Gronwall

/-! # Uniqueness of continuous adapted solutions of Kunita's equation for a flow driver

Two continuous adapted paths `X`, `X'` with `fieldStochSum 0 c V X s u (2 ^ n) → X u - x` in
probability for every `u ∈ [s, Λ]` (and the same for `X'`) agree at every `u ∈ [s, Λ]`, almost
surely. Route (`sections/07-pf-composition.tex:3`): the difference of the sums is a martingale
transform with conditional variance `≤ A δ |X - X'|²` (`Estimate`); a predictable cutoff at the exit
from a ball replaces stopping; `L²` Fatou gives `g (u) ≤ K ⋅ (Riemann sums of g)` for
`g (u) = E ‖1_{ball u} (X_u - X'_u)‖²` (`Fatou`); Gronwall (`Gronwall`) gives `g = 0`.
-/

public section

open MeasureTheory Filter Finset Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Uniqueness of continuous adapted solutions** for a flow driver. -/
theorem IsFlowDriver.ae_eq_of_fieldStochSum (h : IsFlowDriver P 𝓕 s Λ V) {c : ℝ≥0 → ℝ} {B : ℝ}
    (hB : ∀ r ∈ Icc s Λ, |c r| ≤ B) (x : EuclideanSpace ℝ (Fin d))
    {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXc : ∀ ω, ContinuousOn (fun r => X r ω) (Icc s Λ))
    (hXc' : ∀ ω, ContinuousOn (fun r => X' r ω) (Icc s Λ))
    (hXm : ∀ r ∈ Icc s Λ, Measurable[𝓕 r] (X r)) (hXm' : ∀ r ∈ Icc s Λ, Measurable[𝓕 r] (X' r))
    (hXs : ∀ u ∈ Icc s Λ, TendstoInMeasure P
      (fun n ω => fieldStochSum 0 c V X s u (2 ^ n) ω) atTop (fun ω => X u ω - x))
    (hXs' : ∀ u ∈ Icc s Λ, TendstoInMeasure P
      (fun n ω => fieldStochSum 0 c V X' s u (2 ^ n) ω) atTop (fun ω => X' u ω - x)) :
    ∀ u ∈ Icc s Λ, ∀ᵐ ω ∂P, X u ω = X' u ω := by
  intro u hu
  obtain ⟨A, hA0, hA⟩ := h.exists_integral_norm_sub_sum_le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB u hu)
  have hXa : ∀ r ∈ Icc s Λ, Measurable (X r) := fun r hr => (hXm r hr).mono (h.le r) le_rfl
  have hXa' : ∀ r ∈ Icc s Λ, Measurable (X' r) := fun r hr => (hXm' r hr).mono (h.le r) le_rfl
  have hMs : ∀ (R : ℝ), ∀ u ∈ Icc s Λ, MeasurableSet (kunitaBall X X' R s u) := fun R u hu =>
    h.le u _ (measurableSet_kunitaBall (fun r hr => (hXm r ⟨hr.1, hr.2.trans hu.2⟩).mono
      (h.mono r u hr.1 hr.2) le_rfl) (fun r hr => (hXm' r ⟨hr.1, hr.2.trans hu.2⟩).mono
      (h.mono r u hr.1 hr.2) le_rfl) (fun ω => (hXc ω).mono (Icc_subset_Icc_right hu.2))
      (fun ω => (hXc' ω).mono (Icc_subset_Icc_right hu.2)))
  have hdiff : ∀ (R : ℝ), ∀ u ∈ Icc s Λ, ∀ ω ∈ kunitaBall X X' R s u,
      ‖X u ω - X' u ω‖ ≤ 2 * R := fun R u hu ω hω => by
    have := kunitaBall_norm_le (r := u) ⟨hu.1, le_rfl⟩ hω
    calc ‖X u ω - X' u ω‖ ≤ ‖X u ω‖ + ‖X' u ω‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [this.1, this.2]
  have hint : ∀ R : ℕ, ∀ u ∈ Icc s Λ, Integrable (fun ω =>
      ‖(kunitaBall X X' R s u).indicator (fun ω => X u ω - X' u ω) ω‖ ^ 2) P := fun R u hu =>
    kunita_integrable_norm_indicator_sq (hMs R u hu) ((hXa u hu).sub (hXa' u hu))
      (by positivity) (hdiff R u hu)
  have key : ∀ R : ℕ, ∀ u ∈ Icc s Λ, ∫ ω, ‖(kunitaBall X X' R s u).indicator
      (fun ω => X u ω - X' u ω) ω‖ ^ 2 ∂P = 0 := by
    intro R
    set g : ℝ≥0 → ℝ := fun u => ∫ ω, ‖(kunitaBall X X' R s u).indicator
      (fun ω => X u ω - X' u ω) ω‖ ^ 2 ∂P with hg
    have hg0 : ∀ u, 0 ≤ g u := fun u => integral_nonneg fun _ => by positivity
    have hL : ∀ u ∈ Icc s Λ, g u ≤ 4 * (R : ℝ) ^ 2 := fun u hu => by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := (2 * (R : ℝ)) ^ 2)
        (f := fun ω => ‖(kunitaBall X X' R s u).indicator (fun ω => X u ω - X' u ω) ω‖ ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (by positivity)]
          by_cases hω : ω ∈ kunitaBall X X' R s u
          · rw [Set.indicator_of_mem hω]
            exact pow_le_pow_left₀ (norm_nonneg _) (hdiff R u hu ω hω) 2
          · simp [Set.indicator_of_notMem hω])
      simp only [probReal_univ, mul_one] at this
      calc g u ≤ ‖g u‖ := le_abs_self _
        _ ≤ _ := this
        _ = _ := by ring
    have hstep : ∀ u ∈ Icc s Λ, ∀ b : ℝ, (∀ n : ℕ, A * B ^ 2 * ∑ j ∈ range (2 ^ n),
        (((u - s : ℝ≥0) : ℝ) / 2 ^ n) * g (kunitaGrid s u (2 ^ n) j) ≤ b) → g u ≤ b := by
      intro u hu b hb
      choose T hTm hTe hTb using fun n : ℕ =>
        hA hu hB (Nat.cast_nonneg R) hXm hXm' hXc hXc' (2 ^ n)
      have hF := kunita_integral_indicator_sub_le (hXs u hu) (hXs' u hu) hTm (hMs R u hu)
        (fun n ω hω => (hTe n ω hω).symm)
        (b := b) (fun n => (hTb n).trans (by simpa [Nat.cast_pow] using hb n))
        (((((hXa u hu).sub_const x).sub ((hXa' u hu).sub_const x)).indicator
          (hMs R u hu)).aestronglyMeasurable)
      refine hF.2.trans' (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_)))
      by_cases hω : ω ∈ kunitaBall X X' R s u
      · simp only [Set.indicator_of_mem hω, sub_sub_sub_cancel_right]
      · simp [Set.indicator_of_notMem hω]
    have := kunita_gronwall (s := s) (Λ := Λ) (mul_nonneg hA0 (sq_nonneg B))
      (by positivity : 0 ≤ 4 * (R : ℝ) ^ 2) hL hstep
    exact fun u hu => le_antisymm (this u hu) (hg0 u)
  have hall : ∀ᵐ ω ∂P, ∀ R : ℕ, ‖(kunitaBall X X' R s u).indicator
      (fun ω => X u ω - X' u ω) ω‖ ^ 2 = 0 :=
    ae_all_iff.2 fun R => (integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
      (hint R u hu)).1 (key R u hu)
  filter_upwards [hall] with ω hω
  obtain ⟨R, hR⟩ := exists_nat_mem_kunitaBall (s := s) (u := u)
    (fun ω => (hXc ω).mono (Icc_subset_Icc_right hu.2))
    (fun ω => (hXc' ω).mono (Icc_subset_Icc_right hu.2)) ω
  have := hω R
  rw [Set.indicator_of_mem hR] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

end MatrixChaos
