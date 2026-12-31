module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Expectations of cell averages of nonnegative integrable families (`06:131`)

If `F N c` are nonnegative and integrable and the averages `cellAvg (S N) (p ↦ (∑ᶠ c : Pr N p, F N c ω) / |Pr N p|)`
are over finite sets, their lower integrals converge to `ofReal` of the limit of their integrals. -/

public section

open MeasureTheory Filter Topology AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Corollaries.Moments

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω]

private theorem integrable_avg (P : Measure Ω) (S : Set (Fin d → ℤ)) (Pr : (Fin d → ℤ) → Set α)
    (hS : S.Finite) (hPr : ∀ p, (Pr p).Finite) (F : α → Ω → ℝ) (hF : ∀ p ∈ S, ∀ c ∈ Pr p, Integrable (F c) P) :
    Integrable (fun ω ↦ cellAvg S fun p ↦ (∑ᶠ c : Pr p, F c ω) / Nat.card (Pr p)) P := by
  have := hS.fintype
  have : ∀ p, Fintype (Pr p) := fun p ↦ (hPr p).fintype
  unfold cellAvg
  simp only [finsum_eq_sum_of_fintype]
  refine Integrable.div_const (integrable_finsetSum _ fun p hp ↦ Integrable.div_const ?_ _) _
  exact integrable_finsetSum _ fun c _ ↦ hF _ (by simp) _ c.2

/-- The lower integrals of the cell averages converge to `ofReal` of the limit of the integrals. -/
theorem tendsto_lintegral_cellAvg (P : ℕ → Measure Ω) (S : ℕ → Set (Fin d → ℤ))
    (Pr : ℕ → (Fin d → ℤ) → Set α) (hS : ∀ N, (S N).Finite) (hPr : ∀ N p, (Pr N p).Finite)
    (F : ℕ → α → Ω → ℝ) (hF0 : ∀ N c ω, 0 ≤ F N c ω) (hint : ∀ᶠ N in atTop, ∀ p ∈ S N, ∀ c ∈ Pr N p, Integrable (F N c) (P N))
    {L : ℝ} (hlim : Tendsto (fun N ↦ ∫ ω, cellAvg (S N) (fun p ↦
        (∑ᶠ c : Pr N p, F N c ω) / Nat.card (Pr N p)) ∂P N) atTop (𝓝 L)) :
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (S N) fun p ↦
        (∑ᶠ c : Pr N p, F N c ω) / Nat.card (Pr N p)) ∂P N) atTop (𝓝 (ENNReal.ofReal L)) := by
  refine (ENNReal.tendsto_ofReal hlim).congr' ?_
  filter_upwards [hint] with N hN
  refine ofReal_integral_eq_lintegral_ofReal (integrable_avg (P N) (S N) (Pr N) (hS N) (hPr N) _ hN)
    (Eventually.of_forall fun ω ↦ ?_)
  have := (hS N).fintype
  have : ∀ p, Fintype (Pr N p) := fun p ↦ (hPr N p).fintype
  unfold cellAvg
  simp only [finsum_eq_sum_of_fintype]
  exact div_nonneg (Finset.sum_nonneg fun p _ ↦ div_nonneg (Finset.sum_nonneg fun c _ ↦ hF0 _ _ _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end IntermittentField.Corollaries.Moments
