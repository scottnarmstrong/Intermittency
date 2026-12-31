module

public import AnomalousScaling.Weighted.Defs.Decomposition
import AnomalousScaling.Weighted.Tree.SplitAffine

/-!
# Conditional estimate for a split factor

The estimate at a single child in `sections/08-weighted.tex:595–603`, using the branch
and free-term bounds from (e.wt.child).
-/

public section

open MeasureTheory AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω Atom : Type*} {m g selectors multipliers : MeasurableSpace Ω}
  {μ : @Measure Ω m} [IsFiniteMeasure μ]

/-- The conditional moment bound when the free and branch budgets have the same coefficient. -/
theorem tree_splitFactor_at_child [Countable Atom] (hg : g ≤ m) (hsel : selectors ≤ g)
    (hmul : multipliers ≤ m) {p CX : ℝ} (hp : 1 < p)
    {ρ : ℕ → ℝ≥0∞} {ς t : ℝ≥0∞} {Qbar : Fin 3 → ℝ≥0∞}
    {cnt S : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {D aStar : ℕ}
    {Y : Fin 3 → Ω → ℝ≥0∞}
    (E : ∀ k, ChildDecomposition μ selectors multipliers cnt err D aStar (Y k))
    (hS : AEMeasurable S μ) (hc : Measurable[m] cnt) (he : ∀ j, Measurable[m] (err j))
    (k : Fin 3) {K : Ω → ℝ≥0∞}
    (hfree : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ (E k).free η ^ p * S η | g] ω ^ (1 / p) ≤
      K ω * μ⁻[fun η ↦ (E k).free η ^ (4 * p) | g] ω ^ (4 * p)⁻¹)
    (hbranch : ∀ b (i : PureIndex Atom), i.factors.length ≤ D → i.rate ≤ aStar →
      ∀ᵐ ω ∂μ,
        μ⁻[fun η ↦ ((E k).mult b η * i.eval cnt err η) ^ p * S η | g] ω ^ (1 / p) ≤
          K ω * i.profile CX ρ * μ⁻[fun η ↦ (E k).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹)
    (hQ : Qbar k * t ≠ ∞) (hQt : Qbar k * t ≠ 0) (hς : ς ≠ ∞)
    (hzero : ς = 0 → ∀ᵐ ω ∂μ, ∑ b, (E k).selectedProfile CX ρ b ω *
        μ⁻[fun η ↦ (E k).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ = 0) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Y k η ^ p * S η | g] ω ^ (1 / p) ≤
      (1 + ς) * Qbar k * K ω * t * childSize μ g p CX ρ ς t Qbar E ω ^ (1 / p) := by
  have heval (i : PureIndex Atom) : Measurable[m] (i.eval cnt err) := by
    unfold PureIndex.eval
    refine (hc.pow_const i.rate).mul ?_
    induction i.factors with
    | nil => exact measurable_const
    | cons hd tl ih => exact (he hd).mul ih
  filter_upwards [tree_split_affine_at_child_of_one_le hg hsel hmul hp.le E hS heval k
    hfree hbranch hQ hQt hς hzero] with ω hω
  refine hω.trans_eq ?_
  rw [show K ω + K ω * ς = K ω * (1 + ς) by rw [mul_add, mul_one]]
  ac_rfl

end AnomalousScaling.Weighted
