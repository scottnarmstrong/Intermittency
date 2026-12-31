module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Convergence in measure by localization

A sequence which agrees, on events `E_K` whose complements have measure tending to `0`, with the sum
`a_K + b` of a sequence converging in measure to `0` and one converging in measure to `g`, converges
in measure to `g` (`sections/01-statements.tex:196-199`: the sums of the equation of the energy are
compared with the product-rule sums on the events where `P^{1/2}` is bounded).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Localization.** -/
theorem gram2_tendstoInMeasure_local {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ}
    {a : ℕ → ι → Ω → ℝ} {b : ι → Ω → ℝ} {E : ℕ → Set Ω}
    (hEt : Tendsto (fun K => P (E K)ᶜ) atTop (𝓝 0))
    (ha : ∀ K, TendstoInMeasure P (a K) l (fun _ => 0)) (hb : TendstoInMeasure P b l g)
    (hf : ∀ K n, ∀ᵐ ω ∂P, ω ∈ E K → f n ω = a K n ω + b n ω) : TendstoInMeasure P f l g := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have h3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by simp)
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK⟩ := ((ENNReal.tendsto_nhds_zero.1 hEt) _ h3).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (ha K _ hε2)) _ h3,
    (ENNReal.tendsto_nhds_zero.1 (hb _ hε2)) _ h3] with n h1 h2
  have hsub : {x | ε ≤ edist (f n x) (g x)} ⊆ (E K)ᶜ ∪ ({x | ¬ (x ∈ E K → f n x = a K n x + b n x)} ∪
      ({x | ε / 2 ≤ edist (a K n x) 0} ∪ {x | ε / 2 ≤ edist (b n x) (g x)})) := by
    intro x hx
    by_cases hxE : x ∈ E K
    · by_cases hxf : f n x = a K n x + b n x
      · by_contra hcon
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_le, not_not,
          hxE, true_implies, hxf] at hcon
        obtain ⟨-, -, h4, h5⟩ := hcon
        have : edist (f n x) (g x) < ε := by
          rw [hxf]
          calc edist (a K n x + b n x) (g x) = edist (a K n x + b n x) (0 + g x) := by rw [zero_add]
            _ ≤ edist (a K n x) 0 + edist (b n x) (g x) := edist_add_add_le _ _ _ _
            _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h4 h5
            _ = ε := ENNReal.add_halves ε
        exact absurd hx (not_le.2 this)
      · exact Or.inr (Or.inl fun h => hxf (h hxE))
    · exact Or.inl hxE
  have hnull : P {x | ¬ (x ∈ E K → f n x = a K n x + b n x)} = 0 := ae_iff.1 (hf K n)
  calc P {x | ε ≤ edist (f n x) (g x)}
      ≤ P ((E K)ᶜ ∪ ({x | ¬ (x ∈ E K → f n x = a K n x + b n x)} ∪
        ({x | ε / 2 ≤ edist (a K n x) 0} ∪ {x | ε / 2 ≤ edist (b n x) (g x)}))) := measure_mono hsub
    _ ≤ P (E K)ᶜ + (0 + (δ / 3 + δ / 3)) := by
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add hnull.le ?_)
        exact (measure_union_le _ _).trans (add_le_add h1 h2)
    _ ≤ δ / 3 + (0 + (δ / 3 + δ / 3)) := add_le_add hK le_rfl
    _ = δ := by rw [zero_add, ← add_assoc]; exact ENNReal.add_thirds δ

end MatrixChaos
