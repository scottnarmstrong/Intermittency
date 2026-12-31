module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Sums of independent coordinates split as a product of two sums

If the `n`-th coordinate law is the law `μ_n` of a sum `a_n + b_n` with `(a_n, b_n) ∼ α_n ⊗ β_n`, then
the law of `Σ_n x_n`, `x ∼ ⊗ μ_n`, is the law of `A + B` with `A ∼ (⊗ α_n)∘Σ`, `B ∼ (⊗ β_n)∘Σ`
independent (`qianG_pi_sum_law`).  Used to realize `𝐊_L = 𝐆 + 𝐑` with independent `𝐆`, `𝐑`
(`sections/07-flat.tex:98-100`). -/

public section

open MeasureTheory

namespace QuenchedIntermittency

theorem qianG_pi_sum_law {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {L : ℕ} (α β μ : Fin L → Measure E) [∀ n, SigmaFinite (α n)] [∀ n, SigmaFinite (β n)]
    [∀ n, IsProbabilityMeasure (α n)] [∀ n, IsProbabilityMeasure (β n)]
    (hμ : ∀ n, μ n = ((α n).prod (β n)).map (fun p ↦ p.1 + p.2)) :
    (Measure.pi μ).map (fun a ↦ ∑ n, a n) =
      (((Measure.pi α).map fun a ↦ ∑ n, a n).prod ((Measure.pi β).map fun b ↦ ∑ n, b n)).map
        (fun p ↦ p.1 + p.2) := by
  have hsum : Measurable fun a : Fin L → E ↦ ∑ n, a n :=
    Finset.measurable_sum _ fun n _ ↦ measurable_pi_apply n
  have hadd : Measurable fun p : E × E ↦ p.1 + p.2 := measurable_add
  have hμ' : μ = fun n ↦ ((α n).prod (β n)).map (fun p ↦ p.1 + p.2) := funext hμ
  have h1 : (Measure.pi μ) = (Measure.pi fun n ↦ (α n).prod (β n)).map
      (fun (s : Fin L → E × E) n ↦ (s n).1 + (s n).2) := by
    rw [hμ']
    exact (Measure.pi_map_pi (μ := fun n ↦ (α n).prod (β n))
      (f := fun n (p : E × E) ↦ p.1 + p.2) fun n ↦ hadd.aemeasurable).symm
  have h2 := (measurePreserving_arrowProdEquivProdArrow E E (Fin L) α β).map_eq
  have hS2 : Measurable fun (s : Fin L → E × E) n ↦ (s n).1 + (s n).2 :=
    Measurable.of_eval fun n ↦ hadd.comp (measurable_pi_apply n)
  rw [Measure.map_prod_map _ _ hsum hsum, h1, Measure.map_map hsum hS2]
  rw [Measure.map_map hadd (hsum.prodMap hsum), ← h2, Measure.map_map (hadd.comp (hsum.prodMap hsum))
    (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin L)).measurable]
  congr 1
  funext s
  simp [MeasurableEquiv.arrowProdEquivProdArrow, Finset.sum_add_distrib]

end QuenchedIntermittency
