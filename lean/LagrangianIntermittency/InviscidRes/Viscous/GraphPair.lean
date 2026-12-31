module

public import SpontaneousStochasticity.Energyform.WeakOperators

/-! # Pairs of a function and a vector field in the product space of the Sobolev graph

SS's `wholeGradientIso` identifies the `L²` fields for the restriction of Lebesgue measure to the whole
space with those for Lebesgue measure. It is a transport along an equation of measures, which the kernel
cannot evaluate when it sees the definition. Proofs should therefore use a pair only through the two
equations below. -/

public section

open Homogenization MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Energyform

namespace LagrangianIntermittency.InviscidRes

variable {d : ℕ}

private theorem exists_pairs_of_surjective {ι A W Y : Type*} {g : W → Y}
    (hg : Function.Surjective g) (x : ι → A) (y : ι → Y) :
    ∃ z : ι → A × W, ∀ i, (z i).1 = x i ∧ g (z i).2 = y i := by
  choose w hw using hg
  exact ⟨fun i ↦ (x i, w (y i)), fun i ↦ ⟨rfl, hw (y i)⟩⟩

/-- Functions `v i` and fields `D i` on `ℝ^d` are, up to `wholeGradientIso`, the components of elements
`z i` of the product space that contains the Sobolev graph. The `z i` need not lie in the graph. -/
theorem exists_graph_pairs {ι : Type*} (v : ι → ScalarL2 (Set.univ : Set (Vec d)))
    (D : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    ∃ z : ι → ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 (Set.univ : Set (Vec d)),
      ∀ i, (z i).1 = v i ∧ wholeGradientIso (z i).2 = D i :=
  exists_pairs_of_surjective wholeGradientIso.surjective v D

end LagrangianIntermittency.InviscidRes
