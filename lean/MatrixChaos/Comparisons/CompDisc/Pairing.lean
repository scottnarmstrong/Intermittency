module

public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.triadicE
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Triadic.Mart.Mass
import MatrixChaos.Triadic.Dist.Cauchy
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Square integrability of the pairings `⟨Φ, E_N^disc⟩`

`sections/11-pf-comparisons.tex:13-14`: the pairing of a test matrix with the finite triadic product
is in `L²(P)` (a finite sum of the entries of `M_N^disc(Φ_ij)`, `memLp_triadicM`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.CompDisc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `⟨Φ, E_N^disc⟩ ∈ L²(P)` for every test matrix `Φ`. -/
theorem memLp_funPairing_triadicE (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (Function.uncurry (X k))) (hm : mBeta P X β ≠ 0) (N : ℕ)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    MemLp (fun ω => funPairing (testMatrix Φ) (triadicE P X β N ω)) 2 P := by
  have hent (i j : Fin d) : MemLp (fun ω => triadicM P X β N (Φ i j) ω i j) 2 P :=
    Triadic.memLp_triadicM hX hXm hm (Φ i j).continuous.measurable
      ((Φ i j).continuous.bounded_above_of_compact_support (Φ i j).hasCompactSupport |>.imp
        fun C hC x => by simpa using hC x)
      ((Φ i j).hasCompactSupport.isBounded.subset subset_closure) N i j
  have hsum : MemLp (fun ω => ∑ i, ∑ j, triadicM P X β N (Φ i j) ω i j) 2 P :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => hent i j
  refine hsum.ae_eq ?_
  have hae : ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => Φ i j x * triadicE P X β N ω x i j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      (Triadic.ae_memLp_test_mul_triadicE hX hXm hm N (Φ i j)).mono fun _ h => (h i j).1
  filter_upwards [hae] with ω hω
  simp only [funPairing, frob_eq_sum_entries, testMatrix, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hω i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hω i j]
  exact Finset.sum_congr rfl fun j _ => rfl

end MatrixChaos.CompDisc
