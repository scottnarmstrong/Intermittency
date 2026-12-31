module

public import AZCondensed.Frozen.Defs.tripleAverage
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import AZCondensed.TwoLevel.StartupB.Grid

/-! # Finite averaging and integration on the three grids -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal

namespace AZCondensed.TwoLevel

variable {d : ℕ}

/-- The arithmetic average of a function on the three grids is linear. -/
@[expose] noncomputable def topAverageLinear {n m L c : ℤ} (hn : n ≤ c - 2) (hc : c ≤ L) (hL : L ≤ m) :
    (Vec d → Vec d → Vec d → ℝ) →ₗ[ℝ] ℝ where
  toFun := tripleAverage n m L c
  map_add' f g := by
    simp only [tripleAverage, latticeAverage_eq_sum hn,
      latticeAverage_eq_sum (show c - 2 ≤ L - 2 by omega),
      latticeAverage_eq_sum (show L - 2 ≤ m - 2 by omega), Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' a f := by
    simp only [tripleAverage, latticeAverage_eq_sum hn,
      latticeAverage_eq_sum (show c - 2 ≤ L - 2 by omega),
      latticeAverage_eq_sum (show L - 2 ≤ m - 2 by omega), Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      mul_div_assoc, RingHom.id_apply]

private theorem abs_latticeAverage_le {n m : ℤ} (h : n ≤ m) (x : Vec d)
    {f g : Vec d → ℝ} (hfg : ∀ a ∈ latticeCubeFinset d n m,
      |f (x + triadicLatticePoint n a)| ≤ g (x + triadicLatticePoint n a)) :
    |latticeAverage x n m f| ≤ latticeAverage x n m g := by
  have hn : 0 ≤ (((3 : ℕ) ^ (d * (m - n).toNat) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [latticeAverage_eq_sum h, latticeAverage_eq_sum h, abs_div, abs_of_nonneg hn]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hfg)) hn

/-- A pointwise bound on the absolute value passes to the three-grid average. -/
theorem abs_tripleAverage_le {n m L c : ℤ} (hn : n ≤ c - 2) (hc : c ≤ L) (hL : L ≤ m)
    {f g : Vec d → Vec d → Vec d → ℝ}
    (hfg : ∀ a ∈ latticeCubeFinset d (L - 2) (m - 2),
      ∀ b ∈ latticeCubeFinset d (c - 2) (L - 2), ∀ j ∈ latticeCubeFinset d n (c - 2),
        let z := triadicLatticePoint (L - 2) a
        let z' := z + triadicLatticePoint (c - 2) b
        let y := z' + triadicLatticePoint n j
        |f z z' y| ≤ g z z' y) :
    |tripleAverage n m L c f| ≤ tripleAverage n m L c g := by
  unfold tripleAverage
  apply abs_latticeAverage_le (by omega)
  intro a ha
  rw [zero_add]
  apply abs_latticeAverage_le (by omega)
  intro b hb
  exact abs_latticeAverage_le hn _ (hfg a ha b hb)

/-- Integrability of the finite three-grid average follows from the individual cells. -/
theorem integrable_tripleAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m L c : ℤ} (hn : n ≤ c - 2) (hc : c ≤ L) (hL : L ≤ m)
    (f : Vec d → Vec d → Vec d → Ω → ℝ)
    (hf : ∀ a ∈ latticeCubeFinset d (L - 2) (m - 2),
      ∀ b ∈ latticeCubeFinset d (c - 2) (L - 2), ∀ j ∈ latticeCubeFinset d n (c - 2),
        let z := triadicLatticePoint (L - 2) a
        let z' := z + triadicLatticePoint (c - 2) b
        let y := z' + triadicLatticePoint n j
        Integrable (f z z' y) μ) :
    Integrable (fun ω ↦ tripleAverage n m L c (fun z z' y ↦ f z z' y ω)) μ := by
  unfold tripleAverage
  simp_rw [latticeAverage_eq_sum hn, latticeAverage_eq_sum (show c - 2 ≤ L - 2 by omega),
    latticeAverage_eq_sum (show L - 2 ≤ m - 2 by omega), zero_add]
  exact (integrable_finsetSum _ fun a ha ↦
    (integrable_finsetSum _ fun b hb ↦ (integrable_finsetSum _ (hf a ha b hb)).div_const _).div_const _).div_const _

end AZCondensed.TwoLevel
