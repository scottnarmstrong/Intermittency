module

public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Points.Similarity.OneScale
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Projections.Face
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.Increments.Cells
import ScalarMultifractal.Points.Similarity.Directions
import ScalarMultifractal.Points.Similarity.OneRealization

/-!
# Refined similarity in one realization, for the trace and the directions

Source: `sections/08-points.tex:41, 50-56` (proof of Proposition 8.1). The comparisons for one direction are summed
over the directions of `Points/Similarity/Directions.lean`. The error is `3^{-3N/8}` times the function
`massBound = K ∑_i (μ_{ξ_i}(D)/|D|)^q`, which also bounds the averages `E_N(q)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- The bound `K ∑_i (μ_{ξ_i}(D)/|D|)^q` of the averages of the masses. -/
@[expose] noncomputable def massBound {ι : Type} [Fintype ι] (e : ι → {ξ : Vec d // vecNorm ξ = 1}) (q : ℝ)
    (A : VectorMeasure (Vec d) (Mat d)) : ℝ≥0∞ :=
  (1 + (volume (cube (0 : Vec d) (-2)))⁻¹ ^ q) * volume (cube (0 : Vec d) 0) ^ q *
    ∑ i, (energyCellMass (some (e i)) A (cube 0 0) / volume (cube (0 : Vec d) 0)) ^ q

/-- A measure carried by `D̄` that does not charge the faces has its whole mass on `D`. -/
private theorem measure_univ_eq {m : Measure (Vec d)} (hD : m (closure (cube 0 0))ᶜ = 0)
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) : m Set.univ = m (cube 0 0) := by
  have h0 := hfr 0 0
  rw [TwoLevel.latticePt_zero] at h0
  refine le_antisymm ?_ (measure_mono (Set.subset_univ _))
  calc m Set.univ ≤ m (cube 0 0 ∪ (frontier (cube 0 0) ∪ (closure (cube 0 0))ᶜ)) := by
        refine measure_mono fun x _ ↦ ?_
        by_cases h1 : x ∈ cube (0 : Vec d) 0
        · exact Or.inl h1
        by_cases h2 : x ∈ closure (cube (0 : Vec d) 0)
        · exact Or.inr (Or.inl ⟨h2, fun h ↦ h1 (interior_subset h)⟩)
        · exact Or.inr (Or.inr h2)
    _ ≤ m (cube 0 0) + (m (frontier (cube 0 0)) + m (closure (cube 0 0))ᶜ) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ = _ := by rw [h0, hD, add_zero, add_zero]

/-- The averages of the masses are at most those of the scale of `A_*`. -/
private theorem massAvg_le {m : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) : massAvg m q N ≤ (volume (cube (0 : Vec d) (-2)))⁻¹ ^ q * m Set.univ ^ q := by
  rw [← cellDensityAvg_eq_massAvg m hq (by omega : -(N : ℤ) ≤ -2)]
  refine (Dimension.Upper.cellDensityAvg_le_of_le hfr hq hq1 0 (le_refl (-2 : ℤ)) (by omega)).trans ?_
  rw [cellDensityAvg]
  refine ENNReal.div_le_of_le_mul' ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun Q hQ ↦ ?_
  obtain ⟨v, rfl, -⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
  rw [Increments.volume_cube_eq _ 0, ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  gcongr
  exact Set.subset_univ _

/-- Summation of the comparisons over the directions. -/
private theorem compare_sum {ι : Type} [Fintype ι] {n P g r E X T : ℝ≥0∞} {Ei Xi Mi : ι → ℝ≥0∞} (hn : 1 ≤ n)
    (hE : E ≤ ∑ i, Ei i) (hE' : ∑ i, Ei i ≤ n * E) (hX : X ≤ ∑ i, Xi i) (hX' : ∑ i, Xi i ≤ n * X) (hT : ∑ i, Mi i ≤ T)
    (h1 : ∀ i, Xi i ≤ P * (g * Ei i + r * Mi i)) (h2 : ∀ i, g * Ei i ≤ P * (Xi i + r * Mi i)) :
    X ≤ n * P * (g * E + r * T) ∧ g * E ≤ n * P * (X + r * T) := by
  have hrT : r * T ≤ n * (r * T) := le_mul_of_one_le_left' hn
  constructor
  · calc X ≤ ∑ i, P * (g * Ei i + r * Mi i) := hX.trans (Finset.sum_le_sum fun i _ ↦ h1 i)
      _ = P * (g * ∑ i, Ei i + r * ∑ i, Mi i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ P * (g * (n * E) + n * (r * T)) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hE') ((mul_le_mul' le_rfl hT).trans hrT))
      _ = _ := by ring
  · calc g * E ≤ g * ∑ i, Ei i := mul_le_mul' le_rfl hE
      _ = ∑ i, g * Ei i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, P * (Xi i + r * Mi i) := Finset.sum_le_sum fun i _ ↦ h2 i
      _ = P * (∑ i, Xi i + r * ∑ i, Mi i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ P * (n * X + n * (r * T)) :=
          mul_le_mul' le_rfl (add_le_add hX' ((mul_le_mul' le_rfl hT).trans hrT))
      _ = _ := by ring

/-- The sum of the powers of the total masses, and the averages of the masses. -/
private theorem sum_mass_le {ι : Type} [Fintype ι] (e : ι → {ξ : Vec d // vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hD : ∀ i, slopeEnergyMeasure (e i).1 A (closure (cube 0 0))ᶜ = 0)
    (hfr : ∀ i, ∀ (n : ℤ) (z : Fin d → ℤ), slopeEnergyMeasure (e i).1 A (frontier (cube (latticePt n z) n)) = 0) :
    ∑ i, slopeEnergyMeasure (e i).1 A Set.univ ^ q ≤ massBound e q A ∧
      ∀ N : ℕ, 2 ≤ N → ∑ i, massAvg (slopeEnergyMeasure (e i).1 A) q N ≤ massBound e q A := by
  have h0 : volume (cube (0 : Vec d) 0) ≠ 0 := (volume_cube_pos _ _).ne'
  have ht : volume (cube (0 : Vec d) 0) ≠ ⊤ := (volume_cube_lt_top _ _).ne
  set v := (volume (cube (0 : Vec d) (-2)))⁻¹ ^ q
  have h1 (i : ι) : slopeEnergyMeasure (e i).1 A Set.univ ^ q = volume (cube (0 : Vec d) 0) ^ q *
      (energyCellMass (some (e i)) A (cube 0 0) / volume (cube (0 : Vec d) 0)) ^ q := by
    rw [measure_univ_eq (hD i) (hfr i), slopeEnergyMeasure_apply hA _ (measurableSet_cube _ _),
      ← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_div_cancel h0 ht]
    rfl
  have h2 : massBound e q A = (1 + v) * ∑ i, slopeEnergyMeasure (e i).1 A Set.univ ^ q := by
    simp only [h1]
    rw [massBound, ← Finset.mul_sum, mul_assoc]
  rw [h2]
  refine ⟨le_mul_of_one_le_left' le_self_add, fun N hN ↦ ?_⟩
  refine (Finset.sum_le_sum fun i _ ↦ massAvg_le (hfr i) hq hq1 hN).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_add_self le_rfl

/-- **Refined similarity in one realization** with the error `3^{-3N/8}`, for `τ` and for the directions, under the two cell
inequalities at the scales `-l`, `l ≥ N/2`. -/
theorem exists_comparison (d : ℕ) [NeZero d] {p A₀ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hA₀ : 0 ≤ A₀) :
    ∃ (L : ℝ) (N₁ : ℕ), 0 ≤ L ∧ ∀ s : Option {ξ : Vec d // vecNorm ξ = 1},
      ∃ (ι : Type) (_ : Fintype ι) (e : ι → {ξ : Vec d // vecNorm ξ = 1}),
      ∀ {A : VectorMeasure (Vec d) (Mat d)} {ω : ℤ → ShellField d} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef),
      (∀ (a b : ℝ) (ξ η : Vec d),
        inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω) →
      (∀ s, energyMeasureOf s A hA (closure (cube 0 0))ᶜ = 0 ∧
        ∀ (n : ℤ) (z : Fin d → ℤ), energyMeasureOf s A hA (frontier (cube (latticePt n z) n)) = 0) →
      ∀ (N : ℕ) (hN : 2 ≤ (N : ℤ)) (hN' : -(N : ℤ) ≤ -2),
        cellDensityAvg (energyCellMass s A) (p / 2) (half_pos hp) 0 (-2) (-(N : ℤ)) hN' ≤ massBound e (p / 2) A ∧
        ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 / 4 → N₁ ≤ N →
        (∀ ξ : Vec d, (∀ l : ℕ, N ≤ 2 * l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
            ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) (inviscidSolution 0 ξ ω))) ≤
              ENNReal.ofReal (A₀ * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
                (slopeEnergyMeasure ξ A (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) /
                  volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) ∧
          ∀ l : ℕ, N ≤ 2 * l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2) ⊆ cube 0 0 →
            slopeEnergyMeasure ξ A (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) /
                volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) ≤
              ENNReal.ofReal (A₀ * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * l))) * ENNReal.ofReal
                (cubeOscillation (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2)) (-(l : ℤ) + 2)
                  (inviscidSolution 0 ξ ω)) ^ (2 : ℝ)) →
        ∀ X : ℝ≥0∞, (X = cellGradientAvg s p hp N hN ω ∨ X = cellIncrementAvg s p hp N hN ω) →
          X ≤ ENNReal.ofReal (d * ((N : ℝ) + 3) ^ L) * (ENNReal.ofReal ((3 : ℝ) ^ (γ * (p / 2) * N)) *
              cellDensityAvg (energyCellMass s A) (p / 2) (half_pos hp) 0 (-2) (-(N : ℤ)) hN' +
            ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * (N : ℝ)))) * massBound e (p / 2) A) ∧
          ENNReal.ofReal ((3 : ℝ) ^ (γ * (p / 2) * N)) *
              cellDensityAvg (energyCellMass s A) (p / 2) (half_pos hp) 0 (-2) (-(N : ℤ)) hN' ≤
            ENNReal.ofReal (d * ((N : ℝ) + 3) ^ L) * (X +
              ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * (N : ℝ)))) * massBound e (p / 2) A) := by
  have hq : 0 < p / 2 := half_pos hp
  obtain ⟨L, N₁, hL, -, H⟩ := exists_one_realization d hq (by linarith) hA₀
  refine ⟨L, N₁, hL, fun s ↦ ?_⟩
  obtain ⟨ι, hι, e, He⟩ := exists_directions s
  refine ⟨ι, hι, e, fun {A ω} hA hlin hF N hN hN' ↦ ?_⟩
  obtain ⟨⟨E1, E2⟩, ⟨G1, G2⟩, J1, J2⟩ := He hA hlin p hp hq hp1 N hN hN'
  obtain ⟨S1, S2⟩ := sum_mass_le e hA hq (by linarith) (fun i ↦ (hF (some (e i))).1) fun i ↦ (hF (some (e i))).2
  refine ⟨E1.trans (S2 N (by omega)), fun {γ} hγ hγ4 hN₁ hcell X hX ↦ ?_⟩
  have hfin (i : ι) : IsFiniteMeasure (slopeEnergyMeasure (e i).1 A) := isFiniteMeasure_energyMeasureOf (some (e i)) _ hA
  have h := fun i ↦ H hγ hγ4 (continuous_inviscidSolution 0 (e i).1 ω) (slopeEnergyMeasure (e i).1 A)
    (hF (some (e i))).2 N hN₁ (hcell (e i).1).1 (hcell (e i).1).2
  rw [show 2 * (p / 2) = p by ring] at h
  have hd1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast NeZero.one_le
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rcases hX with rfl | rfl
  · exact compare_sum hd1 E1 E2 G1 G2 S1 (fun i ↦ (h i).1.trans (mul_le_mul' le_rfl le_self_add)) fun i ↦ (h i).2.2.1
  · exact compare_sum hd1 E1 E2 J1 J2 S1 (fun i ↦ (h i).2.1) fun i ↦ (h i).2.2.2

end ScalarMultifractal.Points
