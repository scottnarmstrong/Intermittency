module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Cells
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Positive mass on an interior cell

The cell choice in Step 6 of the proof of Theorem 3.17
(`sections/11-large.tex:68`). Interior closed cells cover an open set at
arbitrarily fine depths. Null boundaries allow a positive-mass closed cell
to be replaced by its open cell.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- An open set of positive mass contains the closure of a positive-mass
triadic cell at a depth at least `N₀`, provided the interior cell boundaries are null. -/
theorem qidim_exists_interior_cell {d : ℕ} {μ : Measure (Vec d)} {U : Set (Vec d)}
    (hU : IsOpen U) (hpos : 0 < μ U) (N₀ : ℕ)
    (hnull : ∀ (n : ℤ) (y : Fin d → ℤ), closure (cube (latticePt n y) n) ⊆ U →
      μ (frontier (cube (latticePt n y) n)) = 0) :
    ∃ (N : ℕ) (y : Fin d → ℤ), N₀ ≤ N ∧
      closure (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ⊆ U ∧
      0 < μ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) := by
  let Q (i : ℕ × (Fin d → ℤ)) := cube (latticePt (-(i.1 : ℤ)) i.2) (-(i.1 : ℤ))
  let I := {i | N₀ ≤ i.1 ∧ closure (Q i) ⊆ U}
  have hclosed (N : ℕ) (y : Fin d → ℤ) :
      closure (Q (N, y)) = Metric.closedBall (latticePt (-(N : ℤ)) y) ((3 : ℝ) ^ (-(N : ℤ)) / 2) :=
    Dimension.closure_cube_eq _ _
  have hcover : U ⊆ ⋃ i : I, closure (Q i.1) := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hlim : Tendsto (fun N : ℕ ↦ (3 : ℝ) ^ (-(N : ℤ))) atTop (𝓝 0) := by
      simpa only [zpow_neg, zpow_natCast, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num))
    obtain ⟨N, hN, hside⟩ := ((eventually_ge_atTop N₀).and
      (hlim.eventually (gt_mem_nhds hr))).exists
    obtain ⟨y, hy⟩ := quenched_round x (-(N : ℤ))
    have hclose : x ∈ closure (Q (N, y)) := by
      rw [hclosed, Metric.mem_closedBall, dist_eq_norm]
      exact hy
    have hsub : closure (Q (N, y)) ⊆ U := by
      intro z hz
      apply hball
      rw [hclosed, Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      have hxy : dist (latticePt (-(N : ℤ)) y) x ≤ (3 : ℝ) ^ (-(N : ℤ)) / 2 := by
        rwa [dist_comm, dist_eq_norm]
      linarith only [dist_triangle z (latticePt (-(N : ℤ)) y) x, hz, hxy, hside]
    exact Set.mem_iUnion.2 ⟨⟨(N, y), hN, hsub⟩, hclose⟩
  have hne := ne_of_gt (hpos.trans_le (measure_mono hcover))
  obtain ⟨⟨⟨N, y⟩, hN, hsub⟩, hmass⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  refine ⟨N, y, hN, hsub, ?_⟩
  change 0 < μ (closure (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) at hmass
  rwa [measure_closure_of_null_frontier (hnull _ _ hsub)] at hmass

end QuenchedIntermittency
