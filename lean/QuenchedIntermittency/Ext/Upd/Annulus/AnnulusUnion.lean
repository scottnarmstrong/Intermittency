module

public import QuenchedIntermittency.Frozen.Defs.annulusError
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.HomogDet.Transport
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The cell union for an annulus

A geometric partition of a threshold converts the event for the annular
series into a countable union of finite events for cells.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Proportion Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The probability union bound at arbitrary positive layer allocations whose
weighted sum does not exceed the requested annulus threshold. -/
theorem annulus_union {d : ℕ} (M : ABKModel d) (ι : ℤ)
    (u : ℕ → ℝ) (v : ℝ)
    (hs : ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * ((i : ℝ) + 1))) *
        ENNReal.ofReal (u i) ≤ ENNReal.ofReal v)
    (b : ℕ → ℝ≥0∞)
    (hb : ∀ i (z : Vec d), M.P.toMeasure {ω | u i < boundedCellError M z (ι - 1 - i) ω} ≤ b i) :
    M.P.toMeasure {ω | ENNReal.ofReal v < annulusError M ι 0 ω} ≤
      ∑' i : ℕ, (3 : ℝ≥0∞) ^ (d * (i + 2)) * b i := by
  let n (i : ℕ) : ℤ := ι - 1 - i
  let S i := latticeAnnulusFinset d (n i) ι (ι - 1)
  let A (i : ℕ) (y : Fin d → ℤ) := {ω | u i < boundedCellError M (latticePt (n i) y) (n i) ω}
  have hn (i : ℕ) : n i ≤ ι := by dsimp only [n]; omega
  have hmem (i : ℕ) (y : Fin d → ℤ) : y ∈ S i ↔ latticePt (n i) y ∈ cube 0 ι \ cube 0 (ι - 1) := by
    rw [mem_latticeAnnulusFinset_iff (hn i), cube_zero_eq, cube_zero_eq]
    change triadicLatticePoint (n i) y ∈ openCubeSet (originCube d ι) \ openCubeSet (originCube d (ι - 1)) ↔ _
    rw [show triadicLatticePoint (n i) y = latticePt (n i) y by
      funext a
      simp only [triadicLatticePoint, latticePt, Pi.smul_apply, smul_eq_mul]]
  have hc : {ω | ENNReal.ofReal v < annulusError M ι 0 ω} ⊆ ⋃ i, ⋃ y : S i, A i y := by
    intro ω hω
    by_contra hn
    have hcell (i : ℕ) (y : Fin d → ℤ) (hy : latticePt (n i) y ∈ cube 0 ι \ cube 0 (ι - 1)) :
        boundedCellError M (latticePt (n i) y) (n i) ω ≤ u i := by
      exact le_of_not_gt fun h ↦ hn (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨⟨y, (hmem i y).2 hy⟩, h⟩⟩)
    have hW : annulusError M ι 0 ω ≤ ENNReal.ofReal v := by
      unfold annulusError
      refine (ENNReal.tsum_le_tsum fun i ↦ ?_).trans hs
      simp only [zero_add]
      refine mul_le_mul_right (iSup_le fun y ↦ iSup_le fun hy ↦ ENNReal.ofReal_le_ofReal (hcell i y hy)) _
    exact (not_lt_of_ge hW) hω
  refine (measure_mono hc).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i ↦ ?_))
  refine (measure_iUnion_le _).trans ?_
  have hcard : (S i).card ≤ 3 ^ (d * (i + 2)) := by
    have hh := card_latticeAnnulusFinset_le d (j := n i) (outer := ι) (inner := ι - 1)
    have hdiff : (ι - n i).toNat = i + 1 := by dsimp only [n]; omega
    rw [hdiff] at hh
    exact hh
  refine (ENNReal.tsum_le_tsum fun (y : S i) ↦ hb i (latticePt (n i) y)).trans ?_
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  exact mul_le_mul_left (by exact_mod_cast hcard) _

/-- At each layer use a threshold growing as `3^(i/128)`, with the
remaining summable geometric factor allocated to the annulus. -/
theorem annulus_allocations {v : ℝ} (hv : 0 ≤ v) :
    let q := (3 : ℝ) ^ (-(1 / 128 : ℝ))
    ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * ((i : ℝ) + 1))) *
      ENNReal.ofReal ((1 - q) * ((3 : ℝ) ^ ((i : ℝ) / 128)) * v) ≤ ENNReal.ofReal v := by
  intro q
  have hq₀ : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hterm (i : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * ((i : ℝ) + 1))) *
      ENNReal.ofReal ((1 - q) * ((3 : ℝ) ^ ((i : ℝ) / 128)) * v) ≤
        ENNReal.ofReal ((1 - q) * v * q ^ i) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    apply ENNReal.ofReal_le_ofReal
    have he : (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((i : ℝ) + 1)) * (3 : ℝ) ^ ((i : ℝ) / 128) ≤ q ^ i := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by ring_nf; linarith)
    calc
      _ = ((1 - q) * v) * ((3 : ℝ) ^ (-(1 / 64 : ℝ) * ((i : ℝ) + 1)) *
        (3 : ℝ) ^ ((i : ℝ) / 128)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  have hsum := summable_geometric_of_lt_one hq₀.le hq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum.mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one hq₀.le hq]
  congr 1
  field_simp [sub_ne_zero.mpr hq.ne']

end QuenchedIntermittency
