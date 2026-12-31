module

public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import MatrixChaos.Spectra.Addresses.Radii
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Frozen.cubeCells_measurableSet

/-! # The upper local dimension from a fractional moment (Theorem 3.3(b))

Source: `sections/05-dimension.tex:297-309`. If the average of `(τ(P)/|P|)^q`, `q < 1`, over the cells of a lattice cube
`I₀` decays like `3^{-βN}`, the cells of mass less than `3^{-sN}` carry a summable mass as soon as `β > (d - s)(1 - q)`,
so the upper local dimension of `τ` is at most `s` almost everywhere on `I₀`. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Upper

variable {d : ℕ}

/-- The mass of the cells of mass less than `t`: `∑_{ρ(Q) < t} ρ(Q) ≤ t^{1-q} ∑_Q ρ(Q)^q`. -/
private theorem measure_light_cells_le (ρ : Measure (Vec d)) (S : Finset (Set (Vec d))) {t : ℝ≥0∞} {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    ρ (⋃ Q ∈ S.filter fun Q ↦ ρ Q < t, Q) ≤ t ^ (1 - q) * ∑ Q ∈ S, ρ Q ^ q := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun Q hQ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun Q ↦ t ^ (1 - q) * ρ Q ^ q) (Finset.filter_subset _ _))
  calc ρ Q = ρ Q ^ (1 - q) * ρ Q ^ q := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq.le, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ _ := by
        gcongr
        exact (Finset.mem_filter.1 hQ).2.le

/-- **The upper local dimension on one cell** from the decay of the average of the powers `q < 1` of the densities. -/
theorem ae_upperLocalDim_le_of_cellDensityAvg {ρ : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), ρ (frontier (cube (latticePt n z) n)) = 0) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {β s : ℝ} (n0 : ℤ) (z : Fin d → ℤ) (hβ : (d - s) * (1 - q) < β)
    (h : ∀ᶠ k : ℕ in atTop, cellDensityAvg ρ q hq z (-n0) (-(n0 + k)) (by omega) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-β * ((n0 : ℝ) + k)))) :
    ∀ᵐ x ∂ρ, x ∈ cube (latticePt (-n0) z) (-n0) → upperLocalDim ρ x ≤ (s : EReal) := by
  have h30 : (0 : ℝ) < 3 := by norm_num
  set δ : ℝ := β - (d - s) * (1 - q)
  have hδ : 0 < δ := sub_pos.2 hβ
  let t (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n0 : ℝ) + k))))
  let S (k : ℕ) : Finset (Set (Vec d)) := cubeCells z (-n0) (-(n0 + k)) (by omega)
  let L (k : ℕ) : Set (Vec d) := ⋃ Q ∈ (S k).filter fun Q ↦ ρ Q < t k, Q
  -- the light cells have summable mass
  have hL : ∀ᶠ k : ℕ in atTop, ρ (L k) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(δ + d) * n0) * ((3 : ℝ) ^ (-δ)) ^ k) := by
    filter_upwards [h] with k hk
    rw [Cells.cellDensityAvg_eq, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_div_of_pos (by positivity)] at hk
    refine (measure_light_cells_le ρ (S k) hq hq1).trans ((mul_le_mul_right hk _).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul h30.le,
      ← Real.rpow_sub h30, ← Real.rpow_add h30, ← Real.rpow_natCast, ← Real.rpow_mul h30.le, ← Real.rpow_add h30]
    congr 2
    push_cast
    ring
  obtain ⟨K, hK⟩ := eventually_atTop.1 hL
  have hsum : ∑' k, ρ (L (k + K)) ≠ ⊤ := by
    have hs : Summable fun k : ℕ ↦ (3 : ℝ) ^ (-(δ + d) * n0) * ((3 : ℝ) ^ (-δ)) ^ (k + K) :=
      ((summable_nat_add_iff K).2 (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))).mul_left _
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k ↦ hK _ (by omega))
  filter_upwards [ae_eventually_notMem hsum, Cells.ae_exists_mem_cube hfr] with x hx hxc hxI
  obtain ⟨m, hm⟩ := eventually_atTop.1 hx
  refine Spectra.Addresses.upperLocalDim_le_of_scaled_triadic (A := (3 : ℝ) ^ (-(n0 : ℝ))) (D := 2) (by positivity)
    two_pos ?_
  filter_upwards [eventually_ge_atTop (m + K)] with k hk
  have hxk := hm (k - K) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hxk
  obtain ⟨v, hv⟩ := hxc (-(n0 + k))
  have hmem : cube (latticePt (-(n0 + k)) v) (-(n0 + k)) ∈ S k :=
    Cells.mem_cubeCells_iff_subset.2 ⟨v, rfl, Cells.cube_subset_of_mem (by omega) hxI hv⟩
  have hge : t k ≤ ρ (cube (latticePt (-(n0 + k)) v) (-(n0 + k))) := by
    by_contra! hlt
    exact hxk (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hmem, hlt⟩)) hv)
  have hr : (3 : ℝ) ^ (-(n0 : ℝ)) / 3 ^ k = (3 : ℝ) ^ (-((n0 : ℝ) + k)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub h30]
    congr 1
    ring
  calc ENNReal.ofReal ((3 : ℝ) ^ (-(n0 : ℝ)) / 3 ^ k) ^ s = t k := by
        rw [hr, ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul h30.le]
        congr 2
        ring
    _ ≤ _ := hge
    _ ≤ _ := by
      refine measure_mono (subset_closure.trans
        ((Cells.closure_cube_subset_closedBall (subset_closure hv)).trans (Metric.closedBall_subset_ball ?_)))
      rw [mul_div_assoc, hr, ← Real.rpow_intCast]
      push_cast
      linarith [Real.rpow_pos_of_pos h30 (-((n0 : ℝ) + k))]

/-- **Exhaustion**: a property which holds almost everywhere on every lattice cell with closure in `D` holds almost
everywhere, for a measure carried by `D` with null faces. -/
theorem ae_of_forall_cell {ρ : Measure (Vec d)} (hD : ρ (closure (cube 0 0))ᶜ = 0)
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), ρ (frontier (cube (latticePt n z) n)) = 0) {p : Vec d → Prop}
    (h : ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      ∀ᵐ x ∂ρ, x ∈ cube (latticePt (-n0) z) (-n0) → p x) : ∀ᵐ x ∂ρ, p x := by
  have h' : ∀ᵐ x ∂ρ, ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      x ∈ cube (latticePt (-n0) z) (-n0) → p x :=
    ae_all_iff.2 fun n0 ↦ ae_all_iff.2 fun z ↦ by
      by_cases hc : closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0
      · filter_upwards [h n0 z hc] with x hx _ using hx
      · exact Eventually.of_forall fun x hx ↦ absurd hx hc
  have h0 : latticePt 0 (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  have hF := hfr 0 0
  rw [h0] at hF
  filter_upwards [h', Cells.ae_exists_mem_cube hfr, measure_eq_zero_iff_ae_notMem.1 hD,
    measure_eq_zero_iff_ae_notMem.1 hF] with x hx hxc hxD hxF
  have hxU : x ∈ cube (0 : Vec d) 0 := by
    by_contra hc
    refine hxF ?_
    rw [(cube_isDomain _ _).1.frontier_eq]
    exact ⟨not_not.1 hxD, hc⟩
  obtain ⟨n, hn⟩ := Cells.exists_scale_closure_cube_subset (isCompact_singleton (x := x)) (cube_isDomain (0 : Vec d) 0).1
    (Set.singleton_subset_iff.2 hxU) 0
  obtain ⟨z, hz⟩ := hxc n
  have hcl := hn n le_rfl (latticePt n z) ⟨x, subset_closure hz, rfl⟩
  refine hx (-n) z ?_ ?_
  · simpa using hcl
  · simpa using hz

end ScalarMultifractal.Dimension.Upper
