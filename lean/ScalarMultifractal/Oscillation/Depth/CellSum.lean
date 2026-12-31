module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import ScalarMultifractal.Cells.Mass

/-!
# Sums over cells of maxima over their subcells

`sections/06-pressure.tex:121`: `L_j(I)^p ≤ ∑_{Q ∈ 𝒞_{-m-j}(I)} |𝔹_Q ξ|^p`, integrated and summed over cells `I` of
scale `-m`. The cells `Q` which occur are distinct, and `|I| = 3^{dj} |Q|`, so the sum is at most `3^{dj}` times the
sum of `|Q| 𝔼 |𝔹_Q ξ|^p` over the cells of scale `-m-j` which meet a set containing the cells `I` (Lemma 6.4(c)).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Depth

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The moment of a maximum over cells is at most the sum of the moments. -/
private theorem lintegral_iSup_rpow_le (μ : Measure Ω) {p : ℝ} (hp : 0 < p) (n k : ℤ) (f : (Fin d → ℤ) → Ω → ℝ≥0∞)
    (hf : ∀ y ∈ cellIndex d n k, AEMeasurable (f y) μ) :
    ∫⁻ ω, (⨆ y ∈ cellIndex d n k, f y ω) ^ p ∂μ ≤ ∑ y ∈ (finite_cellIndex d n k).toFinset, ∫⁻ ω, f y ω ^ p ∂μ := by
  rw [← lintegral_finsetSum' _ fun y hy ↦ (hf y ((Set.Finite.mem_toFinset _).1 hy)).pow_const p]
  refine lintegral_mono fun ω ↦ ?_
  rw [← ENNReal.le_rpow_inv_iff hp]
  refine iSup₂_le fun y hy ↦ (ENNReal.le_rpow_inv_iff hp).2 ?_
  exact Finset.single_le_sum (f := fun y ↦ f y ω ^ p) (fun _ _ ↦ zero_le) ((Set.Finite.mem_toFinset _).2 hy)

/-- The cells of scale `-m` in `D` have total volume at most one. -/
theorem sum_volume_cells_le_one (m : ℕ) {S : Finset (Fin d → ℤ)} (hS : ∀ z ∈ S, z ∈ cellIndex d (-(m : ℤ)) 0) :
    ∑ z ∈ S, volume (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) ≤ 1 := by
  obtain ⟨hdis, hsub, -⟩ := cube_cellPartition (show -(m : ℤ) ≤ 0 by omega) (0 : Vec d)
  simp only [zero_add] at hdis hsub
  change (cellIndex d (-(m : ℤ)) 0).PairwiseDisjoint fun y ↦ cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) at hdis
  rw [← measure_biUnion_finset (fun z hz w hw h ↦ hdis (hS z hz) (hS w hw) h) fun z _ ↦ measurableSet_cube _ _]
  refine (measure_mono (Set.iUnion₂_subset fun z hz ↦ hsub z (hS z hz))).trans_eq ?_
  rw [Cells.volume_cube_eq_ofReal]
  simp

/-- **The short depths.** For cells `I ⊆ K'` of scale `-m` in `D`, the sum of `|I| 𝔼 L_j(I)^p` is at most `3^{dj}` times the
sum of `|Q| 𝔼 f_Q^p` over the cells `Q` of `D` of scale `-m-j` which meet `K'`. -/
theorem sum_lintegral_iSup_rpow_le (μ : Measure Ω) {p : ℝ} (hp : 0 < p) (m j : ℕ) {S : Finset (Fin d → ℤ)}
    {K' : Set (Vec d)} (hS : ∀ z ∈ S, z ∈ cellIndex d (-(m : ℤ)) 0 ∧ cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)) ⊆ K')
    (f : Vec d → Ω → ℝ≥0∞) (hf : ∀ y ∈ cellIndex d (-((m : ℤ) + j)) 0,
      (cube (latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ∩ K').Nonempty →
        AEMeasurable (f (latticePt (-((m : ℤ) + j)) y)) μ) :
    ∑ z ∈ S, volume (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) *
        ∫⁻ ω, (⨆ y ∈ cellIndex d (-((m : ℤ) + j)) (-(m : ℤ)),
          f (latticePt (-(m : ℤ)) z + latticePt (-((m : ℤ) + j)) y) ω) ^ p ∂μ ≤
      ENNReal.ofReal (3 ^ (d * j)) * ∑ᶠ y ∈ {y | y ∈ cellIndex d (-((m : ℤ) + j)) 0 ∧
        (cube (latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ∩ K').Nonempty},
          volume (cube (latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j))) *
            ∫⁻ ω, f (latticePt (-((m : ℤ) + j)) y) ω ^ p ∂μ := by
  classical
  set n : ℤ := -((m : ℤ) + j) with hn
  have hnm : n ≤ -(m : ℤ) := by omega
  let G (v : Fin d → ℤ) : ℝ≥0∞ := if (cube (latticePt n v) n ∩ K').Nonempty then
    volume (cube (latticePt n v) n) * ∫⁻ ω, f (latticePt n v) ω ^ p ∂μ else 0
  let F (Q : Set (Vec d)) : ℝ≥0∞ := ⨆ v, ⨆ _ : cube (latticePt n v) n = Q, G v
  have hFG (v : Fin d → ℤ) : F (cube (latticePt n v) n) = G v :=
    le_antisymm (iSup₂_le fun w hw ↦ by rw [Cells.cube_latticePt_injective n hw]) (le_iSup₂_of_le v rfl le_rfl)
  have hvol (c c' : Vec d) : volume (cube c (-(m : ℤ))) = ENNReal.ofReal (3 ^ (d * j)) * volume (cube c' n) := by
    rw [Cells.volume_cube_eq_ofReal, Cells.volume_cube_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_add (by norm_num), hn]
    congr 2; push_cast; ring
  have hcell : ∀ z ∈ S, volume (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) *
      ∫⁻ ω, (⨆ y ∈ cellIndex d n (-(m : ℤ)), f (latticePt (-(m : ℤ)) z + latticePt n y) ω) ^ p ∂μ ≤
      ENNReal.ofReal (3 ^ (d * j)) * ∑ Q ∈ cubeCells z (-(m : ℤ)) n hnm, F Q := fun z hz ↦ by
    have hpart : ∀ y ∈ cellIndex d n (-(m : ℤ)), cube (latticePt (-(m : ℤ)) z + latticePt n y) n ⊆
        cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)) := (cube_cellPartition hnm (latticePt (-(m : ℤ)) z)).2.1
    have hunit : cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)) ⊆ cube (0 : Vec d) 0 := by
      have := (cube_cellPartition (show -(m : ℤ) ≤ 0 by omega) (0 : Vec d)).2.1 z (hS z hz).1
      rwa [zero_add] at this
    have key : ∀ y ∈ cellIndex d n (-(m : ℤ)), ∃ v, latticePt (-(m : ℤ)) z + latticePt n y = latticePt n v ∧
        v ∈ cellIndex d n 0 ∧ (cube (latticePt n v) n ∩ K').Nonempty := fun y hy ↦ by
      refine ⟨_, Cells.latticePt_add_latticePt hnm z y, ?_, ?_⟩ <;> have hsub := hpart y hy <;>
        rw [Cells.latticePt_add_latticePt hnm z y] at hsub
      · have h0 := (hsub.trans hunit) (Cells.latticePt_mem_cube n _)
        rw [← zero_add (latticePt n _)] at h0
        exact TwoLevel.two_window_grid_centre_mem_iff.1 h0
      · exact ⟨_, Cells.latticePt_mem_cube n _, (hS z hz).2 (hsub (Cells.latticePt_mem_cube n _))⟩
    refine (mul_le_mul' le_rfl (lintegral_iSup_rpow_le μ hp n _ _ fun y hy ↦ ?_)).trans (le_of_eq ?_)
    · obtain ⟨v, hv, hv0, hvK⟩ := key y hy
      rw [hv]; exact hf v hv0 hvK
    · rw [Cells.sum_cubeCells, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨v, hv, -, hvK⟩ := key y ((Set.Finite.mem_toFinset _).1 hy)
      rw [hv, hFG, hvol _ (latticePt n v), mul_assoc]
      simp only [G, ite_eq_left hvK]
  have hnest := Cells.sum_cubeCells_nested (0 : Fin d → ℤ) (show -(m : ℤ) ≤ 0 by omega) hnm F
  have h0 (y : Fin d → ℤ) : (fun i ↦ (3 : ℤ) ^ (0 - -(m : ℤ)).toNat * (0 : Fin d → ℤ) i) + y = y := by
    funext i; simp
  simp only [h0] at hnest
  have hl0 : latticePt 0 (0 : Fin d → ℤ) = (0 : Vec d) := by funext i; simp [latticePt]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  refine (Finset.sum_le_sum_of_subset fun z hz ↦ (finite_cellIndex d (-(m : ℤ)) 0).mem_toFinset.2 (hS z hz).1).trans ?_
  rw [← hnest, Cells.sum_cubeCells]
  simp only [hl0, zero_add, hFG]
  have hfin : {y | y ∈ cellIndex d n 0 ∧ (cube (latticePt n y) n ∩ K').Nonempty}.Finite :=
    (finite_cellIndex d n 0).subset fun _ h ↦ h.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, show hfin.toFinset = (finite_cellIndex d n 0).toFinset.filter
    fun y ↦ (cube (latticePt n y) n ∩ K').Nonempty by ext y; simp, Finset.sum_filter]

end ScalarMultifractal.Oscillation.Depth
