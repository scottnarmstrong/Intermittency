module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.MeasureTheory.Measure.Regular
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Cells.Overlap
import ScalarMultifractal.Oscillation.Recursion.Moment

/-!
# An eligible cell of every large scale

Source: `sections/07-levels.tex:148` (proof of Theorem 3.7, "Orders and a starting cell"). The cells `I`
meeting a compact set `K ⊂ U` with `μ(K) > μ(U)/2` for which `μ(81 I) > K₀ μ(I)` carry at most
`81^d μ(U)/K₀ = μ(U)/4`, and those with `μ(I) < 3^{-Hm}` at most `3^{(d-H)m}`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling
open IntermittentField ScalarMultifractal.Oscillation.Recursion
open scoped ENNReal

namespace ScalarMultifractal.Levels.Sets

open Parent

variable {d : ℕ}

/-- **Eligible cells exist.** If the faces of the cells are `μ`-null, `H > d` and `U ⊆ D` is open with
`μ(U) > 0`, then for every large `m` there is an eligible cell `I` of scale `-m` with
`closure 81 I ⊆ U`. -/
theorem eventually_exists_eligible {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hnull : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) {U : Set (Vec d)}
    (hU : IsOpen U) (hUD : U ⊆ cube 0 0) (hμU : 0 < μ U) {H : ℝ} (hH : (d : ℝ) < H) :
    ∀ᶠ m : ℕ in atTop, ∃ z : Fin d → ℤ, Eligible H μ (latticePt (-(m : ℤ)) z) m ∧
      closure (cube (latticePt (-(m : ℤ)) z) (4 - (m : ℤ))) ⊆ U := by
  have hUt := measure_ne_top μ U
  obtain ⟨K, hKU, hK, hKμ⟩ := hU.exists_lt_isCompact (ENNReal.half_lt_self hμU.ne' hUt)
  obtain ⟨n₀, hn₀⟩ := Cells.exists_scale_closure_cube_subset hK hU hKU 4
  have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (-((H - d) * m)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h := (tendsto_rpow_atBot_of_base_gt_one (3 : ℝ) (by norm_num)).comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hH)))
    exact h
  filter_upwards [eventually_ge_atTop (-n₀).toNat,
    hlim.eventually_lt_const (ENNReal.div_pos hμU.ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))] with m hm hsmall
  have hmn : -(m : ℤ) ≤ n₀ := by omega
  have e4 : 4 - (m : ℤ) = -(m : ℤ) + 4 := by ring
  by_contra! hno
  let G := (finite_cellsNear m K).toFinset
  have hGc (z) (hz : z ∈ G) : closure (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ) + 4)) ⊆ U :=
    hn₀ _ hmn _ (((finite_cellsNear m K).mem_toFinset.1 hz).2.mono
      (Set.inter_subset_inter_left _ subset_closure))
  -- the cells cover `K`
  have hcov : μ K ≤ ∑ z ∈ G, μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) := by
    refine le_trans (measure_mono_ae ?_) (measure_biUnion_finset_le G _)
    filter_upwards [Cells.ae_exists_mem_cube hnull] with x hx hxK
    obtain ⟨z, hz⟩ := hx (-(m : ℤ))
    refine Set.mem_biUnion (Finset.mem_coe.2 ((finite_cellsNear m K).mem_toFinset.2 ⟨?_, x, hz, hxK⟩)) hz
    have h1 := hn₀ _ hmn _ ⟨x, subset_closure hz, hxK⟩ (subset_closure
      (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)))
    have h2 := hUD h1
    rwa [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd] at h2
  have hK0 : (0 : ℝ) < doublingConst d := by unfold doublingConst; positivity
  have hK0' : ENNReal.ofReal (doublingConst d) = 4 * 81 ^ d := by
    rw [doublingConst, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  -- a cell which is not eligible has a small mass
  have hbad (z) (hz : z ∈ G) : μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(H * m))) +
        (ENNReal.ofReal (doublingConst d))⁻¹ * μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ) + 4)) := by
    by_cases h1 : ENNReal.ofReal ((3 : ℝ) ^ (-(H * m))) ≤ μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)))
    · refine le_add_left ?_
      by_contra! h2
      refine hno z ⟨h1, ?_⟩ (e4 ▸ hGc z hz)
      rw [e4]
      refine (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hK0).ne' ENNReal.ofReal_ne_top).1 h2.le
    · exact le_add_right (not_le.1 h1).le
  have hcard : (G.card : ℝ≥0∞) * ENNReal.ofReal ((3 : ℝ) ^ (-(H * m))) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-((H - d) * m))) := by
    have h1 : (G.card : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * m) := by
      have h2 : G.card ≤ 3 ^ (d * m) := by
        rw [← Set.ncard_eq_toFinset_card _ (finite_cellsNear m K)]
        refine (Set.ncard_le_ncard (fun _ hz ↦ hz.1) (finite_cellIndex d _ 0)).trans_eq ?_
        rw [TwoLevel.ncard_cellIndex_eq_pow (by omega), show (0 - -(m : ℤ)).toNat = m by omega]
      rw [← Nat.cast_mul, Real.rpow_natCast]
      exact_mod_cast h2
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hquart : (ENNReal.ofReal (doublingConst d))⁻¹ * (81 ^ d * μ U) = μ U / 4 := by
    rw [hK0', ENNReal.mul_inv (by simp) (by simp), mul_assoc, ← mul_assoc _ _ (μ U),
      ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul, mul_comm, div_eq_mul_inv]
  have hsum : ∑ z ∈ G, μ (cube (latticePt (-(m : ℤ)) z) (-(m : ℤ) + 4)) ≤ 81 ^ d * μ U := by
    have h := Cells.sum_measure_cube_le μ 0 (-(m : ℤ)) 4 G hU.measurableSet fun z hz ↦ by
      rw [zero_add]
      exact subset_closure.trans (hGc z hz)
    simp only [zero_add] at h
    norm_num at h
    exact h
  have hfin : μ K ≤ μ U / 4 + μ U / 4 := by
    refine hcov.trans ((Finset.sum_le_sum hbad).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    refine add_le_add (hcard.trans hsmall.le) ?_
    rw [← hquart]
    exact mul_le_mul_right hsum _
  refine (hfin.trans_eq ?_).not_gt hKμ
  rw [← two_mul, ← mul_div_assoc, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

end ScalarMultifractal.Levels.Sets
