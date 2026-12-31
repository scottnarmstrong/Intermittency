module

public import IntermittentField.Inviscid.Coarse.Cell
public import IntermittentField.Inviscid.Coarse.Geometry
import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Pullback.Field

/-!
# Coarse-grained ellipticity: the bound `(e.inv.coarse)` (Lemma 7.2)

For `ν > 0`, `n ≤ 0`, a weak solution `u` of `-∇·a_0∇u = 0` in `D = □_0` (for instance
`u = u^ν_0[ξ]`, whose gradient is `ξ + ∇w` with `w ∈ H¹₀(D)`) and a union `W` of cells of `𝒞_n(D)`,
`‖P_n ∇u‖²_{L²(W)} ≤ 3^{-an} K_{a,ν} (ν/σ̄_0(ν)) ∫_W |∇u|²`, in `ℝ≥0∞` (so `K = ∞` is allowed).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Each cell contributes at most its share of `K`. -/
private theorem ivcoarse_le_K (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {n : ℤ} (hn : n ≤ 0) {z : Fin d → ℤ} (hz : z ∈ cellIndex d n 0) :
    ENNReal.ofReal ((3 : ℝ) ^ (a * n) * sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
      (lowerEllipticity (1 / 4) (.finite 2) 1 (ivcoarse_centre n z) n
        (coeffField ν.1 0 ω).toFun)⁻¹) ≤ ivcoarse_K M a ν ω := by
  unfold ivcoarse_K
  exact le_add_left (le_iSup_of_le n (le_iSup_of_le hn (le_iSup₂_of_le z hz le_rfl)))

/-- **(e.inv.coarse)** (07:136): the mean gradient on the cells of a union `W` of cells of
`𝒞_n(D)`, `W = ⋃_{z ∈ S} (3^n z + □_n)`. -/
theorem ivcoarse_bound (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {n : ℤ} (hn : n ≤ 0) (u : H1Function (cube (0 : Vec d) 0))
    (hu : IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0)
    (S : Finset (Fin d → ℤ)) (hS : ∀ z ∈ S, z ∈ cellIndex d n 0) :
    ∫⁻ x in ⋃ z ∈ S, cube (ivcoarse_centre n z) n,
        ENNReal.ofReal (vecNormSq (ivcoarse_projection n u.grad x)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(a * n))) * ivcoarse_K M a ν ω *
        ENNReal.ofReal (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
        ∫⁻ x in ⋃ z ∈ S, cube (ivcoarse_centre n z) n, ENNReal.ofReal (vecNormSq (u.grad x)) := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have hmeas : ∀ z ∈ S, MeasurableSet (cube (ivcoarse_centre n z) n) := fun z _ ↦
    (cube_isDomain _ n).1.measurableSet
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint fun z ↦ cube (ivcoarse_centre n z) n :=
    fun z _ z' _ h ↦ ivcoarse_cube_disjoint n h
  rw [lintegral_biUnion_finset hdisj hmeas, lintegral_biUnion_finset hdisj hmeas, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  set Q := cube (ivcoarse_centre n z) n with hQ
  set σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 with hσ
  have hσ0 : 0 < σ := (Annealed.sigmaBar _ _).2
  have hν0 : 0 < ν.1 := ν.2
  have hproj : ∀ y ∈ Q, ENNReal.ofReal (vecNormSq (ivcoarse_projection n u.grad y)) =
      ENNReal.ofReal (vecNormSq (volumeAverageVec Q u.grad)) := fun y hy ↦ by
    simp only [ivcoarse_projection, cellOf_eq_of_mem (n := n) (z := z) hy]
    rfl
  have hdom := cube_isDomain (ivcoarse_centre n z) n
  have hfin : volume Q ≠ ∞ := hdom.2.1.measure_lt_top.ne
  rw [setLIntegral_congr_fun hdom.1.measurableSet hproj, setLIntegral_const]
  have hreal := ivcoarse_cell_real ν.2 ω (ivcoarse_cube_subset hn (hS z hz)) u hu
  have hI : ENNReal.ofReal (∫ y in Q, vecNormSq (u.grad y)) = ∫⁻ y in Q, ENNReal.ofReal (vecNormSq (u.grad y)) :=
    ofReal_integral_eq_lintegral_ofReal (Homogenization.integrableOn_vecNormSq_h1Grad
      (u.restrict hdom.1 (ivcoarse_cube_subset hn (hS z hz))))
      (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)
  have hI0 : 0 ≤ ∫ y in Q, vecNormSq (u.grad y) := setIntegral_nonneg hdom.1.measurableSet fun _ _ ↦ vecNormSq_nonneg _
  rw [← hI, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (vecNormSq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul' hI0]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (a * n) := Real.rpow_pos_of_pos (by norm_num) _
  have hKz := ivcoarse_le_K M a ν ω hn (hS z hz)
  calc ENNReal.ofReal ((lowerEllipticity (1 / 4) (.finite 2) 1 (ivcoarse_centre n z) n (coeffField ν.1 0 ω).toFun)⁻¹ * ν.1)
      = ENNReal.ofReal ((3 : ℝ) ^ (-(a * n)) * (ν.1 / σ)) *
        ENNReal.ofReal ((3 : ℝ) ^ (a * n) * σ * (lowerEllipticity (1 / 4) (.finite 2) 1 (ivcoarse_centre n z) n (coeffField ν.1 0 ω).toFun)⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(a * n))) * ENNReal.ofReal (ν.1 / σ) * ivcoarse_K M a ν ω := by
              exact mul_le_mul_right hKz _
          _ = _ := by ring
end IntermittentField
