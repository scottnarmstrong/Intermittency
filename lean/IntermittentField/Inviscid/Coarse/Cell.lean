module

public import IntermittentField.Inviscid.Coarse.Defs
public import AnomalousScaling.Exports.ABKInputsP3
public import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Exports.MeanGradient
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-!
# The mean gradient of a solution on one cell (Lemma 7.2, `(e.inv.coarse)` on a cell)

For a weak solution `u` of `-∇·a_0∇u = 0` in `□_0` and a cube `Q = x + □_n ⊆ □_0`, ABK (2.18) and
(2.52) give `|(∇u)_Q|² ≤ λ^{-1}_{1/4,2}(Q; a_0) ⨍_Q ν|∇u|²`, because the symmetric part of `a_0` is
`ν I`.  The restriction of the weak solution to `Q` is `isDivFormWeakSolutionOn_restrict`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `|(∇u)_Q|² |Q| ≤ λ^{-1}(Q; a_0) ν ∫_Q |∇u|²`, all quantities real. -/
theorem ivcoarse_cell_real [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) {n : ℤ}
    {x : Vec d} (hQ : cube x n ⊆ cube 0 0) (u : H1Function (cube (0 : Vec d) 0))
    (hu : IsDivFormWeakSolutionOn (coeffField ν 0 ω) (cube 0 0) u 0) :
    vecNormSq (volumeAverageVec (cube x n) u.grad) * (volume (cube x n)).toReal ≤
      (lowerEllipticity (1 / 4) (.finite 2) 1 x n (coeffField ν 0 ω).toFun)⁻¹ * ν *
        ∫ y in cube x n, vecNormSq (u.grad y) := by
  have hdom := cube_isDomain x n
  have hQ1 : rotCube (1 : Mat d) x n = cube x n := compare_rotCube_one x n
  have hopen : IsOpen (rotCube (1 : Mat d) x n) := hQ1 ▸ hdom.1
  have hsub : rotCube (1 : Mat d) x n ⊆ cube 0 0 := hQ1 ▸ hQ
  have hw := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hopen hsub hu
  have hell : IsUniformlyElliptic (rotCube (1 : Mat d) x n) (coeffField ν 0 ω).toFun :=
    coeffField_isUniformlyElliptic hν 0 ω (hQ1 ▸ hdom.2.1)
  have key := AnomalousScaling.Exports.vecNormSq_volumeAverageVec_grad_le hell _ hw
    (t := 1 / 4) (by norm_num)
  have hgrad : ((u.restrict hopen hsub)).grad = u.grad := rfl
  rw [hgrad, hQ1] at key
  have hE : volumeAverage (cube x n) (fun p ↦ vecDot (u.grad p)
      (matVecMul ((coeffField ν 0 ω).toFun p) (u.grad p))) =
      ν * ((volume (cube x n)).toReal⁻¹ * ∫ y in cube x n, vecNormSq (u.grad y)) := by
    unfold volumeAverage
    have h : ∀ p, vecDot (u.grad p) (matVecMul ((coeffField ν 0 ω).toFun p) (u.grad p)) =
        ν * vecNormSq (u.grad p) := fun p ↦
      vecDot_matVecMul_of_add_swap (coeffField_add_swap ν 0 ω p) _
    simp only [h, integral_const_mul]
    ring
  rw [hE] at key
  have hvol : 0 < (volume (cube x n)).toReal :=
    ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
  calc _ ≤ ((lowerEllipticity (1 / 4) (.finite 2) 1 x n (coeffField ν 0 ω).toFun)⁻¹ *
        (ν * ((volume (cube x n)).toReal⁻¹ * ∫ y in cube x n, vecNormSq (u.grad y)))) *
        (volume (cube x n)).toReal := mul_le_mul_of_nonneg_right key hvol.le
    _ = _ := by field_simp
end IntermittentField
