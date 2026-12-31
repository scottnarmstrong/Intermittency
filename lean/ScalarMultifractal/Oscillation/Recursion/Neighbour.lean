module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import ScalarMultifractal.Oscillation.Recursion.Moment
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Projections.Face
import Mathlib.Analysis.MeanInequalities
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Oscillation.Window.Neighbours

/-!
# From the oscillation on the cubes `U_*` to the oscillation moment of a coarser scale

`sections/06-pressure.tex:121, 130`: a cube `U` of scale `-m'` meets at most `2^d` cells `I'` of this scale,
`M(U; u) ≤ ∑ 3^{m'} osc_{I'} u`, and each `I'` occurs for at most `3^d 3^{d(m-m')}` of the cubes `U = U(y)` attached
to cells `y` of scale `-m`. So the sum of `|I| 𝔼 M(U(I); u)^p` is at most `C V(m', K)^p`. This is used in the
recursion and in the joining step.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField ScalarMultifractal.Oscillation.Window
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Recursion

variable {d : ℕ}

/-- `3^{d(m-m'+1)} |I| = 3^d |I'|` for `|I| = 3^{-dm}`, `|I'| = 3^{-dm'}`. -/
private theorem pow_mul_volume_cube {m m' : ℕ} (hm : m' ≤ m) (c c' : Vec d) :
    ((3 ^ (d * (((m : ℤ) + -(m' : ℤ)).toNat + 1)) : ℕ) : ℝ≥0∞) * volume (cube c (-(m : ℤ))) =
      3 ^ d * volume (cube c' (-(m' : ℤ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e : (((m' + k : ℕ) : ℤ) + -(m' : ℤ)).toNat = k := by omega
  rw [e, Cells.volume_cube_eq_ofReal, Cells.volume_cube_eq_ofReal, mul_add, mul_one, pow_add, Nat.cast_mul,
    mul_comm ((3 ^ (d * k) : ℕ) : ℝ≥0∞), mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

/-- `M(U; u)^p ≤ (2^d)^{p-1} ∑_{I'} (3^{m'} osc_{I'} u)^p`, the sum over the cells `I'` of the scale `-m'` of `U` which
meet it. -/
private theorem oscillation_rpow_le {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 1 ≤ p) (m' : ℕ) (x₀ : Vec d) :
    ENNReal.ofReal (cubeOscillation (cube x₀ (-(m' : ℤ))) (-(m' : ℤ)) u) ^ p ≤
      (2 ^ d : ℝ≥0∞) ^ (p - 1) * ∑ v ∈ (finite_neighbours x₀ (-(m' : ℤ))).1.toFinset,
        (ENNReal.ofReal ((3 : ℝ) ^ m') * Metric.ediam (u '' cube (latticePt (-(m' : ℤ)) v) (-(m' : ℤ)))) ^ p := by
  have hcard : ((finite_neighbours x₀ (-(m' : ℤ))).1.toFinset.card : ℝ≥0∞) ≤ 2 ^ d := by
    have h := (finite_neighbours x₀ (-(m' : ℤ))).2
    rw [Set.ncard_eq_toFinset_card _ (finite_neighbours x₀ (-(m' : ℤ))).1] at h
    exact_mod_cast h
  have h := ofReal_cubeOscillation_le_sum x₀ (-(m' : ℤ)) hu.continuousOn
  rw [neg_neg, zpow_natCast] at h
  refine (ENNReal.rpow_le_rpow h (zero_le_one.trans hp)).trans ((ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp).trans ?_)
  exact mul_le_mul' (ENNReal.rpow_le_rpow hcard (by linarith only [hp])) le_rfl

/-- **Passage to the coarser scale.** Let `U(y)`, `y ∈ S`, be cubes of scale `-m'` in `D ∩ K`, centred at points of `3^l ℤ^d`,
`l ≤ -m'`, nearest to the centres of the cells `y` of scale `-m ≤ -m'`, and let the weights satisfy `w_y ≤ A |I_y|`. Then
`𝔼 ∑_y w_y M(U(y); u_ξ)^p ≤ A 6^{dp} V(m', K)^p`. -/
theorem sum_oscillation_le_oscMoment [NeZero d] (M : ABKModel d) (ξ : Vec d) {p : ℝ} (hp : 1 ≤ p)
    (hmeas : ∀ U : Set (Vec d), AEMeasurable (fun ω ↦ Metric.ediam (inviscidSolution 0 ξ ω '' U)) M.P.toMeasure)
    {m m' : ℕ} {l : ℤ} (hl : l ≤ -(m' : ℤ)) (hm : m' ≤ m) {K : Set (Vec d)} (S : Finset (Fin d → ℤ))
    (z : (Fin d → ℤ) → Fin d → ℤ)
    (hz : ∀ y ∈ S, ∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ l * z y i| ≤ (3 : ℝ) ^ l / 2)
    (hU : ∀ y ∈ S, cube (latticePt l (z y)) (-(m' : ℤ)) ⊆ cube 0 0 ∧ cube (latticePt l (z y)) (-(m' : ℤ)) ⊆ K)
    (w : (Fin d → ℤ) → ℝ≥0∞) {A : ℝ≥0∞} (hw : ∀ y ∈ S, w y ≤ A * volume (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)))) :
    ∫⁻ ω, ∑ y ∈ S, w y * ENNReal.ofReal (cubeOscillation (cube (latticePt l (z y)) (-(m' : ℤ))) (-(m' : ℤ))
        (inviscidSolution 0 ξ ω)) ^ p ∂M.P.toMeasure ≤ A * (6 ^ d) ^ p * oscMoment M ξ p m' K := by
  classical
  let N (y : Fin d → ℤ) : Finset (Fin d → ℤ) := (finite_neighbours (latticePt l (z y)) (-(m' : ℤ))).1.toFinset
  let T := (finite_cellsNear m' K).toFinset
  let f (v : Fin d → ℤ) : ℝ≥0∞ := ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ m') *
    Metric.ediam (inviscidSolution 0 ξ ω '' cube (latticePt (-(m' : ℤ)) v) (-(m' : ℤ)))) ^ p ∂M.P.toMeasure
  set c : ℝ≥0∞ := (2 ^ d) ^ (p - 1) with hc
  set V : ℝ≥0∞ := volume (cube (0 : Vec d) (-(m : ℤ))) with hV
  have hvol (x : Vec d) (n : ℤ) : volume (cube x n) = volume (cube (0 : Vec d) n) := by
    rw [Cells.volume_cube_eq_ofReal, Cells.volume_cube_eq_ofReal]
  have hmem {v y : Fin d → ℤ} (h : v ∈ N y) :
      (cube (latticePt (-(m' : ℤ)) v) (-(m' : ℤ)) ∩ cube (latticePt l (z y)) (-(m' : ℤ))).Nonempty :=
    (finite_neighbours (latticePt l (z y)) (-(m' : ℤ))).1.mem_toFinset.1 h
  have hN : ∀ y ∈ S, N y ⊆ T := fun y hy v hv ↦ by
    have hv := hmem hv
    refine (Set.Finite.mem_toFinset _).2 ⟨neighbour_mem_cellIndex (by omega) (hU y hy).1 hv, ?_⟩
    exact hv.mono (Set.inter_subset_inter_right _ (hU y hy).2)
  have hcount (v : Fin d → ℤ) : ((S.filter fun y ↦ v ∈ N y).card : ℝ≥0∞) * V ≤
      3 ^ d * volume (cube (latticePt (-(m' : ℤ)) v) (-(m' : ℤ))) := by
    have h := card_cells_of_neighbour_le hl (show -(m : ℤ) ≤ -(m' : ℤ) by omega) v (S.filter fun y ↦ v ∈ N y) fun y hy ↦
      ⟨z y, hz y (Finset.mem_filter.1 hy).1, hmem (Finset.mem_filter.1 hy).2⟩
    rw [← pow_mul_volume_cube hm 0]
    exact mul_le_mul' (by exact_mod_cast h) le_rfl
  have hc6 : c * 3 ^ d ≤ (6 ^ d : ℝ≥0∞) ^ p := by
    have h2 : (6 : ℝ≥0∞) ^ d = 2 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
    rw [h2, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp)]
    refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith only)) ?_
    calc (3 : ℝ≥0∞) ^ d = (3 ^ d) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hp
  have hX (v : Fin d → ℤ) : AEMeasurable (fun ω ↦ (ENNReal.ofReal ((3 : ℝ) ^ m') *
      Metric.ediam (inviscidSolution 0 ξ ω '' cube (latticePt (-(m' : ℤ)) v) (-(m' : ℤ)))) ^ p) M.P.toMeasure :=
    ((hmeas _).const_mul _).pow_const p
  have hXs (y : Fin d → ℤ) := Finset.aemeasurable_fun_sum (N y) fun v _ ↦ hX v
  calc _ ≤ ∫⁻ ω, ∑ y ∈ S, A * V * (c * ∑ v ∈ N y, (ENNReal.ofReal ((3 : ℝ) ^ m') *
        Metric.ediam (inviscidSolution 0 ξ ω '' cube (latticePt (-(m' : ℤ)) v) (-(m' : ℤ)))) ^ p) ∂M.P.toMeasure :=
        lintegral_mono fun ω ↦ Finset.sum_le_sum fun y hy ↦ mul_le_mul' ((hw y hy).trans_eq (by rw [hvol]))
          (oscillation_rpow_le (continuous_inviscidSolution 0 ξ ω) hp m' _)
    _ = ∑ y ∈ S, A * V * (c * ∑ v ∈ N y, f v) := by
        rw [lintegral_finsetSum' _ fun y _ ↦ ((hXs y).const_mul _).const_mul _]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [lintegral_const_mul'' _ ((hXs y).const_mul _), lintegral_const_mul'' _ (hXs y),
          lintegral_finsetSum' _ fun v _ ↦ hX v]
    _ = ∑ y ∈ S, ∑ v ∈ T, if v ∈ N y then A * V * c * f v else 0 := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hN y hy), ← mul_assoc, Finset.mul_sum]
    _ = ∑ v ∈ T, A * c * f v * ((S.filter fun y ↦ v ∈ N y).card * V) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ v ∈ T, A * c * f v * (3 ^ d * volume (cube (latticePt (-(m' : ℤ)) v) (-(m' : ℤ)))) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul' le_rfl (hcount v)
    _ = A * (c * 3 ^ d) * oscMoment M ξ p m' K := by
        rw [oscMoment_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hc6) le_rfl

end ScalarMultifractal.Oscillation.Recursion
