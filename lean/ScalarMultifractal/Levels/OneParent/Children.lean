module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import ScalarMultifractal.Levels.OneParent.Select
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Cells.Cover

/-!
# The children of a cell from bounds of three partition sums

Source: `sections/07-levels.tex:129-133` (proof of Proposition 7.5, Step 6). The selection of `Select.lean`,
for the masses of the cells of scale `n = -m - L` of a measure which vanishes on their faces.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

open Parent

variable {d : ℕ}

/-- The mass of `81 Q` is at most the sum of the masses of its `81^d` cells. -/
private theorem measure_enlarged_le {μ : Measure (Vec d)} {n : ℤ}
    (hnull : ∀ z : Fin d → ℤ, μ (frontier (cube (latticePt n z) n)) = 0) (z : Fin d → ℤ) :
    μ (cube (latticePt n z) (n + 4)) ≤ ∑ w ∈ offsets d 40, μ (cube (latticePt n (z + w)) n) := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  refine le_trans (measure_mono_ae ?_) (measure_biUnion_finset_le (offsets d 40) _)
  have h : ∀ᵐ x ∂μ, ∀ z : Fin d → ℤ, x ∉ frontier (cube (latticePt n z) n) :=
    ae_all_iff.2 fun z ↦ measure_eq_zero_iff_ae_notMem.1 (hnull z)
  filter_upwards [h] with x hx hxz
  obtain ⟨z', hz'⟩ := Cells.exists_mem_cube_of_notMem_frontier hx
  refine Set.mem_iUnion₂.2 ⟨z' - z, mem_offsets.2 fun i ↦ ?_, by rwa [add_sub_cancel]⟩
  rw [mem_cube_iff_norm_sub_lt] at hz'
  rw [mem_cube_iff_norm_sub_lt, zpow_add₀ three_ne_zero] at hxz
  have h1 := norm_sub_le_norm_sub_add_norm_sub (latticePt n z') x (latticePt n z)
  rw [norm_sub_rev (latticePt n z') x] at h1
  have h2 := norm_le_pi_norm (latticePt n z' - latticePt n z) i
  have h4 : (latticePt n z' - latticePt n z) i = 3 ^ n * ((z' i : ℝ) - z i) := by
    simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h4, Real.norm_eq_abs, abs_mul, abs_of_pos h3] at h2
  have h5 : |(z' i : ℝ) - z i| < 41 := by
    refine lt_of_mul_lt_mul_left (h2.trans_lt (h1.trans_lt ?_)) h3.le
    norm_num at hxz
    linarith
  have h6 : |z' i - z i| < 41 := by exact_mod_cast h5
  rw [Pi.sub_apply]
  push_cast
  omega

/-- The closed cubes `81 Q` of cells whose indices differ by `82` in one coordinate are disjoint. -/
private theorem disjoint_enlarged {n : ℤ} {z z' : Fin d → ℤ} (h : ∃ i, 82 ≤ |z i - z' i|) :
    Disjoint (closure (cube (latticePt n z) (n + 4))) (closure (cube (latticePt n z') (n + 4))) := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  obtain ⟨i, hi⟩ := h
  rw [Dimension.closure_cube_eq, Dimension.closure_cube_eq]
  refine Metric.closedBall_disjoint_closedBall ?_
  have h2 := norm_le_pi_norm (latticePt n z - latticePt n z') i
  have h4 : (latticePt n z - latticePt n z') i = 3 ^ n * ((z i : ℝ) - z' i) := by
    simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h4, Real.norm_eq_abs, abs_mul, abs_of_pos h3] at h2
  have h5 : (82 : ℝ) ≤ |(z i : ℝ) - z' i| := by exact_mod_cast hi
  rw [dist_eq_norm, zpow_add₀ three_ne_zero]
  have := mul_le_mul_of_nonneg_left h5 h3.le
  norm_num
  linarith

/-- **The children.** Let `a z` be the mass of the cell `z` of scale `n = -m - L`, divided by the mass of
the cell `I = c + □_{-m}`. Suppose that the sums of `a^{b-ε}` and `a^{b+ε}` over `S'` are at most `A₁`
and `A₂`, that the sum of `a^b` over `S` is at least `B`, and that the five numerical conditions hold,
with `α = 3^{-(t+δ)L}` and `β = 3^{-(t-δ)L}`. Then `I` has at least `3^{rL}` children with the slope `t`,
the tolerance `δ` and the doubling constant `K₀/2`. -/
theorem hasChildren_of_sums {μ : Measure (Vec d)} [IsFiniteMeasure μ] {c : Vec d} {m : ℕ}
    (hnull : ∀ z : Fin d → ℤ, μ (frontier (cube (latticePt (childScale m) z) (childScale m))) = 0)
    (hI : μ (cube c (-(m : ℤ))) ≠ 0) {b ε r t δ A₁ A₂ B : ℝ} (hε : 0 < ε) (hb : 0 < b - ε) {N J : ℕ}
    {S S' : Finset (Fin d → ℤ)} (hS : ∀ z ∈ S, ∀ w ∈ offsets d N, z + w ∈ S')
    (hSc : ∀ z ∈ S, ∀ w ∈ offsets d N,
      closure (cube (latticePt (childScale m) (z + w)) (childScale m + 4)) ⊆ cube c (3 - (m : ℤ)))
    (h₁ : ∑ z ∈ S', ((μ (cube (latticePt (childScale m) z) (childScale m))).toReal /
      (μ (cube c (-(m : ℤ)))).toReal) ^ (b - ε) ≤ A₁)
    (h₂ : ∑ z ∈ S', ((μ (cube (latticePt (childScale m) z) (childScale m))).toReal /
      (μ (cube c (-(m : ℤ)))).toReal) ^ (b + ε) ≤ A₂)
    (h₃ : B ≤ ∑ z ∈ S, ((μ (cube (latticePt (childScale m) z) (childScale m))).toReal /
      (μ (cube c (-(m : ℤ)))).toReal) ^ b)
    (h₄ : ((3 : ℝ) ^ (-((t + δ) * parentDepth m))) ^ ε * A₁ ≤ B / 4)
    (h₅ : ((3 : ℝ) ^ (-((t - δ) * parentDepth m))) ^ (-ε) * ((2 * N + 1) ^ d * A₂) ≤ B / 4)
    (hJ : (3 : ℝ) ^ (-((t - δ) * parentDepth m)) < 2 ^ J * (3 : ℝ) ^ (-((t + δ) * parentDepth m)))
    (hJN : 40 * J ≤ N)
    (hcard : (2 * N + 1) ^ d * 82 ^ d * (3 : ℝ) ^ (r * parentDepth m) ≤
      B / 2 * ((3 : ℝ) ^ (-((t - δ) * parentDepth m))) ^ (-b)) :
    HasChildren μ c m r t δ (1 / 2 * doublingConst d) := by
  set n := childScale m
  set M := (μ (cube c (-(m : ℤ)))).toReal
  have hM : 0 < M := ENNReal.toReal_pos hI (measure_ne_top _ _)
  have hMe : μ (cube c (-(m : ℤ))) = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let a (z : Fin d → ℤ) : ℝ := (μ (cube (latticePt n z) n)).toReal / M
  obtain ⟨𝒬, hc, hQ, hsep⟩ := exists_children_indices (a := a)
    (fun z ↦ div_nonneg ENNReal.toReal_nonneg hM.le) hε hb (by positivity) (by positivity) hS h₁ h₂ h₃ h₄ h₅
    hJ hJN
  have hcub (z : Fin d → ℤ) : cube (latticePt n z) n ⊆ closure (cube (latticePt n z) (n + 4)) := by
    rw [Dimension.closure_cube_eq, Dimension.cube_eq_ball]
    refine Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall ?_)
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : n ≤ n + 4)
    linarith
  have hdiv (z : Fin d → ℤ) : μ (cube (latticePt n z) n) / μ (cube c (-(m : ℤ))) = ENNReal.ofReal (a z) := by
    simp only [a]
    rw [ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_toReal (measure_ne_top _ _), ← hMe]
  refine ⟨𝒬, ?_, fun z hz z' hz' hne ↦ disjoint_enlarged (hsep z hz z' hz' hne), fun z hz ↦ ?_⟩
  · exact le_of_mul_le_mul_left (hcard.trans hc) (by positivity)
  · obtain ⟨⟨z₀, hz₀, w, hw, rfl⟩, h1, h2, h3⟩ := hQ z hz
    refine ⟨(hcub _).trans (hSc z₀ hz₀ w hw), hSc z₀ hz₀ w hw, ?_, ?_, ?_⟩
    · rw [hdiv]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [hdiv]
      exact ENNReal.ofReal_le_ofReal h2
    · have h4 (z : Fin d → ℤ) : μ (cube (latticePt n z) n) = ENNReal.ofReal (M * a z) := by
        rw [mul_div_cancel₀ _ hM.ne', ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine (measure_enlarged_le hnull _).trans ?_
      change _ ≤ _ * μ (cube (latticePt n (z₀ + w)) n)
      simp_rw [h4]
      have h0 (z : Fin d → ℤ) : 0 ≤ M * a z := by
        rw [mul_div_cancel₀ _ hM.ne']
        exact ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ h0 _, ← ENNReal.ofReal_mul (by unfold doublingConst; positivity),
        ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h3 hM.le).trans_eq ?_)
      rw [doublingConst]
      ring

end ScalarMultifractal.Levels.OneParent
