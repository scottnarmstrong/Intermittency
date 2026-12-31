module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Oscillation.Recursion.Moment
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Oscillation.Sum.Sum
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Oscillation.Recursion.Iterate
import ScalarMultifractal.Oscillation.Recursion.Neighbour

/-!
# The window average of the joining step

`sections/06-pressure.tex:130` (proof of Theorem 3.6(a), Step 1): for `K = ½ D̄`, the weighted average of
`𝔼 M(U_*; u_ξ)^p` over cubes `U_* ⊆ ½D` of scale `j_d + 4 - J` centred on `3^{-J} ℤ^d` is at most `C (J+3)^C 𝒮⁰_p(J)`.
This is the oscillation premise of `IntermittentField.inviscidStructureFn_joining_of_cond_growth_oscillation`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Recursion

/-- A cube of scale at least `1` does not lie in `½D`. -/
private theorem scale_le_zero_of_subset_ball {d : ℕ} [NeZero d] {c : Vec d} {s : ℤ}
    (h : cube c s ⊆ Metric.ball (0 : Vec d) (1 / 4)) : s ≤ 0 := by
  by_contra! hs
  have h3 : (3 : ℝ) ≤ 3 ^ s := by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 1 ≤ s by omega)
  have h1 : ‖(fun _ ↦ 1 : Vec d)‖ = 1 := by rw [pi_norm_const, norm_one]
  have hc : c ∈ cube c s := by
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    linarith only [h3]
  have hx : c + (fun _ ↦ 1 : Vec d) ∈ cube c s := by
    rw [mem_cube_iff_norm_sub_lt, add_sub_cancel_left, h1]
    linarith only [h3]
  have h4 := mem_ball_zero_iff.1 (h hc)
  have h5 := mem_ball_zero_iff.1 (h hx)
  have h6 := norm_sub_le (c + (fun _ ↦ 1 : Vec d)) c
  rw [add_sub_cancel_left, h1] at h6
  linarith only [h4, h5, h6]

/-- **The oscillation premise of the joining step**, for every order `p ∈ [1, P]` and every `j_d`. -/
theorem exists_window_oscillation_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ jd : ℕ, ∃ Co q : ℝ, 0 < Co ∧ 0 ≤ q ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ P →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 →
      ∀ (J : ℤ) (hJ : 2 ≤ J) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ (9 : ℝ) ^ d * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
          cube (latticePt (-J) m) (((jd + 4 : ℕ) : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) (((jd + 4 : ℕ) : ℤ) - J))
            (((jd + 4 : ℕ) : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal (Co * ((J : ℝ) + 3) ^ q) * inviscidStructureFn M e' p J hJ := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_oscMoment_le d hd cstar hcstar P hP
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_aemeasurable_ediam d hd cstar hcstar.1
  have hKD : Metric.closedBall (0 : Vec d) (1 / 4) ⊆ cube 0 0 := fun x hx ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    linarith only [mem_closedBall_zero_iff.1 hx]
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle jd ↦ ?_⟩
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) _ (isCompact_closedBall _ _) hKD
  refine ⟨9 ^ d * (6 ^ d) ^ P * C, C, by positivity, hC.le, fun p hp hpP M hM hrot e' ξ he' hξ J hJ Z w hZ ↦ ?_⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  lift J to ℕ using by omega
  rcases Z.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · simp
  have hs := scale_le_zero_of_subset_ball (hZ m₀ hm₀).2.2
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, ((jd + 4 : ℕ) : ℤ) - J = -(m' : ℤ) := ⟨J - (jd + 4), by omega⟩
  simp only [hm'] at hZ ⊢
  have hsub : ∀ y ∈ Z, cube (latticePt (-(J : ℤ)) y) (-(m' : ℤ)) ⊆ Metric.closedBall 0 (1 / 4) := fun y hy ↦
    (hZ y hy).2.2.trans Metric.ball_subset_closedBall
  have hN := sum_oscillation_le_oscMoment M ξ hp (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot ξ)
    (m := J) (m' := m') (l := -(J : ℤ)) (by omega) (by omega) Z id
    (fun y _ i ↦ by
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, id_eq, sub_self, abs_zero]
      positivity)
    (fun y hy ↦ ⟨(hsub y hy).trans hKD, hsub y hy⟩) (fun y ↦ ENNReal.ofReal (w y)) (A := ENNReal.ofReal (9 ^ d))
    fun y hy ↦ by
      rw [Cells.volume_cube_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hZ y hy).2.1.trans_eq ?_)
      rw [← Real.rpow_intCast]
      congr 2
      push_cast
      ring
  have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal (∑ y ∈ Z, w y * cubeOscillation (cube (latticePt (-(J : ℤ)) y)
      (-(m' : ℤ))) (-(m' : ℤ)) (inviscidSolution 0 ξ ω) ^ p) = ∑ y ∈ Z, ENNReal.ofReal (w y) * ENNReal.ofReal
        (cubeOscillation (cube (latticePt (-(J : ℤ)) (id y)) (-(m' : ℤ))) (-(m' : ℤ)) (inviscidSolution 0 ξ ω)) ^ p := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y hy ↦ mul_nonneg (hZ y hy).1
      (Real.rpow_nonneg (exosc_cubeOscillation_nonneg _ _ _) _)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [ENNReal.ofReal_mul (hZ y hy).1, ENNReal.ofReal_rpow_of_nonneg (exosc_cubeOscillation_nonneg _ _ _) hp0, id_eq]
  simp only [hpt]
  refine hN.trans ((mul_le_mul' le_rfl (H₁ M hM hrot ξ hξ p ⟨hp, hpP⟩ e' he' m' J (by omega) hJ)).trans ?_)
  have h6 : (6 ^ d : ℝ≥0∞) ^ p ≤ ENNReal.ofReal ((6 ^ d) ^ P) := by
    have h : (6 ^ d : ℝ≥0∞) = ENNReal.ofReal (6 ^ d) := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hpP)
  refine (mul_le_mul' (mul_le_mul' le_rfl h6) le_rfl).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Int.cast_natCast]
  ring

end ScalarMultifractal.Oscillation.Recursion
