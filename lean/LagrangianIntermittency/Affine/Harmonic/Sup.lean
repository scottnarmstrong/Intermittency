module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Block.Defect12.Harmonic
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Inviscid.Cell.Cover
import IntermittentField.Inviscid.Cell.Div
import SpontaneousStochasticity.Classical.CubeInterpolation
import SpontaneousStochasticity.CubeInterp.HalfMaximum

/-! # The sup bound of a function from its `L²` size and Hölder seminorm (`11-law.tex:15-18`)

`affHarm_sup` is (e.law.sup): a function `w` on `P_j = y + □_j` with `3^{-j}‖w‖_{L̲²(P_j)} ≤ a` and
`3^{-j/2}[w]_{C^{0,1/2}(P_{j-1})} ≤ b` has `3^{-j} sup_{P_{j-2}} |w| ≤ C a^{1/(d+1)} (a+b)^{d/(d+1)}`.
It is SS's interpolation inequality `cube_interpolation` (`p = 2`, `α = 1/2`) on `P_{j-2}`; its
side condition `3^{-(j-2)/2} sup |w| ≤ H` holds with `H = C 3^{j/2} (a + b)` because `|w|` is at
most `3^d 3^j a` at its minimum point. -/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open SpontaneousStochasticity SpontaneousStochasticity.Classical
open scoped Topology

namespace LagrangianIntermittency.Affine

variable {d : ℕ}

/-- (e.law.sup), `11-law.tex:15-18`: `3^{-j} sup_{P_{j-2}} |w| ≤ C a^{1/(d+1)} (a+b)^{d/(d+1)}` for
`a ≥ 3^{-j}‖w₀‖_{L̲²(P_j)}`, for any `w₀` equal to `w` a.e. on `P_{j-1}`, and
`b ≥ 3^{-j/2}[w]_{C^{0,1/2}(P_{j-1})}`. -/
theorem affHarm_sup (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Vec d) (j : ℤ) (w w₀ : Vec d → ℝ) (a b : ℝ),
      MemLp w₀ 2 (volume.restrict (cube y j)) →
      (∀ᵐ z ∂volume.restrict (cube y (j - 1)), w z = w₀ z) → 0 ≤ a → 0 ≤ b →
      (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) w₀ ≤ a →
      (∀ x ∈ cube y (j - 1), ∀ z ∈ cube y (j - 1),
        |w x - w z| ≤ (3 : ℝ) ^ ((j : ℝ) / 2) * b * vecNorm (x - z) ^ (1 / 2 : ℝ)) →
      ∀ x ∈ cube y (j - 2), (3 : ℝ) ^ (-j) * |w x| ≤
        C * a ^ (1 / ((d : ℝ) + 1)) * (a + b) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
  obtain ⟨C₀, hC₀⟩ := cube_interpolation d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set K : ℝ := (3 : ℝ) ^ (d + 1) + 3 * d + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := by positivity
    linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine ⟨max C₀ 0 * K, mul_nonneg (le_max_right _ _) hK0,
    fun y j w w₀ a b hw hae ha0 hb0 ha hb x hx ↦ ?_⟩
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hJ : (0 : ℝ) < (3 : ℝ) ^ j := zpow_pos h3 _
  have hJ2 : (0 : ℝ) < (3 : ℝ) ^ (j - 2) := zpow_pos h3 _
  set s : ℝ := (3 : ℝ) ^ ((j : ℝ) / 2) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos h3 _
  have hss : s * s = (3 : ℝ) ^ j := by
    rw [hs, ← Real.rpow_add h3, add_halves, Real.rpow_intCast]
  have hQ : openCube y ((3 : ℝ) ^ (j - 2)) = cube y (j - 2) :=
    (IntermittentField.ivcell_cube_eq_openCube y (j - 2)).symm
  have hQ1 : closure (openCube y ((3 : ℝ) ^ (j - 2))) ⊆ cube y (j - 1) := by
    rw [hQ, Block.blk_cube_eq_ball, Block.blk_cube_eq_ball]
    refine Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball ?_)
    rw [show j - 1 = j - 2 + 1 by omega, zpow_add_one₀ h3.ne']
    linarith
  have hcont : ContinuousOn w (cube y (j - 1)) := by
    intro x₀ hx₀
    have hv : Continuous fun z : Vec d ↦ s * b * vecNorm (z - x₀) ^ (1 / 2 : ℝ) := by
      refine continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by norm_num))
      unfold vecNorm
      fun_prop
    have h0 : s * b * vecNorm (x₀ - x₀) ^ (1 / 2 : ℝ) = 0 := by
      rw [sub_self, show vecNorm (0 : Vec d) = 0 by simp [vecNorm],
        Real.zero_rpow (by norm_num), mul_zero]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun z hz ↦ hb z hz x₀ hx₀) ?_)
    exact (h0 ▸ hv.tendsto x₀).mono_left nhdsWithin_le_nhds
  have hwc : ContinuousOn w (closure (openCube y ((3 : ℝ) ^ (j - 2)))) := hcont.mono hQ1
  obtain ⟨x₁, hx₁, hess, hmax⟩ := CubeInterp.cube_interpolation_max_abs hJ2 hwc
  -- the unnormalized `L²` integral on `P_{j-2}`
  set A : ℝ := ∫ z in openCube y ((3 : ℝ) ^ (j - 2)), |w z| ^ (2 : ℝ) with hA
  have hQPj : cube y (j - 2) ⊆ cube y j := compare_cube_mono y (by omega)
  have hAeq : A = ∫ z in cube y (j - 2), w₀ z ^ 2 := by
    rw [hA, hQ]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (compare_cube_mono y (by omega : j - 2 ≤ j - 1)) hae] with z hz
    rw [hz, Real.rpow_two, sq_abs]
  have hnw := normalizedL2On_nonneg (cube y j) w₀
  have hN : normalizedL2On (cube y j) w₀ ≤ (3 : ℝ) ^ j * a := by
    rw [zpow_neg, inv_mul_le_iff₀ hJ] at ha
    exact ha
  have hPvol : (volume (cube y j)).toReal = ((3 : ℝ) ^ j) ^ d := (compare_cube_domain y j).2.2.2
  have hAle : A ≤ ((3 : ℝ) ^ j) ^ d * ((3 : ℝ) ^ j * a) ^ 2 := by
    have h1 : ∫ z in cube y (j - 2), w₀ z ^ 2 ≤ ∫ z in cube y j, w₀ z ^ 2 :=
      setIntegral_mono_set hw.integrable_sq (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hQPj)
    have h2 : ∫ z in cube y j, w₀ z ^ 2 = ((3 : ℝ) ^ j) ^ d * normalizedL2On (cube y j) w₀ ^ 2 := by
      rw [normalizedL2On_sq, volumeAverage, hPvol, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    rw [hAeq]
    refine h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact pow_le_pow_left₀ hnw hN 2
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  -- `|w|` is small at its minimum point
  obtain ⟨z₀, hz₀, hmin⟩ : ∃ z₀ ∈ closure (openCube y ((3 : ℝ) ^ (j - 2))),
      ∀ z ∈ closure (openCube y ((3 : ℝ) ^ (j - 2))), |w z₀| ≤ |w z| := by
    have hcpt : IsCompact (closure (openCube y ((3 : ℝ) ^ (j - 2)))) := by
      rw [hQ, Block.blk_cube_eq_ball]
      exact Metric.isBounded_ball.isCompact_closure
    obtain ⟨z₀, hz₀, h⟩ := hcpt.exists_isMinOn ⟨x₁, hx₁⟩ hwc.abs
    exact ⟨z₀, hz₀, fun z hz ↦ h hz⟩
  have hz : |w z₀| ≤ (3 : ℝ) ^ d * ((3 : ℝ) ^ j * a) := by
    have hQfin : volume (cube y (j - 2)) ≠ ⊤ := (compare_cube_domain y (j - 2)).2.2.1
    have hQvol : (volume (cube y (j - 2))).toReal = ((3 : ℝ) ^ (j - 2)) ^ d :=
      (compare_cube_domain y (j - 2)).2.2.2
    have : IsFiniteMeasure (volume.restrict (cube y (j - 2))) := ⟨by simpa using hQfin.lt_top⟩
    have h1 : ((3 : ℝ) ^ (j - 2)) ^ d * |w z₀| ^ 2 ≤ A := by
      have h := integral_mono_ae (integrable_const (|w z₀| ^ 2))
        (hw.integrable_sq.mono_measure (Measure.restrict_mono hQPj le_rfl))
        (show ∀ᵐ z ∂volume.restrict (cube y (j - 2)), |w z₀| ^ 2 ≤ w₀ z ^ 2 by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (compare_cube_mono y (by omega : j - 2 ≤ j - 1)) hae,
            ae_restrict_mem (compare_cube_domain y (j - 2)).1.isOpen.measurableSet] with z hz hzQ
          rw [← hz, ← sq_abs (w z)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hmin z (subset_closure (hQ ▸ hzQ))) 2)
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, hQvol,
        ← hAeq] at h
      exact h
    have h9 : (3 : ℝ) ^ j = 9 * (3 : ℝ) ^ (j - 2) := by
      rw [zpow_sub₀ h3.ne']; ring
    have h2 : ((3 : ℝ) ^ (j - 2)) ^ d * |w z₀| ^ 2 ≤
        ((3 : ℝ) ^ (j - 2)) ^ d * ((3 : ℝ) ^ d * ((3 : ℝ) ^ j * a)) ^ 2 := by
      refine h1.trans (hAle.trans_eq ?_)
      have e : ((3 : ℝ) ^ j) ^ d = ((3 : ℝ) ^ (j - 2)) ^ d * ((3 : ℝ) ^ d) ^ 2 := by
        rw [h9, mul_pow, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2]
        ring
      rw [e]
      ring
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
      (le_of_mul_le_mul_left h2 (by positivity))
  -- the Hölder bound on the closed cube and the side condition
  set H : ℝ := s * (K * (a + b)) with hH
  have hbH : s * b ≤ H := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_mul_of_one_le_left (add_nonneg ha0 hb0) hK1))
      hs0.le
    linarith
  have hHol : ∀ p ∈ closure (openCube y ((3 : ℝ) ^ (j - 2))),
      ∀ q ∈ closure (openCube y ((3 : ℝ) ^ (j - 2))),
      |w p - w q| ≤ H * euclideanDist p q ^ (1 / 2 : ℝ) := by
    intro p hp q hq
    rw [IntermittentField.ivcell_euclideanDist_eq]
    exact (hb p (hQ1 hp) q (hQ1 hq)).trans (mul_le_mul_of_nonneg_right hbH
      (Real.rpow_nonneg (by unfold vecNorm; positivity) _))
  have hW : |w x₁| ≤ (3 : ℝ) ^ j * ((3 : ℝ) ^ d * a + d * b) := by
    have hdist : vecNorm (x₁ - z₀) ≤ d * (3 : ℝ) ^ j := by
      refine Block.blk_vecNorm_le_of_forall_abs_le fun i ↦ ?_
      have h1 := (compare_mem_cube.1 (hQ1 hx₁)) i
      have h2 := (compare_mem_cube.1 (hQ1 hz₀)) i
      have h4 : (3 : ℝ) ^ (j - 1) ≤ (3 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := abs_sub_le (x₁ i) (y i) (z₀ i)
      rw [abs_sub_comm (y i)] at this
      rw [Pi.sub_apply]
      linarith
    have hrt : vecNorm (x₁ - z₀) ^ (1 / 2 : ℝ) ≤ d * s := by
      refine (Real.rpow_le_rpow (by unfold vecNorm; positivity) hdist (by norm_num)).trans ?_
      rw [Real.mul_rpow (by positivity) hJ.le]
      refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hd (by norm_num)).trans_eq
        (Real.rpow_one _)) (le_of_eq ?_) (Real.rpow_nonneg hJ.le _) (by positivity)
      rw [hs, ← Real.rpow_intCast, ← Real.rpow_mul h3.le, mul_one_div]
    have h1 := (hb x₁ (hQ1 hx₁) z₀ (hQ1 hz₀)).trans
      (mul_le_mul_of_nonneg_left hrt (mul_nonneg hs0.le hb0))
    have h2 := abs_sub_abs_le_abs_sub (w x₁) (w z₀)
    have e : s * b * (d * s) = (3 : ℝ) ^ j * (d * b) := by rw [← hss]; ring
    nlinarith only [h1, h2, hz, e]
  have hside : (3 : ℝ) ^ (-(1 / 2 : ℝ) * ((j - 2 : ℤ) : ℝ)) * |w x₁| ≤ H := by
    have e1 : (3 : ℝ) ^ (-(1 / 2 : ℝ) * ((j - 2 : ℤ) : ℝ)) = 3 * s⁻¹ := by
      rw [show -(1 / 2 : ℝ) * ((j - 2 : ℤ) : ℝ) = 1 + -((j : ℝ) / 2) by push_cast; ring,
        Real.rpow_add h3, Real.rpow_one, Real.rpow_neg h3.le]
    have e2 : 3 * s⁻¹ * ((3 : ℝ) ^ j * ((3 : ℝ) ^ d * a + d * b)) =
        s * ((3 : ℝ) ^ (d + 1) * a + 3 * d * b) := by
      rw [← hss, pow_succ]
      field_simp
    rw [e1]
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans (e2.le.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hs0.le
    have h1 : (3 : ℝ) ^ (d + 1) ≤ K := by linarith
    have h2 : 3 * (d : ℝ) ≤ K := by
      have : (0 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := by positivity
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right h1 ha0, mul_le_mul_of_nonneg_right h2 hb0]
  have key := hC₀ (j - 2) y 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) w hwc H hHol
  simp only [← hess, ← hA] at key
  replace key := key hside
  -- collect the powers of `3`
  set θ : ℝ := 1 / ((d : ℝ) + 1) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have h1θ : 1 - θ = (d : ℝ) / ((d : ℝ) + 1) := by rw [hθ]; field_simp; ring
  have h1θ0 : 0 ≤ 1 - θ := by rw [h1θ]; positivity
  rw [show (2 : ℝ) * (1 / 2) / ((d : ℝ) + 2 * (1 / 2)) = θ by rw [hθ]; norm_num] at key
  set T : ℝ := (3 : ℝ) ^ ((j : ℝ) * ((d : ℝ) + 2) / 2) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos h3 _
  have hAroot : A ^ (2 : ℝ)⁻¹ ≤ T * a := by
    have e : ((3 : ℝ) ^ j) ^ d * ((3 : ℝ) ^ j * a) ^ 2 = (T * a) ^ 2 := by
      have e' : T ^ 2 = ((3 : ℝ) ^ j) ^ d * ((3 : ℝ) ^ j) ^ 2 := by
        rw [hT, ← Real.rpow_intCast, ← Real.rpow_mul_natCast h3.le, ← Real.rpow_mul_natCast h3.le,
          ← Real.rpow_mul_natCast h3.le, ← Real.rpow_add h3]
        congr 1
        push_cast
        ring
      rw [mul_pow T, e']
      ring
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_left (mul_nonneg hT0.le ha0)]
    exact e ▸ hAle
  have hpow : (A ^ (2 : ℝ)⁻¹) ^ θ * H ^ (1 - θ) ≤
      (3 : ℝ) ^ j * (K * (a ^ θ * (a + b) ^ (1 - θ))) := by
    have hKab : 0 ≤ K * (a + b) := mul_nonneg hK0 (add_nonneg ha0 hb0)
    have h1 : (A ^ (2 : ℝ)⁻¹) ^ θ ≤ T ^ θ * a ^ θ := by
      rw [← Real.mul_rpow hT0.le ha0]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hAroot hθ0
    have h2 : H ^ (1 - θ) ≤ s ^ (1 - θ) * (K * (a + b) ^ (1 - θ)) := by
      rw [hH, Real.mul_rpow hs0.le hKab, Real.mul_rpow hK0 (add_nonneg ha0 hb0)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)).trans_eq (Real.rpow_one _))
        (Real.rpow_nonneg (add_nonneg ha0 hb0) _)) (Real.rpow_nonneg hs0.le _)
    have h3' : T ^ θ * s ^ (1 - θ) = (3 : ℝ) ^ j := by
      rw [hT, hs, ← Real.rpow_mul h3.le, ← Real.rpow_mul h3.le, ← Real.rpow_add h3,
        ← Real.rpow_intCast]
      congr 1
      rw [hθ]
      field_simp
      ring
    refine (mul_le_mul h1 h2 (Real.rpow_nonneg (mul_nonneg hs0.le hKab) _)
      (mul_nonneg (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg ha0 _))).trans_eq ?_
    rw [← h3']
    ring
  have hx' : |w x| ≤ |w x₁| := hmax x (subset_closure (hQ ▸ hx))
  rw [zpow_neg, inv_mul_le_iff₀ hJ, ← h1θ]
  refine hx'.trans (key.trans ?_)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (mul_nonneg
    (Real.rpow_nonneg (Real.rpow_nonneg hA0 _) _) (Real.rpow_nonneg (mul_nonneg hs0.le
      (mul_nonneg hK0 (add_nonneg ha0 hb0))) _))).trans
    ((mul_le_mul_of_nonneg_left hpow (le_max_right _ _)).trans_eq ?_)
  ring

end LagrangianIntermittency.Affine
