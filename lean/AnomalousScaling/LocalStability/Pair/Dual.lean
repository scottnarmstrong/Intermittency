module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogJ.Duality
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# The duality display `(e.loc.dual)`

AZ `sections/12-local-stability.tex:164-168`: with `s = 1/8`, `U = c + □_t` and `G` a
Hölder-`1/2` field, `|⨍_U G · f| ≤ C ⟨G⟩_U 3^{-st} [f]_{B^{-s}_{2,2}(U)}`, where
`⟨G⟩_U = ‖G‖_{L^∞(U)} + 3^{t/2} [G]_{C^{0,1/2}(U)}`. Here `A` bounds `|G|` and `H` its
Hölder quotients, and `B` is a bound on `3^{-st}[f]`. It is ABK26 (C.12) with `(e.pre.holder)`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (norm_le_vecNorm)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- A field with bounded Hölder-`1/2` quotients on a cube is square integrable there. -/
theorem memVectorL2_cube_of_holderHalf {c : Vec d} {t : ℤ} {G : Vec d → Vec d} {H : ℝ}
    (hG : ∀ y ∈ cube c t, ∀ z ∈ cube c t,
      vecNorm (G y - G z) ≤ H * vecNorm (y - z) ^ (1 / 2 : ℝ)) :
    MemVectorL2 (cube c t) G := by
  have hdom := rotCube_isDomain (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) c t
  rw [compare_rotCube_one] at hdom
  obtain ⟨hopen, hbdd, x0, hx0⟩ := hdom
  have : IsFiniteMeasure (volume.restrict (cube c t)) :=
    isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
  have hv : ∀ x : Vec d, Continuous fun y : Vec d ↦ H * vecNorm (y - x) ^ (1 / 2 : ℝ) := by
    intro x
    have h : Continuous fun y : Vec d ↦ vecNorm (y - x) := by
      unfold Homogenization.Book.Ch02.vecNorm
      fun_prop
    exact continuous_const.mul (h.rpow_const fun _ ↦ Or.inr (by norm_num))
  have hcont : ContinuousOn G (cube c t) := by
    intro x hx
    have h0 : vecNorm (0 : Vec d) = 0 := by simp [Homogenization.Book.Ch02.vecNorm]
    have hlim : Filter.Tendsto (fun y ↦ H * vecNorm (y - x) ^ (1 / 2 : ℝ))
        (nhdsWithin x (cube c t)) (nhds 0) := by
      simpa [h0] using ((hv x).tendsto x).mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (norm_le_vecNorm _).trans (hG y hy x hx)
  obtain ⟨R, hR⟩ := (hbdd.isCompact_closure.image (hv x0).norm).bddAbove
  refine MemLp.of_bound (hcont.aestronglyMeasurable hopen.measurableSet) (‖G x0‖ + R)
    (ae_restrict_of_forall_mem hopen.measurableSet fun y hy ↦ ?_)
  refine (norm_le_insert' (G y) (G x0)).trans (add_le_add le_rfl ?_)
  exact ((norm_le_vecNorm _).trans (hG y hy x0 hx0)).trans
    ((Real.le_norm_self _).trans (hR ⟨y, subset_closure hy, rfl⟩))

/-- **`(e.loc.dual)`** (`12:165`): if `|G| ≤ A`, `[G]_{C^{0,1/2}(U)} ≤ H` and
`[f]_{B^{-1/8}_{2,2}(U)} ≤ 3^{t/8} B`, then `|⨍_U G · f| ≤ C (A + 3^{t/2} H) B`. -/
theorem exists_abs_average_dot_le_holder (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (t : ℤ) (G f : Vec d → Vec d) (A H B : ℝ),
      0 ≤ A → 0 ≤ H → 0 ≤ B → (∀ y ∈ cube c t, vecNorm (G y) ≤ A) →
      (∀ y ∈ cube c t, ∀ z ∈ cube c t,
        vecNorm (G y - G z) ≤ H * vecNorm (y - z) ^ (1 / 2 : ℝ)) →
      MemVectorL2 (cube c t) f →
      besovNegSeminorm (1 / 8) 1 c t f ≤ ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * t) * B) →
      |volumeAverage (cube c t) fun y ↦ vecDot (G y) (f y)| ≤
        C * (A + (3 : ℝ) ^ ((t : ℝ) / 2) * H) * B := by
  obtain ⟨C₁, hC₁, hdual⟩ := exists_abs_average_dot_le_besovNegSeminorm d
  obtain ⟨C₂, hC₂, hholder⟩ := fracSeminorm_le_holderHalfSeminorm d
  refine ⟨C₁ * (1 + C₂), by positivity,
    fun c t G f A H B hA hH hB hGA hGH hf hfB ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  set U := cube c t with hU
  have hrot : rotCube (1 : Mat d) c t = U := compare_rotCube_one c t
  have hUfin : volume U < ∞ := hrot ▸ (rotCube_isDomain h1 c t).2.1.measure_lt_top
  have hGsq : ∀ y ∈ U, vecNormSq (G y) ≤ A ^ 2 := fun y hy ↦ by
    rw [← Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) (hGA y hy) 2
  have hGmem : MemVectorL2 U G := memVectorL2_cube_of_holderHalf hGH
  have hsup : holderHalfSeminorm U G ≤ ENNReal.ofReal H := by
    refine iInf₂_le_of_le G Filter.EventuallyEq.rfl (iSup₂_le fun y hy ↦ iSup₂_le fun z hz ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (div_le_of_le_mul₀
      (Real.rpow_nonneg (vecNorm_nonneg _) _) hH (hGH y hy z hz))
  set K : ℝ := C₂ * (3 : ℝ) ^ ((1 / 2 - 1 / 8 : ℝ) * (t : ℝ)) * H with hK
  have hK0 : 0 ≤ K := by positivity
  have hfrac : fracSeminorm (1 / 8) U G ≤ ENNReal.ofReal K := by
    have h := hholder (1 / 8) ⟨by norm_num, by norm_num⟩ 1 h1 c t G
    rw [hrot] at h
    refine h.trans ((mul_le_mul_right hsup _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hfin : fracSeminorm (1 / 8) U G ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfrac
  have hsqrt : Real.sqrt (volumeAverage U fun y ↦ vecNormSq (G y)) ≤ A := by
    refine (Real.sqrt_le_left hA).2 ?_
    have hV : 0 < (volume U).toReal := by
      rw [← hrot, volume_toReal_rotCube h1]
      positivity
    have h : ∫ y in U, vecNormSq (G y) ≤ A ^ 2 * (volume U).toReal := by
      refine (Real.le_norm_self _).trans
        ((norm_setIntegral_le_of_norm_le_const hUfin fun y hy ↦ ?_).trans_eq rfl)
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      exact hGsq y hy
    rw [volumeAverage, inv_mul_le_iff₀ hV, mul_comm]
    exact h
  have hfull : fracFullNorm (1 / 8) t U G ≤
      (1 + C₂) * (3 : ℝ) ^ (-((1 / 8 : ℝ) * t)) * (A + (3 : ℝ) ^ ((t : ℝ) / 2) * H) := by
    have hpow : (3 : ℝ) ^ ((1 / 2 - 1 / 8 : ℝ) * (t : ℝ)) =
        (3 : ℝ) ^ (-((1 / 8 : ℝ) * t)) * (3 : ℝ) ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    have h2 : (fracSeminorm (1 / 8) U G).toReal ≤ K := ENNReal.toReal_le_of_le_ofReal hK0 hfrac
    rw [fracFullNorm]
    refine (add_le_add (mul_le_mul_of_nonneg_left hsqrt (by positivity)) h2).trans ?_
    rw [hK, hpow]
    have h3 : 0 ≤ (3 : ℝ) ^ (-((1 / 8 : ℝ) * t)) := by positivity
    have h4 : 0 ≤ (3 : ℝ) ^ ((t : ℝ) / 2) * H := by positivity
    nlinarith only [mul_nonneg h3 h4, mul_nonneg (mul_nonneg hC₂.le h3) hA, mul_nonneg h3 hA]
  have h := hdual 1 h1 c t (1 / 8) (by norm_num) (by norm_num) f G
  rw [hrot] at h
  have h' := (h hf hGmem hfin).trans (mul_le_mul_right hfB _)
  have hfull0 : 0 ≤ fracFullNorm (1 / 8) t U G := fracFullNorm_nonneg _ _ _ _
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  have hcomm : (fun y ↦ vecDot (G y) (f y)) = fun y ↦ vecDot (f y) (G y) :=
    funext fun y ↦ vecDot_comm _ _
  rw [hcomm]
  refine h'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfull hC₁.le)
    (by positivity)).trans_eq ?_)
  have hcancel : (3 : ℝ) ^ (-((1 / 8 : ℝ) * t)) * (3 : ℝ) ^ ((1 / 8 : ℝ) * t) = 1 := by
    rw [← Real.rpow_add three_pos, neg_add_cancel, Real.rpow_zero]
  linear_combination (C₁ * (1 + C₂) * (A + (3 : ℝ) ^ ((t : ℝ) / 2) * H) * B) * hcancel

end AnomalousScaling.LocalStability
