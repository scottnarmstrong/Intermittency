module

public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Function.L2Space
import MatrixChaos.Kernel.K2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-! # Hilbert features for the spatial and spacetime covariances

In spacetime the spatial variable is already in dilated coordinates. Thus the feature
inside the time interval is a translation by `exp s • x`, and the spatial Haar integral
is the autocorrelation at `exp s • (x - y)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.Fields

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}

private theorem spatialFeature_memLp (h : SatisfiesK2 k₀ κ₀ φ) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z => Real.sqrt κ₀ * φ (z - x)) 2 volume :=
  ((h.2.1.continuous.comp (by fun_prop : Continuous (fun z => z - x))).memLp_of_hasCompactSupport
    (h.2.2.1.comp_homeomorph (Homeomorph.subRight x))).const_mul _

/-- Translated features with Gram matrix given by the kernel. -/
noncomputable def spatialFeature (h : SatisfiesK2 k₀ κ₀ φ) (x : EuclideanSpace ℝ (Fin d)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (spatialFeature_memLp h x).toLp _

theorem inner_spatialFeature (h : SatisfiesK2 k₀ κ₀ φ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪spatialFeature h x, spatialFeature h y⟫_ℝ = k₀ (x - y) := by
  rw [L2.inner_def, Kernel.k2_apply_sub h x y, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(spatialFeature_memLp h x).coeFn_toLp, (spatialFeature_memLp h y).coeFn_toLp]
    with z hx hy
  change spatialFeature h x z = _ at hx
  change spatialFeature h y z = _ at hy
  rw [hx, hy, RCLike.inner_apply, conj_trivial]
  calc
    _ = (Real.sqrt κ₀) ^ 2 * (φ (z - x) * φ (z - y)) := by ring
    _ = _ := by rw [Real.sq_sqrt h.1.le]

private def timeCut (t : ℝ≥0) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Prod.fst ⁻¹' Ioc (0 : ℝ) t

private noncomputable def timeFeatureFn (φ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  (timeCut t).indicator fun p => φ (p.2 - Real.exp p.1 • x)

private theorem timeFeature_memLp (h : SatisfiesK2 k₀ 1 φ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (timeFeatureFn φ t x) 2 ((volume : Measure ℝ).prod volume) := by
  let R := Real.exp t * ‖x‖ + 1
  let K := Icc (0 : ℝ) (t : ℝ) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) := volume.prod volume
  have hμ : μ K < ∞ := by
    rw [show μ K = volume K from congrArg (fun m => m K) (Measure.volume_eq_prod _ _).symm]
    exact hK.measure_lt_top
  have : IsFiniteMeasure (μ.restrict K) := ⟨(Measure.restrict_apply_univ K).trans_lt hμ⟩
  have hm : Measurable (timeFeatureFn φ t x) :=
    (h.2.1.continuous.measurable.comp (by fun_prop)).indicator
      (measurable_fst measurableSet_Ioc)
  obtain ⟨C, hC⟩ := h.2.2.1.exists_bound_of_continuous h.2.1.continuous
  have hbound : ∀ p, ‖timeFeatureFn φ t x p‖ ≤ max C 0 := by
    intro p
    by_cases hp : p ∈ timeCut (d := d) t
    · rw [timeFeatureFn, indicator_of_mem hp]
      exact (hC _).trans (le_max_left _ _)
    · rw [timeFeatureFn, indicator_of_notMem hp, norm_zero]
      exact le_max_right _ _
  have hind : K.indicator (timeFeatureFn φ t x) = timeFeatureFn φ t x := by
    apply indicator_eq_self.2
    intro p hp
    have hc : p ∈ timeCut (d := d) t := by
      by_contra hn
      exact hp (indicator_of_notMem hn _)
    change timeFeatureFn φ t x p ≠ 0 at hp
    have hφ : φ (p.2 - Real.exp p.1 • x) ≠ 0 := by
      rwa [timeFeatureFn, indicator_of_mem hc] at hp
    have hz : ‖p.2 - Real.exp p.1 • x‖ < 1 / 2 :=
      mem_ball_zero_iff.1 (h.2.2.2.2.1 (subset_tsupport φ hφ))
    have ht : p.1 ∈ Ioc (0 : ℝ) (t : ℝ) := hc
    refine ⟨⟨ht.1.le, ht.2⟩, mem_closedBall_zero_iff.2 ?_⟩
    have he : ‖Real.exp p.1 • x‖ ≤ Real.exp t * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (norm_nonneg _)
    calc
      ‖p.2‖ ≤ ‖p.2 - Real.exp p.1 • x‖ + ‖Real.exp p.1 • x‖ := norm_le_norm_sub_add _ _
      _ ≤ R := by dsimp [R]; linarith
  change MemLp _ 2 μ
  rw [← hind, memLp_indicator_iff_restrict hK.measurableSet]
  exact MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hbound)

/-- Spacetime features, supported in `(0,t]` in the time coordinate. -/
noncomputable def timeFeature (h : SatisfiesK2 k₀ 1 φ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (timeFeature_memLp h t x).toLp _

theorem inner_timeFeature (h : SatisfiesK2 k₀ 1 φ) (t u : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪timeFeature h t x, timeFeature h u y⟫_ℝ = kernelK k₀ (min t u) x y := by
  rw [L2.inner_def]
  calc
    _ = ∫ p, timeFeatureFn φ t x p * timeFeatureFn φ u y p
        ∂(volume : Measure ℝ).prod volume := by
      apply integral_congr_ae
      filter_upwards [(timeFeature_memLp h t x).coeFn_toLp, (timeFeature_memLp h u y).coeFn_toLp]
        with p hx hy
      change timeFeature h t x p = _ at hx
      change timeFeature h u y p = _ at hy
      rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∫ s : ℝ, ∫ z : EuclideanSpace ℝ (Fin d),
        timeFeatureFn φ t x (s, z) * timeFeatureFn φ u y (s, z) :=
      integral_prod _ ((timeFeature_memLp h t x).integrable_mul (timeFeature_memLp h u y))
    _ = _ := by
      rw [kernelK, intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      refine ae_of_all _ fun s => ?_
      by_cases hs : s ∈ Ioc (0 : ℝ) (min t u : ℝ≥0)
      · have ht' : s ∈ Ioc (0 : ℝ) (t : ℝ) := ⟨hs.1, hs.2.trans (by exact_mod_cast min_le_left t u)⟩
        have hu' : s ∈ Ioc (0 : ℝ) (u : ℝ) := ⟨hs.1, hs.2.trans (by exact_mod_cast min_le_right t u)⟩
        have hi (z : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) (hr : s ∈ Ioc (0 : ℝ) (r : ℝ)) (a) :
            timeFeatureFn φ r z (s, a) = φ (a - Real.exp s • z) :=
          indicator_of_mem (show (s, a) ∈ timeCut (d := d) r from hr) _
        simp_rw [hi x t ht', hi y u hu', indicator_of_mem hs]
        rw [smul_sub, Kernel.k2_apply_sub h, one_mul]
      · rw [indicator_of_notMem hs]
        have hbad : s ∉ Ioc (0 : ℝ) (t : ℝ) ∨ s ∉ Ioc (0 : ℝ) (u : ℝ) := by
          by_contra! hboth
          exact hs ⟨hboth.1.1, by rw [NNReal.coe_min]; exact le_min hboth.1.2 hboth.2.2⟩
        rcases hbad with ht' | hu'
        · simp [timeFeatureFn, timeCut, ht']
        · simp [timeFeatureFn, timeCut, hu']

end MatrixChaos.Fields
