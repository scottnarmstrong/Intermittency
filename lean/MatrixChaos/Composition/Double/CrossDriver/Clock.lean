module

public import MatrixChaos.Composition.Double.CrossDriver.Kernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.MonotoneContinuity

/-! # The stopped inverse of the crossover clock

On a finite interval the clock has a continuous increasing inverse. Clamping to the range
of that interval extends the inverse to all clock readings.
-/

public section

open MeasureTheory Set Real

namespace MatrixChaos

variable {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)

private theorem crossClock_deriv (hρ : 0 ≤ ρ) (s : ℝ) :
    HasDerivAt (crossClock γ ρ) (γ / (1 + ρ * exp (2 * γ * s))) s := by
  have hc : Continuous fun r : ℝ => γ / (1 + ρ * exp (2 * γ * r)) :=
    continuous_const.div (by fun_prop) fun r => ne_of_gt (by positivity)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem crossClock_strictMono (hγ : 0 < γ) (hρ : 0 ≤ ρ) : StrictMono (crossClock γ ρ) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(crossClock_deriv hρ s).deriv]
  positivity

private theorem crossClock_zero : crossClock γ ρ 0 = 0 := by simp [crossClock]

private noncomputable def crossClockOrderIso {t : ℝ} (ht : 0 ≤ t) :
    Icc (0 : ℝ) t ≃o Icc (0 : ℝ) (crossClock γ ρ t) := by
  let f (s : Icc (0 : ℝ) t) : Icc (0 : ℝ) (crossClock γ ρ t) :=
    ⟨crossClock γ ρ s, by
      simpa only [crossClock_zero] using (crossClock_strictMono hγ hρ).monotone s.property.1,
      (crossClock_strictMono hγ hρ).monotone s.property.2⟩
  apply StrictMono.orderIsoOfSurjective f (fun a b hab => crossClock_strictMono hγ hρ hab)
  intro z
  have hm : (z : ℝ) ∈ Icc (crossClock γ ρ 0) (crossClock γ ρ t) := by
    simpa only [crossClock_zero] using z.property
  obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc ht
    (fun s _ => (crossClock_deriv hρ s).continuousAt.continuousWithinAt) hm
  exact ⟨⟨s, hs⟩, Subtype.ext hsz⟩

/-- Inverse clock stopped at the original time `t`. -/
noncomputable def crossClockStop {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : ℝ :=
  (crossClockOrderIso hγ hρ ht).symm
    ⟨min (max s 0) (crossClock γ ρ t),
      le_min (le_max_right _ _) (by
        rw [← crossClock_zero (γ := γ) (ρ := ρ)]
        exact (crossClock_strictMono hγ hρ).monotone ht), min_le_right _ _⟩

theorem crossClockStop_mem {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    crossClockStop hγ hρ ht s ∈ Icc 0 t :=
  Subtype.property ((crossClockOrderIso hγ hρ ht).symm _)

theorem crossClock_crossClockStop {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    crossClock γ ρ (crossClockStop hγ hρ ht s) = min s (crossClock γ ρ t) := by
  unfold crossClockStop
  let z : Icc (0 : ℝ) (crossClock γ ρ t) :=
    ⟨min (max s 0) (crossClock γ ρ t), le_min (le_max_right _ _)
      (by simpa only [crossClock_zero] using (crossClock_strictMono hγ hρ).monotone ht),
      min_le_right _ _⟩
  have he := congrArg Subtype.val ((crossClockOrderIso hγ hρ ht).apply_symm_apply z)
  change crossClock γ ρ ((crossClockOrderIso hγ hρ ht).symm z : Icc 0 t) =
    min (max s 0) (crossClock γ ρ t) at he
  rwa [max_eq_left hs] at he

theorem continuous_crossClockStop {t : ℝ} (ht : 0 ≤ t) :
    Continuous (crossClockStop hγ hρ ht) :=
  continuous_subtype_val.comp ((crossClockOrderIso hγ hρ ht).symm.continuous.comp
    (((continuous_id.max continuous_const).min continuous_const).subtype_mk _))

theorem crossClockStop_crossClock {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hut : u ≤ t) :
    crossClockStop hγ hρ ht (crossClock γ ρ u) = u := by
  apply (crossClock_strictMono hγ hρ).injective
  rw [crossClock_crossClockStop hγ hρ ht (by
      simpa only [crossClock_zero] using (crossClock_strictMono hγ hρ).monotone hu),
    min_eq_left ((crossClock_strictMono hγ hρ).monotone hut)]

variable {d : ℕ}

include hγ hρ in
private theorem crossKernel_eq_zero_of_not_mem
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) {a b s : ℝ}
    (hs : s ∉ Ico 0 (crossClock γ ρ (min a b))) :
    crossKernel k γ ρ x y a b s = 0 := by
  unfold crossKernel
  split_ifs with h
  · obtain ⟨u, hu, hab, rfl⟩ := h
    exact (hs ⟨by simpa only [crossClock_zero] using (crossClock_strictMono hγ hρ).monotone hu,
      crossClock_strictMono hγ hρ hab⟩).elim
  · rfl

private theorem crossKernel_eq_stop
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) {a b s : ℝ}
    (ht : 0 ≤ min a b) (hs : s ∈ Ico 0 (crossClock γ ρ (min a b))) :
    crossKernel k γ ρ x y a b s = k (exp (crossClockStop hγ hρ ht s) • (x - y)) := by
  have hτ := crossClock_crossClockStop hγ hρ ht hs.1
  rw [min_eq_left hs.2.le] at hτ
  have hu : crossClockStop hγ hρ ht s < min a b :=
    (crossClock_strictMono hγ hρ).lt_iff_lt.mp (by rw [hτ]; exact hs.2)
  have he : ∃ u, 0 ≤ u ∧ u < min a b ∧ crossClock γ ρ u = s :=
    ⟨crossClockStop hγ hρ ht s, (crossClockStop_mem hγ hρ ht s).1, hu, hτ⟩
  have hchoose : he.choose = crossClockStop hγ hρ ht s :=
    (crossClock_strictMono hγ hρ).injective (he.choose_spec.2.2.trans hτ.symm)
  simp only [crossKernel, he, ↓reduceDIte, hchoose]

theorem measurable_crossKernel {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : Continuous k) {γ ρ : ℝ}
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (x y : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    Measurable (crossKernel k γ ρ x y a b) := by
  by_cases ht : 0 ≤ min a b
  · classical
    let A := Ico 0 (crossClock γ ρ (min a b))
    let f := fun s => k (exp (crossClockStop hγ hρ ht s) • (x - y))
    have hf : Continuous f := hk.comp
      ((continuous_exp.comp (continuous_crossClockStop hγ hρ ht)).smul continuous_const)
    have he : crossKernel k γ ρ x y a b = A.piecewise f (fun _ => 0) := by
      funext s
      by_cases hs : s ∈ A
      · simp only [Set.piecewise, ite_eq_left hs]
        exact crossKernel_eq_stop hγ hρ k x y ht hs
      · simp only [Set.piecewise, ite_eq_right hs]
        exact crossKernel_eq_zero_of_not_mem hγ hρ k x y hs
    rw [he]
    exact hf.measurable.piecewise measurableSet_Ico measurable_const

  · have he : ∀ s, crossKernel k γ ρ x y a b s = 0 := by
      intro s
      apply crossKernel_eq_zero_of_not_mem hγ hρ
      intro hs
      have h := crossClock_strictMono hγ hρ (lt_of_not_ge ht)
      rw [crossClock_zero] at h
      exact hs.2.not_ge ((le_of_lt h).trans hs.1)
    rw [show crossKernel k γ ρ x y a b = fun _ => 0 from funext he]
    exact measurable_const

theorem abs_crossKernel_le {k : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hk : ∀ z, |k z| ≤ C)
    (hC : 0 ≤ C) (γ ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (a b s : ℝ) :
    |crossKernel k γ ρ x y a b s| ≤ C := by
  unfold crossKernel
  split_ifs
  · exact hk _
  · simpa only [abs_zero] using hC

/-- Substitute the crossover clock in a covariance integral, with the density set to zero
after the earlier stopping time. -/
theorem integral_crossKernel (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d))
    {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (∫ σ in (0 : ℝ)..s, crossKernel k γ ρ x y a b σ) =
    ∫ u in (0 : ℝ)..(min (crossClockStop hγ hρ ha s) (crossClockStop hγ hρ hb s)),
      γ / (1 + ρ * exp (2 * γ * u)) * k (exp u • (x - y)) := by
  let r := min (crossClockStop hγ hρ ha s) (crossClockStop hγ hρ hb s)
  let A := crossClock γ ρ (min a b)
  let K := crossKernel k γ ρ x y a b
  have hr : 0 ≤ r := le_min (crossClockStop_mem hγ hρ ha s).1 (crossClockStop_mem hγ hρ hb s).1
  have hτ : crossClock γ ρ r = min s A := by
    dsimp only [r, A]
    rw [(crossClock_strictMono hγ hρ).monotone.map_min, crossClock_crossClockStop hγ hρ ha hs,
      crossClock_crossClockStop hγ hρ hb hs, (crossClock_strictMono hγ hρ).monotone.map_min,
      min_min_min_comm, min_self]
  have hcut : (∫ σ in (0 : ℝ)..s, K σ) = ∫ σ in (0 : ℝ)..min s A, K σ := by
    rcases le_total s A with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    have hA : 0 ≤ A := by
      simpa only [A, crossClock_zero] using (crossClock_strictMono hγ hρ).monotone (le_min ha hb)
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hA]
    have he : (Ioc 0 s).indicator K = (Ioc 0 A).indicator K := by
      funext σ
      by_cases hσ : σ ∈ Ioc 0 A
      · simp only [indicator_of_mem hσ, indicator_of_mem (show σ ∈ Ioc 0 s from
          ⟨hσ.1, hσ.2.trans h⟩)]
      rw [indicator_of_notMem hσ]
      by_cases hσ' : σ ∈ Ioc 0 s
      · rw [indicator_of_mem hσ']
        exact crossKernel_eq_zero_of_not_mem hγ hρ k x y
          (fun hm => hσ ⟨hσ'.1, hm.2.le⟩)
      · exact indicator_of_notMem hσ' _
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, he]
  change (∫ σ in (0 : ℝ)..s, K σ) = _
  rw [hcut, ← hτ, ← crossClock_zero (γ := γ) (ρ := ρ)]
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := crossClock γ ρ) (g := K) (a := 0) (b := r)
    (fun u _ => (crossClock_deriv hρ u).continuousAt.continuousWithinAt)
    (fun u _ => crossClock_deriv hρ u) (fun u _ => by positivity)
  rw [he.symm, crossClock_zero]
  apply intervalIntegral.integral_congr_Ioo_of_le hr
  intro u hu
  have hut : u < min a b := hu.2.trans_le (le_min
    ((min_le_left _ _).trans (crossClockStop_mem hγ hρ ha s).2)
    ((min_le_right _ _).trans (crossClockStop_mem hγ hρ hb s).2))
  have hs' : crossClock γ ρ u ∈ Ico 0 A := ⟨by
    simpa only [crossClock_zero] using (crossClock_strictMono hγ hρ).monotone hu.1.le,
    crossClock_strictMono hγ hρ hut⟩
  dsimp only [Function.comp_apply]
  rw [show K (crossClock γ ρ u) = _ from
    crossKernel_eq_stop hγ hρ k x y (le_min ha hb) hs',
    crossClockStop_crossClock hγ hρ (le_min ha hb) hu.1.le hut.le, mul_comm]

end MatrixChaos
