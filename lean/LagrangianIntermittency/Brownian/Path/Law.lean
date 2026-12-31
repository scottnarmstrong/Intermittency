module

public import SpontaneousStochasticity.Brown.Path
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Brownian path laws: identification, affine scaling and stationary increments

*Lagrangian intermittency*, `sections/10-clt.tex:92-106` (the Brownian facts used in the invariance
principle). A law on the continuous paths is determined by its finite-dimensional distributions, so
Mathlib's pre-Brownian processes identify the laws `brownianMotion x` and
`SpontaneousStochasticity.Brown.brownianPathLaw σ x`. Consequences: the affine space-time scaling
`t ↦ y + c w(κ t)` and the stationarity of the increments `t ↦ w (a + t) - w a`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  SpontaneousStochasticity.Brown
open scoped NNReal

namespace LagrangianIntermittency.Brownian

variable {d : ℕ}

/-- A path-valued random variable whose coordinates are `x` plus a pre-Brownian motion has the law
`brownianMotion x`. -/
theorem llbm_map_eq_brownianMotion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (x : ℝ) {Y : Ω → ContinuousPath ℝ}
    (hY : Measurable Y) (h : ∀ t ω, Y ω t = x + X t ω) : P.map Y = brownianMotion x := by
  have : IsProbabilityMeasure P := (hX.hasLaw ∅).isProbabilityMeasure_iff.2 inferInstance
  have hB := isBrownianReal_brownianMotion x
  have hZ : IsPreBrownianReal (fun (t : ℝ≥0) (p : ContinuousPath ℝ) => p t - x) (brownianMotion
    x) :=
    ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw hB.hasLaw_eval
      hB.hasIndepIncrements
  set Φ : ContinuousPath ℝ → ℝ≥0 → ℝ := fun p t => p t - x with hΦ
  have hΦm : Measurable Φ := by
    refine Measurable.of_eval fun t => ?_
    exact (ContinuousMap.measurable_eval t).sub_const x
  have hXY : (fun ω t => X t ω) = Φ ∘ Y := by
    funext ω t
    simp only [hΦ, Function.comp_apply, h, add_sub_cancel_left]
  have hmap : (P.map Y).map Φ = (brownianMotion x).map Φ := by
    have h1 : IsProjectiveLimit ((P.map Y).map Φ) BrownianReal.projectiveFamily := fun I => by
      rw [Measure.map_map hΦm hY, ← hXY, Measure.map_map (Finset.measurable_restrict I)
        (hXY ▸ hΦm.comp hY)]
      exact (hX.hasLaw I).map_eq
    have h2 : IsProjectiveLimit ((brownianMotion x).map Φ) BrownianReal.projectiveFamily :=
      fun I => by
        rw [Measure.map_map (Finset.measurable_restrict I) hΦm]
        exact (hZ.hasLaw I).map_eq
    exact h1.unique h2
  have hcomap : (inferInstance : MeasurableSpace (ContinuousPath ℝ)) ≤
      MeasurableSpace.comap Φ MeasurableSpace.pi := by
    change (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) ≤ _
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    have he : (fun p : C(ℝ≥0, ℝ) => p t) = (fun f : ℝ≥0 → ℝ => f t + x) ∘ Φ := by
      funext p
      simp only [hΦ, Function.comp_apply, sub_add_cancel]
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t).add_const x).comap_le
  ext S hS
  obtain ⟨T, hT, rfl⟩ := hcomap S hS
  rw [← Measure.map_apply hΦm hT, ← Measure.map_apply hΦm hT, hmap]

/-- A coordinatewise map of the real Brownian paths transports one Brownian path law to another. -/
private theorem llbm_map_law (sigma sigma' : Set.Ioi (0 : ℝ)) (x x' : Vec d)
    {q : Fin d → ContinuousPath ℝ → ContinuousPath ℝ} (hq : ∀ i, Measurable (q i))
    (hlaw : ∀ i, (brownianMotion (x i)).map (q i) = brownianMotion (x' i))
    {T : ContinuousPath (Vec d) → ContinuousPath (Vec d)} (hT : Measurable T)
    (hcomm : ∀ p, T (brownianCoordinatePath sigma p) =
      brownianCoordinatePath sigma' (fun i => q i (p i))) :
    (brownianPathLaw sigma x).toMeasure.map T = (brownianPathLaw sigma' x').toMeasure := by
  change ((Measure.pi fun i => brownianMotion (x i)).map (brownianCoordinatePath sigma)).map T =
    (Measure.pi fun i => brownianMotion (x' i)).map (brownianCoordinatePath sigma')
  have hm := (brownianCoordinatePath_continuous (d := d) sigma).measurable
  have hm' := (brownianCoordinatePath_continuous (d := d) sigma').measurable
  have hQ : Measurable (fun p : Fin d → ContinuousPath ℝ => fun i => q i (p i)) :=
    Measurable.of_eval fun i => (hq i).comp (measurable_pi_apply i)
  have hfin (i : Fin d) : IsProbabilityMeasure ((brownianMotion (x i)).map (q i)) :=
    (Measure.isProbabilityMeasure_map_iff (hq i).aemeasurable).2 inferInstance
  rw [Measure.map_map hT hm,
    show T ∘ brownianCoordinatePath sigma =
      brownianCoordinatePath sigma' ∘ fun p i => q i (p i) from funext hcomm,
    ← Measure.map_map hm' hQ, Measure.pi_map_pi fun i => (hq i).aemeasurable]
  simp_rw [hlaw]

/-- **Affine scaling.** Under the Brownian law of diffusivity `σ` from `x`, the path
`t ↦ y + c w(κ t)` has the Brownian law of diffusivity `c² κ σ` from `y + c x`. -/
theorem llbm_scaling (sigma sigma' : Set.Ioi (0 : ℝ)) (x y : Vec d) (c : ℝ) (κ : ℝ≥0)
    (h : (sigma' : ℝ) = c ^ 2 * κ * sigma) {T : ContinuousPath (Vec d) → ContinuousPath (Vec d)}
    (hT : ∀ w t, T w t = y + c • w (κ * t)) :
    (brownianPathLaw sigma x).toMeasure.map T = (brownianPathLaw sigma' (y + c • x)).toMeasure := by
  have hc : c ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < sigma' := sigma'.2
    simp [h] at this
  set r : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩ with hr
  have hr0 : r ≠ 0 := fun h0 => pow_ne_zero 2 hc (congrArg NNReal.toReal h0)
  let q (i : Fin d) (p : ContinuousPath ℝ) : ContinuousPath ℝ :=
    ⟨fun u => y i + c * p (r⁻¹ * u), by fun_prop⟩
  have hqm (i : Fin d) : Measurable (q i) := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    exact ((ContinuousMap.measurable_eval _).const_mul c).const_add (y i)
  have hTm : Measurable T := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    simp_rw [hT]
    exact ((ContinuousMap.measurable_eval _).const_smul c).const_add y
  refine llbm_map_law sigma sigma' x _ hqm (fun i => ?_) hTm fun p => ?_
  · have hB := isBrownianReal_brownianMotion (x i)
    have hZ : IsPreBrownianReal (fun (t : ℝ≥0) (p : ContinuousPath ℝ) => p t - x i)
        (brownianMotion (x i)) :=
      ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw hB.hasLaw_eval
        hB.hasIndepIncrements
    have hS := hZ.smul (inv_ne_zero hr0)
    have hsqrt : (Real.sqrt ((r⁻¹ : ℝ≥0) : ℝ))⁻¹ = |c| := by
      rw [NNReal.coe_inv, Real.sqrt_inv, inv_inv]
      exact Real.sqrt_sq_eq_abs c
    simp_rw [hsqrt] at hS
    have hS' : IsPreBrownianReal
        (fun (t : ℝ≥0) (p : ContinuousPath ℝ) => c * (p (r⁻¹ * t) - x i)) (brownianMotion (x i))
          := by
      rcases abs_choice c with h' | h' <;> rw [h'] at hS
      · exact hS
      · convert hS.neg using 1
        funext t p
        simp only [Pi.neg_apply, neg_mul, neg_neg]
    refine llbm_map_eq_brownianMotion hS' _ (hqm i) fun t p => ?_
    simp only [q, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine ContinuousMap.ext fun t => funext fun i => ?_
    have ht : r⁻¹ * (brownianVarianceRate sigma' * t) = brownianVarianceRate sigma * (κ * t) := by
      rw [inv_mul_eq_iff_eq_mul₀ hr0]
      refine NNReal.eq ?_
      change 2 * (sigma' : ℝ) * t = c ^ 2 * (2 * (sigma : ℝ) * (κ * t))
      rw [h]
      ring
    rw [hT]
    change y i + c * p i (brownianVarianceRate sigma * (κ * t)) =
      y i + c * p i (r⁻¹ * (brownianVarianceRate sigma' * t))
    rw [ht]

/-- **Stationary increments.** The path `t ↦ w (a + t) - w a` has the Brownian law from `0`. -/
theorem llbm_increments (sigma : Set.Ioi (0 : ℝ)) (x : Vec d) (a : ℝ≥0)
    {T : ContinuousPath (Vec d) → ContinuousPath (Vec d)} (hT : ∀ w t, T w t = w (a + t) - w a) :
    (brownianPathLaw sigma x).toMeasure.map T = (brownianPathLaw sigma 0).toMeasure := by
  set s : ℝ≥0 := brownianVarianceRate sigma * a with hs
  let q (p : ContinuousPath ℝ) : ContinuousPath ℝ := ⟨fun u => p (s + u) - p s, by fun_prop⟩
  have hqm : Measurable q := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hTm : Measurable T := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    simp_rw [hT]
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  refine llbm_map_law sigma sigma x 0 (q := fun _ => q) (fun _ => hqm) (fun i => ?_) hTm
    fun p => ?_
  · have hB := isBrownianReal_brownianMotion (x i)
    have hZ : IsPreBrownianReal (fun (t : ℝ≥0) (p : ContinuousPath ℝ) => p t - x i)
        (brownianMotion (x i)) :=
      ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw hB.hasLaw_eval
        hB.hasIndepIncrements
    refine llbm_map_eq_brownianMotion (hZ.shift s) _ hqm fun t p => ?_
    simp only [q, ContinuousMap.coe_mk, Pi.zero_apply, zero_add, sub_sub_sub_cancel_right]
  · refine ContinuousMap.ext fun t => funext fun i => ?_
    rw [hT]
    change p i (brownianVarianceRate sigma * (a + t)) - p i (brownianVarianceRate sigma * a) =
      p i (s + brownianVarianceRate sigma * t) - p i s
    rw [hs, mul_add]

end LagrangianIntermittency.Brownian
