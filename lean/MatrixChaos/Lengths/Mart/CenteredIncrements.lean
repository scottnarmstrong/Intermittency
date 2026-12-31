module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Martingales from centered Gaussian increments -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Lengths

/-- A square-integrable adapted process whose increments have centered Gaussian laws,
independent of the past, has the corresponding deterministic bracket. The increments
may be supplied by almost surely equal measurable representatives. -/
theorem martingales_of_gaussian_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {N : ℝ≥0 → Ω → ℝ} {b : ℝ} (hb : 0 ≤ b) (hN : StronglyAdapted ℱ N)
    (hL2 : ∀ t, MemLp (N t) 2 P)
    (hInc : ∀ t s : ℝ≥0, ∃ D : Ω → ℝ, Measurable D ∧
      (N (t + s) - N t =ᵐ[P] D) ∧
      HasLaw D (gaussianReal 0 (Real.toNNReal (b * s))) P ∧
      Indep (MeasurableSpace.comap D inferInstance) (ℱ t) P) :
    Martingale N ℱ P ∧ Martingale (fun t ω => N t ω ^ 2 - b * t) ℱ P := by
  have hInt (t : ℝ≥0) : Integrable (N t) P := (hL2 t).integrable (by norm_num)
  have hSq (t : ℝ≥0) : Integrable (fun ω => N t ω ^ 2) P := (hL2 t).integrable_sq
  have hstep (t s : ℝ≥0) :
      P[N (t + s) | ℱ t] =ᵐ[P] N t ∧
      P[(fun ω => N (t + s) ω ^ 2) | ℱ t] =ᵐ[P] fun ω => N t ω ^ 2 + b * s := by
    obtain ⟨D, hDm, hD, hLaw, hInd⟩ := hInc t s
    have hD₂ : MemLp D 2 P := hLaw.memLp (memLp_id_gaussianReal' 2 (by simp))
    have hDi : Integrable D P := hD₂.integrable (by norm_num)
    have hDsq : Integrable (fun ω => D ω ^ 2) P := hD₂.integrable_sq
    have hCross : Integrable (N t * D) P := (hL2 t).integrable_mul hD₂
    have hmean : ∫ ω, D ω ∂P = 0 := hLaw.integral_eq.trans integral_id_gaussianReal
    have hvar : ∫ ω, D ω ^ 2 ∂P = b * s := by
      have h := hLaw.variance_eq.trans variance_id_gaussianReal
      rw [variance_eq_integral hDm.aemeasurable, hmean, Real.coe_toNNReal _
        (mul_nonneg hb (NNReal.coe_nonneg s))] at h
      simpa only [sub_zero] using h
    have hm : StronglyMeasurable[MeasurableSpace.comap D inferInstance] D :=
      (comap_measurable D).stronglyMeasurable
    have hce : P[D | ℱ t] =ᵐ[P] 0 := by
      simpa only [hmean, Pi.zero_def] using condExp_indep_eq hDm.comap_le (ℱ.le t) hm hInd
    have hcesq : P[(fun ω => D ω ^ 2) | ℱ t] =ᵐ[P] fun _ => b * s := by
      rw [← hvar]
      exact condExp_indep_eq (f := fun ω => D ω ^ 2) hDm.comap_le (ℱ.le t) (hm.pow 2) hInd
    have hcec : P[N t * D | ℱ t] =ᵐ[P] 0 := by
      exact (condExp_mul_of_stronglyMeasurable_left (hN t) hCross hDi).trans
        (hce.mono fun ω hω => by simp [Pi.mul_apply, hω])
    have hsum : N (t + s) =ᵐ[P] N t + D := hD.mono fun ω hω => by
      change N (t + s) ω - N t ω = D ω at hω
      change N (t + s) ω = N t ω + D ω
      linarith
    have hNt := condExp_of_stronglyMeasurable (ℱ.le t) (hN t) (hInt t)
    have hNtsq := condExp_of_stronglyMeasurable (f := fun ω => N t ω ^ 2)
      (ℱ.le t) ((hN t).pow 2) (hSq t)
    constructor
    · refine (condExp_congr_ae hsum).trans ((condExp_add (hInt t) hDi _).trans ?_)
      filter_upwards [hce] with ω hω
      simp [Pi.add_apply, hNt, hω]
    · have hExpand : (fun ω => N (t + s) ω ^ 2) =ᵐ[P]
          (fun ω => N t ω ^ 2) + (2 : ℝ) • (N t * D) + (fun ω => D ω ^ 2) :=
        hsum.mono fun ω hω => by
          simp only [hω, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
          ring
      refine (condExp_congr_ae hExpand).trans ((condExp_add ((hSq t).add
        (hCross.smul (2 : ℝ))) hDsq _).trans ?_)
      filter_upwards [condExp_add (hSq t) (hCross.smul (2 : ℝ)) (ℱ t),
        condExp_smul (2 : ℝ) (N t * D) (ℱ t), hcec, hcesq] with ω ha hs hc hsq
      simp only [Pi.add_apply] at ha ⊢
      rw [ha, hNtsq, hs, Pi.smul_apply, hc, hsq]
      simp only [Pi.zero_apply, smul_zero, add_zero]
  refine ⟨⟨hN, ?_⟩, ⟨fun t => ((hN t).pow 2).sub stronglyMeasurable_const, ?_⟩⟩
  · intro t u htu
    simpa only [add_comm t, tsub_add_cancel_of_le htu] using (hstep t (u - t)).1
  · intro t u htu
    have h := (hstep t (u - t)).2
    rw [add_comm t, tsub_add_cancel_of_le htu] at h
    refine (condExp_sub (hSq u) (integrable_const (b * (u : ℝ))) (ℱ t)).trans ?_
    rw [condExp_const (ℱ.le t)]
    filter_upwards [h] with ω hω
    simp only [Pi.sub_apply, hω, NNReal.coe_sub htu]
    ring

end MatrixChaos.Lengths
