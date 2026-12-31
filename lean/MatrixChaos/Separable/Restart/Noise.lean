module

public import MatrixChaos.Brownian.Api.Separable
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Restart of the separable Gaussian noise

The covariance of the increments changes by translating the integration interval.
Rescaling space by `exp (-r)` restores the original covariance kernel.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem kernel_restart (hk₀ : Continuous k₀) (r u : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelK k₀ (r + u) (Real.exp (-(r : ℝ)) • x) (Real.exp (-(r : ℝ)) • y) -
      kernelK k₀ r (Real.exp (-(r : ℝ)) • x) (Real.exp (-(r : ℝ)) • y) = kernelK k₀ u x y := by
  let f (s : ℝ) := k₀ (Real.exp s •
    (Real.exp (-(r : ℝ)) • x - Real.exp (-(r : ℝ)) • y))
  have hf : Continuous f := hk₀.comp (Real.continuous_exp.smul continuous_const)
  change (∫ s in (0 : ℝ)..((r + u : ℝ≥0) : ℝ), f s) - (∫ s in (0 : ℝ)..(r : ℝ), f s) = _
  rw [NNReal.coe_add, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 r) (hf.intervalIntegrable r (r + u)), add_sub_cancel_left]
  have hshift := intervalIntegral.integral_comp_add_left f (r : ℝ) (a := 0) (b := u)
  rw [add_zero] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp only [f]
  rw [← smul_sub, smul_smul, ← Real.exp_add, show (r : ℝ) + s + -(r : ℝ) = s by ring]

private theorem restart_entry_memLp (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    MemLp (fun ω => X t ω x i j) 2 P := by
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  exact (((g.hasGaussianLaw_eval (t, x)).eval i).eval j).memLp_two

/-- After time `r`, the separable noise rescaled by `exp (-r)` has the original kernel
and tensor. The continuity clause of (K1) justifies splitting the kernel integral. -/
theorem isSepNoise_restart (hX : IsSepNoise P X σS2 σΩ2 k₀) (r : ℝ≥0)
    (hk₀ : Continuous k₀) :
    IsSepNoise P (fun t ω y => X (r + t) ω (Real.exp (-(r : ℝ)) • y) -
      X r ω (Real.exp (-(r : ℝ)) • y)) σS2 σΩ2 k₀ := by
  let a (y : EuclideanSpace ℝ (Fin d)) := Real.exp (-(r : ℝ)) • y
  let _ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  let := hg.isProbabilityMeasure
  refine ⟨fun t y => (hX.measurable (r + t) (a y)).sub (hX.measurable r (a y)), ?_, ?_,
    fun ω y => ((hX.continuous ω (a y)).comp (continuous_const.add continuous_id)).sub
      continuous_const, ?_, ?_⟩
  · classical
    change IsGaussianProcess (E := Fin d → Fin d → ℝ) _ P
    refine hg.of_isGaussianProcess fun p => ?_
    let J : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {(r + p.1, a p.2), (r, a p.2)}
    exact ⟨J, ContinuousLinearMap.proj ⟨(r + p.1, a p.2), by simp [J]⟩ -
      ContinuousLinearMap.proj ⟨(r, a p.2), by simp [J]⟩, fun _ => rfl⟩
  · intro t y i j
    change (∫ ω, X (r + t) ω (a y) i j - X r ω (a y) i j ∂P) = 0
    rw [integral_sub ((restart_entry_memLp hX _ _ _ _).integrable (by norm_num))
      ((restart_entry_memLp hX _ _ _ _).integrable (by norm_num)), hX.centred, hX.centred, sub_zero]
  · intro t ω y
    rw [trace_sub, hX.traceless, hX.traceless, sub_zero]
  · intro t u x y i j k l
    have H₁ := restart_entry_memLp hX (r + t) (a x) i j
    have H₂ := restart_entry_memLp hX r (a x) i j
    have H₃ := restart_entry_memLp hX (r + u) (a y) k l
    have H₄ := restart_entry_memLp hX r (a y) k l
    change (∫ ω, (X (r + t) ω (a x) i j - X r ω (a x) i j) *
      (X (r + u) ω (a y) k l - X r ω (a y) k l) ∂P) = _
    have expand (A B C D : ℝ) : (A - B) * (C - D) = (A * C - A * D) - (B * C - B * D) := by
      ring
    simp only [expand]
    have h₁ := integral_sub (H₁.integrable_mul H₃) (H₁.integrable_mul H₄)
    have h₂ := integral_sub (H₂.integrable_mul H₃) (H₂.integrable_mul H₄)
    have h₃ := integral_sub ((H₁.integrable_mul H₃).sub (H₁.integrable_mul H₄))
      ((H₂.integrable_mul H₃).sub (H₂.integrable_mul H₄))
    simp only [Pi.sub_apply, Pi.mul_apply] at h₁ h₂ h₃
    rw [h₁, h₂] at h₃
    rw [h₃]
    simp only [hX.cov, min_eq_right (le_self_add : r ≤ r + t),
      min_eq_left (le_self_add : r ≤ r + u), min_self, sub_self, sub_zero]
    rw [← mul_sub, ← add_min]
    exact congrArg (_ * ·) (kernel_restart hk₀ r (min t u) x y)

/-- All future increments of the separable noise are independent of its null-augmented past. -/
theorem indep_restart (hX : IsSepNoise P X σS2 σΩ2 k₀) (r : ℝ≥0) :
    Indep (⨆ t, ⨆ y, MeasurableSpace.comap (fun ω => X (r + t) ω y - X r ω y) inferInstance)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) r) P := by
  simpa only [MeasurableSpace.comap_process_pi] using hX.indep_increments_past r

end MatrixChaos.Separable
