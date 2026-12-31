module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.sepChaos
import MatrixChaos.Frozen.matrixIntegral_sepChaos_mul_transpose
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Spatial continuity of the second moment of separable chaos -/

public section

open MeasureTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem continuous_kernel (hk₀ : SatisfiesK1 k₀) (t : ℝ≥0) :
    Continuous (fun z => kernelK k₀ t z 0) := by
  obtain ⟨C, hC⟩ := hk₀.2.1
  apply continuous_iff_continuousAt.mpr
  intro z
  simp only [ContinuousAt, kernelK, sub_zero, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine tendsto_integral_filter_of_norm_le_const
    (.of_forall fun v => (hk₀.1.comp (Real.continuous_exp.smul continuous_const)).aestronglyMeasurable)
    ⟨C, .of_forall fun v => .of_forall fun s => hC (Real.exp s • v)⟩
    (.of_forall fun s => (hk₀.1.comp ((continuous_const (y := Real.exp s)).smul continuous_id)).continuousAt.tendsto)

private theorem trace_cross_moment (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ i, ∑ j, ∫ ω, sepChaos hX β t x ω i j * sepChaos hX β t y ω i j ∂P =
      (d : ℝ) * Real.exp (β ^ 2 * muI σS2 σΩ2 * kernelK k₀ t x y) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hs : symTracelessPart (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
    rw [symTracelessPart, transpose_one, ← two_smul ℝ, smul_smul]
    simp [trace_one, hd']
  have hw : skewPart (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [skewPart]
  have h := (matrixIntegral_sepChaos_mul_transpose hd hS hΩ hne hk₀ hk₀1 hX β t x y 1).2
  simp only [mul_one, trace_one, Fintype.card_fin, div_self hd', one_mul,
    hs, hw, smul_zero, add_zero] at h
  have hmem (z : EuclideanSpace ℝ (Fin d)) := (sepChaos_spec hX β t z).1.1
  calc
    _ = ∑ i, ∫ ω, (sepChaos hX β t x ω * (sepChaos hX β t y ω)ᵀ) i i ∂P := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_apply, transpose_apply]
      exact (integral_finsetSum _ (f := fun j ω => sepChaos hX β t x ω i j *
        sepChaos hX β t y ω i j) (fun j _ => (hmem x i j).integrable_mul (hmem y i j))).symm
    _ = (matrixIntegral P (fun ω => sepChaos hX β t x ω * (sepChaos hX β t y ω)ᵀ)).trace := rfl
    _ = _ := by rw [h, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- At fixed terminal time, the squared entrywise distance has uniformly small total expectation
when the two spatial points are close. -/
theorem sepChaos_small_spatial_moment (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, dist x y < δ →
      (∑ i, ∑ j, ∫ ω, (sepChaos hX β t x ω i j - sepChaos hX β t y ω i j) ^ 2 ∂P) < ε := by
  let a := β ^ 2 * muI σS2 σΩ2
  have hdiag (x : EuclideanSpace ℝ (Fin d)) : kernelK k₀ t x x = t := by
    simp [kernelK, hk₀1]
  have hcont : Continuous fun z => 2 * (d : ℝ) *
      (Real.exp (a * t) - Real.exp (a * kernelK k₀ t z 0)) :=
    continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp ((continuous_kernel hk₀ t).const_mul a)))
  have hevent : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      2 * (d : ℝ) * (Real.exp (a * t) - Real.exp (a * kernelK k₀ t z 0)) < ε := by
    apply hcont.continuousAt.eventually_lt continuousAt_const
    simpa only [hdiag, sub_self, mul_zero] using hε
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have hbound := hδsub (show x - y ∈ Metric.ball 0 δ by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hxy)
  have hmem (z : EuclideanSpace ℝ (Fin d)) := (sepChaos_spec hX β t z).1.1
  have hsquare (i j : Fin d) :
      (∫ ω, (sepChaos hX β t x ω i j - sepChaos hX β t y ω i j) ^ 2 ∂P) =
        (∫ ω, sepChaos hX β t x ω i j * sepChaos hX β t x ω i j ∂P) +
        (∫ ω, sepChaos hX β t y ω i j * sepChaos hX β t y ω i j ∂P) -
        2 * ∫ ω, sepChaos hX β t x ω i j * sepChaos hX β t y ω i j ∂P := by
    let u : Ω → ℝ := fun ω => sepChaos hX β t x ω i j
    let v : Ω → ℝ := fun ω => sepChaos hX β t y ω i j
    have hu : MemLp u 2 P := hmem x i j
    have hv : MemLp v 2 P := hmem y i j
    change (∫ ω, (u ω - v ω) ^ 2 ∂P) = _
    have he (ω : Ω) : (u ω - v ω) ^ 2 = u ω * u ω + v ω * v ω - 2 * (u ω * v ω) := by
      ring
    simp_rw [he]
    have huu : Integrable (fun ω => u ω * u ω) P := hu.integrable_mul hu
    have hvv : Integrable (fun ω => v ω * v ω) P := hv.integrable_mul hv
    have huv : Integrable (fun ω => u ω * v ω) P := hu.integrable_mul hv
    calc
      _ = (∫ ω, u ω * u ω + v ω * v ω ∂P) - ∫ ω, 2 * (u ω * v ω) ∂P :=
        integral_sub (huu.add hvv) (huv.const_mul 2)
      _ = _ := by
        rw [integral_add huu hvv, integral_const_mul]
  simp_rw [hsquare, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [trace_cross_moment hd hS hΩ hne hk₀ hk₀1 hX β t x x,
    trace_cross_moment hd hS hΩ hne hk₀ hk₀1 hX β t y y,
    trace_cross_moment hd hS hΩ hne hk₀ hk₀1 hX β t x y, hdiag x, hdiag y]
  change _ < ε at hbound
  rw [show kernelK k₀ t (x - y) 0 = kernelK k₀ t x y by simp only [kernelK, sub_zero]] at hbound
  change (d : ℝ) * Real.exp (a * t) + (d : ℝ) * Real.exp (a * t) -
    2 * ((d : ℝ) * Real.exp (a * kernelK k₀ t x y)) < ε
  convert hbound using 1
  ring

end MatrixChaos.Separable
