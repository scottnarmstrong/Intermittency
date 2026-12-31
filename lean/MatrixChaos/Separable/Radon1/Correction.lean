module

public import MatrixChaos.Separable.Radon1.Aligned
public import MatrixChaos.Separable.Radon1.Limit
public import MatrixChaos.Frozen.Defs.euclidNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The aligned correction at the distributional limit -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter TopologicalSpace
open scoped NNReal ENat Topology

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤}

/-- The finite-time band corrections converge along a common sequence to the
aligned pairing with the limiting distribution minus the coarse-scale length. -/
theorem exists_tendsto_radonAligned_correction (hE : IsJointVersion hX β E)
    (hM : IsSepChaosLimit hX β M) (hd : 0 < d)
    (hs : ∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => E t ω x i j))
    (hdet : ∀ t ω x, (E t ω x).det ≠ 0)
    (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (j : ℕ) (hχ : tsupport χ ⊆ RandDist.supportBall d j)
    (s : ℝ) (hsα : β ^ 2 * tensorC σS2 σΩ2 / 2 < s) :
    let Ψ := fun k ω => radonAlignedTest χ (E k ω) hd (hs k ω) (hdet k ω)
    ∃ a : ℕ → ℝ≥0, Tendsto a atTop atTop ∧ ∀ᵐ ω ∂P, ∀ k : ℝ≥0,
      Tendsto (fun n => funPairing (fun x => testMatrix (Ψ k ω) x * (E k ω x)ᵀ)
        (fun x => E (a n) ω x * (E k ω x)⁻¹ - 1)) atTop
        (𝓝 (matPairing (Ψ k ω) (M ω) - ∫ x, χ x * frobNorm (E k ω x))) := by
  obtain ⟨a, ha, h⟩ := exists_tendsto_funPairing_radon hE
    (fun t ω i j => (hs t ω i j).continuous) hM j hsα
  refine ⟨a, ha, ?_⟩
  filter_upwards [h] with ω hω k
  let Ψ := radonAlignedTest χ (E k ω) hd (hs k ω) (hdet k ω)
  have ht := (hω Ψ fun i l => (tsupport_radonAlignedTest_subset _ _ _ _ _ i l).trans hχ).sub
    (tendsto_const_nhds (x := ∫ x, χ x * frobNorm (E k ω x)))
  apply ht.congr
  intro n
  have hc : Continuous (E (a n) ω) :=
    continuous_pi fun i => continuous_pi fun l => (hs (a n) ω i l).continuous
  have hf := funPairing_radonAlignedTest_ratio χ (E k ω) (E (a n) ω) hd
    (hs k ω) (hdet k ω) hc
  change _ - (∫ x, χ x * frobNorm (E k ω x)) = _
  rw [hf, add_sub_cancel_left]

private theorem radon_euclidNorm_mulVec_le {A : Matrix (Fin d) (Fin d) ℝ}
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) : euclidNorm (A *ᵥ e) ≤ frobNorm A := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (frobNorm_nonneg _) ?_
  have hnn : 0 ≤ (A *ᵥ e) ⬝ᵥ (A *ᵥ e) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [euclidNorm, Real.sq_sqrt hnn, frobNorm_sq_eq_sum_entries]
  simp only [dotProduct, ← sq, Matrix.mulVec] at he ⊢
  exact Finset.sum_le_sum fun i _ => by
    simpa only [he, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) e

/-- On the cube where the cutoff equals one, its aligned Frobenius length
dominates the directional length used in the martingale. -/
theorem setIntegral_radonLength_le_aligned (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hB : Continuous B)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hχ : ∀ x, 0 ≤ χ x)
    (hχD : ∀ x ∈ D, χ x = 1) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    IntegrableOn (fun x => euclidNorm (B x *ᵥ e)) D ∧
      Integrable (fun x => χ x * frobNorm (B x)) ∧
      (∫ x in D, euclidNorm (B x *ᵥ e)) ≤ ∫ x, χ x * frobNorm (B x) := by
  have hc : Continuous (fun x => euclidNorm (B x *ᵥ e)) := by
    simp only [euclidNorm, Matrix.mulVec, dotProduct]
    have hentry (i j : Fin d) : Continuous (fun x => B x i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hB)
    fun_prop
  have hfrob : Continuous (fun x => frobNorm (B x)) := by
    have h := (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).comp hB
    simpa only [Function.comp_def, Real.rpow_one] using h
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) hD
  have hf := (χ.continuous.mul hfrob).integrable_of_hasCompactSupport (μ := volume)
    χ.hasCompactSupport.mul_right
  refine ⟨hi, hf, le_trans ?_ (setIntegral_le_integral (s := D) hf
    (.of_forall fun x => mul_nonneg (hχ x) (frobNorm_nonneg _)))⟩
  apply integral_mono_ae hi hf.integrableOn
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  change euclidNorm (B x *ᵥ e) ≤ χ x * frobNorm (B x)
  rw [hχD x hx, one_mul]
  exact radon_euclidNorm_mulVec_le he

end MatrixChaos.Separable
