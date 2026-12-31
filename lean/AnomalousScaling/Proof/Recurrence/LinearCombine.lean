module

public import AnomalousScaling.Proof.Recurrence.MajorantS

/-! # Putting the two estimates for the linear term together -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

/-- The factor from the mean slope absorbs the lagged deviation when (γh^9 ≤ 1). -/
theorem recurrence_linear_constant {d p γ h B A K j : ℝ}
    (hd : 0 ≤ d) (hp : 2 ≤ p) (hγ : 0 ≤ γ) (_hh : 0 ≤ h) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hj : 0 ≤ j) (hsmall : γ * h ^ 9 ≤ 1) :
    d * (p - 1) * (K * γ * h ^ 4) * Real.sqrt (B * γ * (j + 1) * h) * Real.sqrt A ≤
      (d * K * Real.sqrt (B * (j + 1)) * Real.sqrt A) * p * γ := by
  have hroot : Real.sqrt (B * γ * (j + 1) * h) = Real.sqrt (B * (j + 1)) * Real.sqrt (γ * h) := by
    rw [show B * γ * (j + 1) * h = (B * (j + 1)) * (γ * h) by ring, Real.sqrt_mul (by positivity)]
  have he : h ^ 4 * Real.sqrt (γ * h) = Real.sqrt (γ * h ^ 9) := by
    rw [← Real.sqrt_sq (show 0 ≤ h ^ 4 by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  have hcoef : 0 ≤ d * K * Real.sqrt (B * (j + 1)) * Real.sqrt A * γ := by positivity
  rw [hroot]
  calc
    _ = (d * K * Real.sqrt (B * (j + 1)) * Real.sqrt A * γ) *
        ((p - 1) * (h ^ 4 * Real.sqrt (γ * h))) := by ring
    _ ≤ (d * K * Real.sqrt (B * (j + 1)) * Real.sqrt A * γ) * p := by
      rw [he]
      have hp1 : 0 ≤ p - 1 := by linarith
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right hp1 (Real.sqrt_le_one.mpr hsmall)).trans (by linarith)) hcoef
    _ = _ := by ring

/-- Add the decoupling estimate to the estimate for the mean-slope pairing. -/
theorem recurrence_linear_combine {d : ℕ} {n L' L m : ℤ} (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (Φ : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Mat d)
    (K : pairIndex d n L' L m → Mat d) {x err₁ err₂ : ℝ}
    (hcent : Integrable (fun ω ↦ pairCellAvg (fun i y ↦
      matInner (Φ i y ω) (coarseSlope M hs i ω - K i))) M.P.toMeasure)
    (hmean : Integrable (fun ω ↦ pairCellAvg (fun i y ↦ matInner (Φ i y ω) (K i))) M.P.toMeasure)
    (herr₁ : |∫ ω, pairCellAvg (fun i y ↦
      matInner (Φ i y ω) (coarseSlope M hs i ω - K i)) ∂M.P.toMeasure| ≤ err₁)
    (herr₂ : |(∫ ω, pairCellAvg (fun i y ↦ matInner (Φ i y ω) (K i)) ∂M.P.toMeasure) - x| ≤ err₂) :
    |(∫ ω, pairCellAvg (fun i y ↦ matInner (Φ i y ω) (coarseSlope M hs i ω)) ∂M.P.toMeasure) - x| ≤
      err₁ + err₂ := by
  classical
  let ι := (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L m)
  have he (ω : ℤ → ShellField d) :
      pairCellAvg (fun i y ↦ matInner (Φ i y ω) (coarseSlope M hs i ω)) =
        pairCellAvg (fun i y ↦ matInner (Φ i y ω) (coarseSlope M hs i ω - K i)) +
          pairCellAvg (fun i y ↦ matInner (Φ i y ω) (K i)) := by
    have hh (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
        matInner (Φ i y ω) (coarseSlope M hs i ω) =
          matInner (Φ i y ω) (coarseSlope M hs i ω - K i) + matInner (Φ i y ω) (K i) := by
      simp only [matInner, Matrix.mul_sub, Matrix.trace_sub, sub_add_cancel]
    simp only [pairCellAvg_eq_sum, ← add_div, ← Finset.sum_add_distrib, hh]
  simp_rw [he]
  rw [integral_add hcent hmean, add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add herr₁ herr₂)

end AnomalousScaling.Proof
