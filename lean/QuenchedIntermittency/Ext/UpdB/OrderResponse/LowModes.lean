module

public import QuenchedIntermittency.Ext.UpdB.OrderResponse.ModeResponse
public import QuenchedIntermittency.Ext.UpdB.OrderResponse.Frequency
import QuenchedIntermittency.Ext.UpdB.OrderResponse.SquareSum
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The low modes of the one-shell response -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.SubGaussian SpontaneousStochasticity.Cellpair
open scoped ENNReal InnerProductSpace

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- Summing the sub-Gaussian sine coefficients up to the triadic cutoff. -/
theorem qordShellLowModes (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      IsRotationInvariant M →
      ∀ (k : ℤ) (ξ x : Vec d), Book.Ch02.vecNorm ξ = 1 →
      ∀ (Q : TriadicCube d) (v : (ℤ → ShellField d) → H10Function (openCubeSet Q)),
      (∀ ω, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (openCubeSet Q)
        (v ω).toH1Function (fun z ↦ matVecMul (ω k (z + x)) ξ)) →
      ∀ m : ℕ,
      let Y := fun ω ↦ Real.sqrt (∑ i ∈ qordFrequencyBox (3 ^ m),
        ⟪cellpairSineLp Q i, (v ω).toH1Function.toScalarL2⟫_ℝ ^ 2)
      Measurable Y ∧ psi2Norm Y M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) *
          cubeScaleFactor Q *
          Real.sqrt ((3 : ℝ) ^ d * ((m : ℝ) + 1) * ((3 : ℝ) ^ m) ^ (d - 2))) := by
  obtain ⟨C, hC, hmode⟩ := qordShellModeResponse (d := d)
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM hRot k ξ x hξ Q v hv m Y
  let R := cubeScaleFactor Q
  have hR : 0 < R := by
    dsimp only [R]
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    exact mul_pos (by norm_num) (cubeRadius_pos Q)
  let a := C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) * R
  have ha : 0 < a := by dsimp only [a]; positivity
  let S (i : CellpairSineIndex d) : ℝ := ∑ p, (i.val p : ℝ) ^ 2
  have hS (i : CellpairSineIndex d) : 0 < S i := by
    let p : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hp : (0 : ℝ) < i.val p := by exact_mod_cast i.prop p
    exact (sq_pos_of_pos hp).trans_le (Finset.single_le_sum (f := fun q ↦ (i.val q : ℝ) ^ 2)
      (fun q _ ↦ sq_nonneg _) (Finset.mem_univ p))
  let F (i : CellpairSineIndex d) (ω : ℤ → ShellField d) :=
    ⟪cellpairSineLp Q i, (v ω).toH1Function.toScalarL2⟫_ℝ
  have hF := hmode M γ cstar hM hRot k ξ x hξ Q v hv
  have hB (i : CellpairSineIndex d) :
      psi2Norm (F i) M.P.toMeasure ≤ ENNReal.ofReal (a / Real.sqrt (S i)) := by
    refine (hF i).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hπ : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
    have he : Real.sqrt (cellpairDirichletEigenvalue R i.val) = Real.pi * Real.sqrt (S i) / R := by
      change Real.sqrt (Real.pi ^ 2 * S i / R ^ 2) = _
      rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) (hS i).le),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hR.le]
    rw [he, inv_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left ha.le (Real.sqrt_pos.2 (hS i))
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hπ)
  let s := qordFrequencyBox (d := d) (3 ^ m)
  have hσ := qordPsi2Norm_squareSum (μ := M.P.toMeasure) (F := F)
    (a := fun i ↦ a / Real.sqrt (S i)) s
    (fun i _ ↦ (hF i).1) (fun i _ ↦ div_pos ha (Real.sqrt_pos.2 (hS i))) fun i _ ↦ hB i
  refine ⟨Real.continuous_sqrt.measurable.comp
    (Finset.measurable_fun_sum s fun i _ ↦ ((hF i).1).pow_const 2), hσ.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hsquare : (∑ i ∈ s, (a / Real.sqrt (S i)) ^ 2) = a ^ 2 * ∑ i ∈ s, (S i)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [div_pow, Real.sq_sqrt (hS i).le, div_eq_mul_inv]
  rw [hsquare, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (qordFrequencySum hd m)) ha.le

end QuenchedIntermittency
