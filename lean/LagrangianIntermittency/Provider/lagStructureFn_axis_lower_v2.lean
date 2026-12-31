module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn

import LagrangianIntermittency.Frozen.lagStructureFn_axis_lower
import LagrangianIntermittency.Ext.Axis.Rotation
import LagrangianIntermittency.Ext.Axis.Midpoint

/-! Proof of `LagrangianIntermittency.lagStructureFn_axis_lower_v2`.

A coordinate sign change isolates a maximal coordinate of the fixed slope. The midpoint
comparison then transfers the axis lower bound with the factor `d^(-p/2)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

private theorem axis_exists_large_coord {d : ℕ} (hd : 2 ≤ d) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) :
    ∃ i : Fin d, 1 / Real.sqrt (d : ℝ) ≤ |ξ i| := by
  have : NeZero d := ⟨by omega⟩
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |ξ j|) Finset.univ_nonempty
  have hsum : ∑ j : Fin d, (ξ j) ^ 2 = 1 := by
    have h := Book.Ch02.vecNorm_sq_eq_vecNormSq ξ
    rw [hξ, one_pow] at h
    simpa only [vecNormSq, vecDot, pow_two] using h.symm
  have hle : (1 : ℝ) ≤ (d : ℝ) * (|ξ i| ^ 2) := calc
    1 = ∑ j : Fin d, (ξ j) ^ 2 := hsum.symm
    _ ≤ ∑ _j : Fin d, (|ξ i| ^ 2) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← sq_abs (ξ j)]
      exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (hi j hj)
    _ = _ := by simp
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨i, (div_le_iff₀ (Real.sqrt_pos.2 hdpos)).2 ?_⟩
  apply (sq_le_sq₀ zero_le_one (by positivity)).1
  rw [one_pow, mul_pow, Real.sq_sqrt hdpos.le, mul_comm]
  exact hle

private theorem axis_reflection {d : ℕ} (ξ : Vec d) (i : Fin d) :
    ∃ R : Mat d, IsSignedPermutationMatrix R ∧
      ξ i • (Pi.single i 1 : Vec d) =
        (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • matVecMul R.transpose ξ := by
  let ε (j : Fin d) : ℝ := if j = i then 1 else -1
  refine ⟨Matrix.diagonal ε, ⟨Equiv.refl _, ε, fun j ↦ ?_, fun j k ↦ ?_⟩, ?_⟩
  · by_cases h : j = i <;> simp [ε, h]
  · by_cases h : j = k <;> simp [h]
  · ext j
    rw [Matrix.diagonal_transpose]
    change ξ i * (Pi.single i 1 : Vec d) j =
      (1 / 2 : ℝ) * ξ j + (1 / 2 : ℝ) * Matrix.mulVec (Matrix.diagonal ε) ξ j
    rw [Matrix.mulVec_diagonal]
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same, mul_one, ε, ite_eq_left rfl]
      ring
    · simp only [Pi.single_eq_of_ne h, mul_zero, ε, ite_eq_right h]
      ring

/-- Corollary 3.3(b) (`01-statements.tex:141–146`): fixed slopes, lower bounds. For every unit vector `ξ`,
`m ≥ n + 2` with `ϱ_{n+2} ≤ R` and `p ∈ [2, p♯]`, `c^p e^{A_d(p)H − E_p} ≤ 3^{−np} S^L_p(m,n;ξ)` and
`c^p e^{A_d(p)H − E_p} ≤ 3^{−np} D^L_p(m,n;ξ)`. -/
theorem lagStructureFn_axis_lower_v2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ := by
  obtain ⟨csharp, c, C, hsharp, hsharp1, hc, hc1, hC, hbound⟩ :=
    lagStructureFn_axis_lower d hd cstar hcstar κ hκ
  have hsqrt : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := zero_lt_one.trans_le hsqrt
  refine ⟨csharp, c / Real.sqrt (d : ℝ), C, hsharp, hsharp1, div_pos hc hsqrt_pos,
    (div_le_one hsqrt_pos).2 (hc1.trans hsqrt), hC, fun R ↦ ?_⟩
  obtain ⟨γR, hγR, hγR32, hbound⟩ := hbound R
  refine ⟨γR, hγR, hγR32, fun γ hγ hγle M hM hRot ξ hξ n m hnm hR p hp hpmax ↦ ?_⟩
  intro H Ep s
  obtain ⟨i, hi⟩ := axis_exists_large_coord hd ξ hξ
  obtain ⟨Q, hQ, hmid⟩ := axis_reflection ξ i
  have hrot := axis_lagMoments_signedPermutation M hd hγ hcstar hM hRot hnm
    (by linarith : 1 ≤ p) hQ ξ hξ
  have hS := axis_lagStructureFn_midpoint M hd hγ hM hcstar.1 hp hmid (m := m) (n := n)
  have hD := axis_lagDissipationFn_midpoint M hd hγ hM hcstar.1 hp hmid (m := m) (n := n)
  have half (x : ℝ≥0∞) : (1 / 2) * (x + x) = x := by
    rw [mul_add, ← add_mul, ENNReal.add_halves, one_mul]
  rw [hrot.1, half] at hS
  rw [hrot.2, half] at hD
  have hlow := hbound γ hγ hγle M hM hRot i (Pi.single i 1) (by simp) n m hnm hR p hp hpmax
  let A := Real.exp (growthExponent d p * H - Ep)
  have hp0 : 0 ≤ p := by linarith
  have hscale : ENNReal.ofReal ((c / Real.sqrt (d : ℝ)) ^ p * A) ≤
      ENNReal.ofReal (|ξ i| ^ p) * ENNReal.ofReal (c ^ p * A) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), div_eq_mul_inv,
      Real.mul_rpow hc.le (inv_nonneg.2 hsqrt_pos.le)]
    apply ENNReal.ofReal_le_ofReal
    have hpow := Real.rpow_le_rpow (by positivity) (show (Real.sqrt (d : ℝ))⁻¹ ≤ |ξ i| by
      simpa only [one_div] using hi) hp0
    rw [mul_comm (c ^ p), mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  refine ⟨hscale.trans ?_, hscale.trans ?_⟩
  · exact (mul_le_mul_right hlow.1 _).trans (by rw [mul_left_comm]; exact mul_le_mul_right hS s)
  · exact (mul_le_mul_right hlow.2 _).trans (by rw [mul_left_comm]; exact mul_le_mul_right hD s)

end

end LagrangianIntermittency.Provider
