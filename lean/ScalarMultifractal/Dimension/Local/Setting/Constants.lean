module

public import AnomalousScaling.Prelim.HomogDet.ExcessDecay
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Ext.Readout.Excess
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Dimension.Local.Setting.Iteration

/-! # The constants `k_*`, `ε_*`, `C'`, `C_ch` of the local comparison (Section 5.3)

Source: `sections/05-dimension.tex:95`. The first three are those of the one-step excess decay AZ (5.4),
and `C_ch` is that of the second assertion of AZ Lemma 9.4(a) with the step `k_*` and the ratio
`ϑ = 3^{-1/4}`. All depend on the dimension only; the paper's `C_exc` is `2 C' C_ch`. The two
estimates are stated on the cubes `x + □_r` as Step 1 of the proof of Lemma 5.3 applies them, with
`e(x + □_r; m) = cubeError M m x r (1/32) ω`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- `(3^{-1/4})^n = 3^{-n/4}`. -/
private theorem rpow_quarter_pow (n : ℕ) :
    ((3 : ℝ) ^ (-(1 / 4) : ℝ)) ^ n = (3 : ℝ) ^ (-((n : ℝ) / 4)) := by
  rw [← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  ring

/-- **The constants of (P3)–(P4)**: `k_* ≥ 4`, `ε_* ∈ (0,1]`, `C' ≥ 1` and `C_ch ≥ 1`, depending only
on `d`, such that:

* (AZ (5.4), zero forcing) if `u ∈ H¹(x + □_r)` solves `-∇·a_m∇u = 0`, `r ≤ m`, and
  `e(x + □_r; m) ≤ ε_*`, then `E(u, x + □_{r-k_*}) ≤ 3^{-k_*/4} E(u, x + □_r) + C' e(x + □_r; m) |∇ℓ|`
  with `∇ℓ = ∇ℓ(u, x + □_r)`;
* (AZ Lemma 9.4(a), second assertion, with (e.dm.pyth)) if
  `E(F, x + □_{r-k_*}) ≤ 3^{-k_*/4} E(F, x + □_r) + η |∇ℓ_r|` for `l + k_* ≤ r ≤ l + b` and
  `C_ch b η ≤ 1`, then `|∇ℓ_r| + M(x + □_r; F) ≤ C_ch M(x + □_{l+b}; F)` for `l ≤ r ≤ l + b` and
  `E(F, x + □_l) ≤ C_ch (3^{-b/4} + η) M(x + □_{l+b}; F)`.

With `η = C' ε₂` the smallness is implied by `C_exc b ε₂ ≤ 1`, `C_exc = 2 C' C_ch`. -/
theorem exists_localComparison_constants (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε C' Cch : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ C' ∧ 1 ≤ Cch ∧
      (∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) {r m : ℤ}, r ≤ m →
        ∀ u : H1Function (cube x r),
          IsDivFormWeakSolutionOn (coeffField M.nu m ω).toFun (cube x r) u 0 →
        ∀ (a : ℝ) (ξ : Vec d), IsAffineMinimizer (cube x r) u.toFun a ξ →
          cubeError M m x r (1 / 32) ω ≤ ε →
          affineExcessScaled (r - k) (cube x (r - k)) u.toFun ≤
            (3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcessScaled r (cube x r) u.toFun +
              C' * cubeError M m x r (1 / 32) ω * vecNorm ξ) ∧
      ∀ (x : Vec d) (l : ℤ) (b : ℕ) (F : Vec d → ℝ),
        MemLp F 2 (volume.restrict (cube x (l + b))) →
        ∀ (c : ℤ → ℝ) (ξ : ℤ → Vec d),
        (∀ r ∈ Finset.Icc l (l + b), IsAffineMinimizer (cube x r) F (c r) (ξ r)) →
        ∀ η : ℝ, 0 ≤ η → Cch * (b * η) ≤ 1 →
        (∀ r ∈ Finset.Icc (l + k) (l + b), affineExcessScaled (r - k) (cube x (r - k)) F ≤
          (3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcessScaled r (cube x r) F + η * vecNorm (ξ r)) →
        (∀ r ∈ Finset.Icc l (l + b), vecNorm (ξ r) + cubeOscillation (cube x r) r F ≤
            Cch * cubeOscillation (cube x (l + b)) (l + b) F) ∧
          affineExcessScaled l (cube x l) F ≤ Cch * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + η) *
            cubeOscillation (cube x (l + b)) (l + b) F := by
  obtain ⟨k, ε, C', hk, hε, hC', H⟩ := Readout.exists_pathError_excess_oneStep d
  obtain ⟨Cch, hCch, Hch⟩ := exists_cube_chain_bound d k (by lia) ((3 : ℝ) ^ (-(1 / 4) : ℝ))
    (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  simp only [rpow_quarter_pow] at Hch
  refine ⟨k, ε, C', Cch, hk, hε, hC', hCch, ?_, Hch⟩
  intro M ω x r m hrm u hu a ξ hmin he
  have h := H M ∅ (one_mem _) ω x hrm
  simp only [pathError_eq_cubeError M ∅ ω x hrm] at h
  rw [pathCentre_empty, compare_rotCube_one, compare_rotCube_one] at h
  have h0 : sizeDelta (sigmaBar M) r (cube x r) (0 : Vec d → Vec d) = 0 := by
    have hs := Prelim.sizeDelta_smul (sigmaBar M) r (cube x r) 0 (0 : Vec d → Vec d)
    rwa [abs_zero, ENNReal.ofReal_zero, zero_mul, zero_smul] at hs
  have hE (i : ℤ) (v : Vec d → ℝ) : 0 ≤ affineExcessScaled i (cube x i) v :=
    mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
  have he0 : 0 ≤ cubeError M m x r (1 / 32) ω := homogErrorS_nonneg (by norm_num) ..
  have h1 := h 0 (MemLp.zero') u hu a ξ hmin he
  rw [h0, add_zero, TwoLevel.chainA_affineExcess_cube, TwoLevel.chainA_affineExcess_cube,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hE _ _))
      (mul_nonneg (by linarith) (mul_nonneg he0 (slopeMagnitude_nonneg _))),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by positivity) (hE _ _))
      (mul_nonneg (by linarith) (mul_nonneg he0 (slopeMagnitude_nonneg _)))), ← mul_assoc,
    slopeMagnitude, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)] at h1
  exact h1

end ScalarMultifractal.Dimension.Local
