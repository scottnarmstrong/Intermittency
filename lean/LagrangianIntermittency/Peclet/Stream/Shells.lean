module

public import LagrangianIntermittency.Peclet.Stream.Defs
public import AnomalousScaling.Root.Defs.Shell
import LagrangianIntermittency.Peclet.Stream.Holder
import LagrangianIntermittency.Peclet.Stream.Series
import AnomalousScaling.Root.CountA.Cover

/-!
# Pathwise and moment bounds for the shells of the stream (`05:27-37`)

* `listream_theta_le`: `θ_z ≤ ∑_{k ≤ m} c_k 𝔰_k(z + □_{l+1})` pathwise, with
  `c_k = 3 d² √d a 3^{-(γ/2)|k-l|}`;
* `listream_shell_moment_le`: `‖𝔰_k(z + □_{l+1})‖_{L^q} ≤ C_s (√q + κ √(1+|k-l|))`, from
  `AnomalousScaling.Root.eLpNorm_shellSize_le` (the Gaussian tail with a union bound over the
  `3^{d (l+1-k)_+}` cubes of scale `k` covering `z + □_{l+1}`).
-/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `θ_z` is at most the sum over the shells of their sizes on `z + □_{l+1}`. -/
theorem listream_theta_le [NeZero d] (M : ABKModel d) {a : ℝ} {l : ℤ} (hγ4 : M.gamma ≤ 1 / 4)
    (ha : M.nu⁻¹ * (3 : ℝ) ^ (M.gamma * l) ≤ a) (m : ℤ) (z : Vec d) (ω : ℤ → ShellField d) :
    streamTheta M l m z ω ≤ ∑' r : ℕ, ENNReal.ofReal (3 * (d : ℝ) ^ 2 * Real.sqrt d * a *
      (3 : ℝ) ^ (-(M.gamma / 2) * (((m - r - l).natAbs : ℕ) : ℝ))) *
        shellSize M.gamma (m - r) (cube z (l + 1)) (ω (m - r)) := by
  unfold streamTheta
  refine (mul_le_mul_right (listream_holder_coeffField_le _ _ _ _ _) _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r ↦ ?_
  have h := listream_shell_holder (l := l) (m - r) M.shellPrefix.gamma_pos hγ4 M.nu_pos ha (ω (m - r)) z
  convert h using 4
  rw [← Int.natCast_natAbs]
  simp

/-- The logarithm of the covering number `3^{d (l+1-k)_+}` grows like `1 + |k - l|`: this is the
constant `κ` in `√log(1+n) ≤ κ √(1+|k-l|)`. -/
@[expose] noncomputable def listreamKappa (d : ℕ) : ℝ :=
  Real.sqrt (2 * (Real.log 2 + d * Real.log 3))

private theorem listream_sqrt_log_le (d : ℕ) (l k : ℤ) :
    Real.sqrt (Real.log (1 + (3 : ℝ) ^ (d * (l + 1 - k).toNat))) ≤
      listreamKappa d * Real.sqrt (1 + (k - l).natAbs) := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set p := (l + 1 - k).toNat with hp
  have hpj : (p : ℝ) ≤ (k - l).natAbs + 1 := by exact_mod_cast (by omega : p ≤ (k - l).natAbs + 1)
  set j : ℝ := ((k - l).natAbs : ℝ) with hj
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have hn : (1 : ℝ) ≤ (3 : ℝ) ^ (d * p) := one_le_pow₀ (by norm_num)
  rw [listreamKappa, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc Real.log (1 + (3 : ℝ) ^ (d * p)) ≤ Real.log (2 * (3 : ℝ) ^ (d * p)) := by
        refine Real.log_le_log (by positivity) ?_
        linarith
    _ = Real.log 2 + (d * p) * Real.log 3 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 2 * (Real.log 2 + d * Real.log 3) * (1 + j) := by
        have h1 : (d : ℝ) * p * Real.log 3 ≤ d * (j + 1) * Real.log 3 := by gcongr
        nlinarith [mul_nonneg hl2 hj0, mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hl3) hj0]

/-- `‖𝔰_k(z + □_{l+1})‖_{L^q} ≤ C_s (√q + κ √(1+|k-l|))`, uniformly in the model. -/
theorem listream_shell_moment_le (d : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (M : ABKModel d) (l k : ℤ) (z : Vec d) (q : ℝ), 1 ≤ q →
      eLpNorm (fun ω : ℤ → ShellField d ↦ shellSize M.gamma k (cube z (l + 1)) (ω k))
          (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (Cs * (Real.sqrt q + listreamKappa d * Real.sqrt (1 + (k - l).natAbs))) := by
  obtain ⟨Cs, hCs, hs⟩ := eLpNorm_shellSize_le
  refine ⟨Cs, hCs, fun M l k z q hq ↦ ?_⟩
  obtain ⟨ctr, hcover⟩ := exists_countA_cube_cover z (l + 1) k
  refine (hs d M k _ _ ctr hcover q hq).trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add_right (listream_sqrt_log_le d l k) _)
    (zero_le_one.trans hCs)

end LagrangianIntermittency
