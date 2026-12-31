module

public import LagrangianIntermittency.Peclet.Stream.Defs
public import AnomalousScaling.Root.Defs.Shell
import LagrangianIntermittency.Peclet.Stream.Lip
import LagrangianIntermittency.Peclet.Stream.Real
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Dimension.Kernel

/-!
# The Hölder seminorm of one shell on `z + □_{l+1}` (`05:29-31`)

Deterministic half of Lemma 5.2: for one shell `j`, the scaled seminorm
`ν⁻¹ 3^{γ l/2} [j]_{C^{0,γ/2}(z + □_{l+1})}` is at most `c a 3^{-(γ/2)|k - l|}` times the size
`𝔰_k(z + □_{l+1})` of the shell (`AnomalousScaling.Root.shellSize`), where `a ≥ ν⁻¹ 3^{γ l}`
(`a = (γ/c*)^{1/2}` when `ϱ_l ≥ 1`). This replaces the rescaling `x ↦ z + 3^l x` of the paper
by working at scale `l` directly.
-/

public section

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.L2Operator

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem listream_norm_sub_le (A B : Mat d) :
    matrixOperatorNorm (A - B) ≤ matrixOperatorNorm A + matrixOperatorNorm B := by
  rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm,
    matrixOperatorNorm_eq_l2_opNorm]
  exact norm_sub_le _ _

private theorem listream_weight_parts (k : ℤ) (j : ShellField d) (w : Vec d) :
    matrixOperatorNorm (j w) ≤ shellWeight k j w ∧
      (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (ShellField.deriv j w) ≤ shellWeight k j w := by
  have h1 : 0 ≤ (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (ShellField.deriv j w) :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (ShellField.matrixDerivativeNorm_nonneg _)
  have h2 : 0 ≤ (3 : ℝ) ^ (2 * k) *
      ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j w) :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (ShellField.matrixSecondDerivativeNorm_nonneg _)
  have h0 := matrixOperatorNorm_nonneg (j w)
  unfold shellWeight
  constructor <;> linarith

/-- The shell weight at a point of `S` is at most `3^{γ k}` times the size of the shell on `S`. -/
private theorem listream_weight_le (γ : ℝ) (k : ℤ) (S : Set (Vec d)) (j : ShellField d) {w : Vec d}
    (hw : w ∈ S) (hs : shellSize γ k S j ≠ ⊤) :
    shellWeight k j w ≤ (3 : ℝ) ^ (γ * k) * (shellSize γ k S j).toReal := by
  have h : ENNReal.ofReal ((3 : ℝ) ^ (-(γ * k))) * ENNReal.ofReal (shellWeight k j w) ≤
      shellSize γ k S j :=
    mul_le_mul_right (le_iSup₂_of_le (f := fun y (_ : y ∈ S) ↦ ENNReal.ofReal (shellWeight k j y))
      w hw le_rfl) _
  have hnn : 0 ≤ shellWeight k j w := (matrixOperatorNorm_nonneg _).trans
    (listream_weight_parts k j w).1
  have h' := ENNReal.toReal_mono hs h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _),
    ENNReal.toReal_ofReal hnn] at h'
  have e : (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-(γ * k)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  calc shellWeight k j w = (3 : ℝ) ^ (γ * k) * ((3 : ℝ) ^ (-(γ * k)) * shellWeight k j w) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg (by norm_num) _)

/-- **One shell** (`05:29-31`, with `a ≥ ν⁻¹ 3^{γ l}`): the scaled Hölder seminorm of a shell on
`z + □_{l+1}` is at most `3 d² √d a 3^{-(γ/2)|k - l|}` times its size `𝔰_k` on that cube. -/
theorem listream_shell_holder [NeZero d] {γ ν a : ℝ} {l : ℤ} (k : ℤ) (hγ : 0 < γ)
    (hγ4 : γ ≤ 1 / 4) (hν : 0 < ν) (ha : ν⁻¹ * (3 : ℝ) ^ (γ * l) ≤ a) (j : ShellField d)
    (z : Vec d) :
    ENNReal.ofReal (ν⁻¹ * (3 : ℝ) ^ (γ * l / 2)) *
        holderSeminorm (γ / 2) (cube z (l + 1)) (fun x ↦ j x) ≤
      ENNReal.ofReal (3 * (d : ℝ) ^ 2 * Real.sqrt d * a *
        (3 : ℝ) ^ (-(γ / 2) * ((|k - l| : ℤ) : ℝ))) * shellSize γ k (cube z (l + 1)) j := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
  have hsD : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hD
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hE : 0 < (3 : ℝ) ^ (-(γ / 2) * ((|k - l| : ℤ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hc0 : 0 ≤ 3 * (d : ℝ) ^ 2 * Real.sqrt d * a *
      (3 : ℝ) ^ (-(γ / 2) * ((|k - l| : ℤ) : ℝ)) := by positivity
  set S := cube z (l + 1) with hSdef
  have hS : Convex ℝ S := by
    have h : S = Metric.ball z ((3 : ℝ) ^ (l + 1) / 2) := by
      ext y; rw [Metric.mem_ball, dist_eq_norm, hSdef, mem_cube_iff_norm_sub_lt]
    rw [h]; exact convex_ball _ _
  by_cases hsz : shellSize γ k S j = ⊤
  · rw [hsz, ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  set s := (shellSize γ k S j).toReal with hsdef
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  set W := (3 : ℝ) ^ (γ * k) * s with hW
  have hWw : ∀ w ∈ S, matrixOperatorNorm (j w) ≤ W ∧
      ShellField.matrixDerivativeNorm (ShellField.deriv j w) ≤ (3 : ℝ) ^ (-(k : ℝ)) * W := by
    intro w hw
    have h1 := (listream_weight_parts k j w).1.trans (listream_weight_le γ k S j hw hsz)
    have h2 := (listream_weight_parts k j w).2.trans (listream_weight_le γ k S j hw hsz)
    refine ⟨h1, ?_⟩
    have e : (3 : ℝ) ^ (-(k : ℝ)) = ((3 : ℝ) ^ k)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_intCast]
    rw [e, ← div_eq_inv_mul, le_div_iff₀ (zpow_pos (by norm_num) k), mul_comm]
    exact h2
  have hK0 : 0 ≤ ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) := by positivity
  simp only [holderSeminorm, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ ?_
  rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_toReal hsz, ← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  set Δ := matrixOperatorNorm (j x - j y) with hΔ
  set t := vecNorm (x - y) with ht
  have hΔ0 : 0 ≤ Δ := matrixOperatorNorm_nonneg _
  rcases (vecNorm_nonneg (x - y)).eq_or_lt with h0 | htpos
  · rw [← ht] at h0
    rw [← h0, Real.zero_rpow (by positivity), div_zero, mul_zero]
    positivity
  have hA : Δ ≤ 2 * W := by
    have := listream_norm_sub_le (j x) (j y)
    linarith [(hWw x hx).1, (hWw y hy).1]
  have hB : Δ ≤ (d : ℝ) ^ 2 * (3 : ℝ) ^ (-(k : ℝ)) * W * t := by
    have := listream_shell_lip j hS (fun w hw ↦ (hWw w hw).2) hx hy
    linarith
  have hcast : (((|k - l| : ℤ)) : ℝ) = |(k : ℝ) - l| := by push_cast; rfl
  rcases le_total k l with hkl | hkl
  · have h := listream_core_small hγ hγ4 hν ha hD hs0 hΔ0 htpos hA hB
    have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
    rw [hcast, abs_of_nonpos (by linarith)]
    refine h.trans ?_
    rw [neg_sub]
    have : (2 : ℝ) ≤ 3 * Real.sqrt d := by linarith
    have hE' := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (-(γ / 2) * ((l : ℝ) - k))
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ (d : ℝ) ^ 2 * a * (3 : ℝ) ^ (-(γ / 2) * ((l : ℝ) - k)) * s by positivity)
    nlinarith [this]
  · have hkl' : (l : ℝ) ≤ k := by exact_mod_cast hkl
    have htr : t ≤ Real.sqrt d * (3 : ℝ) ^ ((l : ℝ) + 1) := by
      have hxz := mem_cube_iff_norm_sub_lt.1 hx
      have hyz := mem_cube_iff_norm_sub_lt.1 hy
      have hxy : ‖x - y‖ ≤ (3 : ℝ) ^ (l + 1) := by
        have := norm_sub_le_norm_sub_add_norm_sub x z y
        rw [norm_sub_rev z y] at this
        linarith
      have := (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm (x - y)).trans
        (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg d))
      rwa [show ((l : ℝ) + 1) = ((l + 1 : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
    have h := listream_core_large hγ hγ4 hν ha hD hs0 htpos hkl htr hB
    rw [hcast, abs_of_nonneg (by linarith)]
    exact h

end LagrangianIntermittency
