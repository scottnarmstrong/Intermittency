module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Mean
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Frozen.Defs.meanFactor
import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
import IntermittentField.Inviscid.Limit.Dict
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import ScalarMultifractal.OrderOne.Clock.Residue
import ScalarMultifractal.OrderOne.Inviscid.Transfer
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# One block of the renormalization at `ν = 0`, from the order one

The limit `ν ↓ 0` of (e.pr.normstep) of *The multifractal structure* (`sections/06-pressure.tex:44-52`) at fixed
scales. The mean factors of the two scales have the same limit and the height of one block tends to `γ h log 3`. So
the logarithm of `𝒮⁰_p` grows by at most `γ A_d(p) h log 3 + C p² γ` over one block, from the depth `2 + J₀ h` on: the
error does not grow with the depth.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Growth

open scoped Matrix.Norms.Elementwise in
/-- As `ν ↓ 0`, the mean factors of all scales tend to one positive number. -/
private theorem exists_tendsto_meanFactor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, 0 < b ∧ ∀ s : ℤ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        meanFactor { M with nu := ν.1, nu_pos := ν.2 } s) (comap Subtype.val (𝓝[>] 0)) (𝓝 b) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := exconv_limit_mean d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨b, hb, -, hlim⟩ := H γ hγ hle M hM hrot
  refine ⟨b, by linarith only [(abs_le.1 hb).1], fun s ↦ ?_⟩
  have h0 := hlim s 0 0
  rw [Matrix.one_apply_eq, mul_one] at h0
  refine h0.congr fun ν ↦ ?_
  obtain ⟨hint, hmean⟩ := integral_cubeMatrix_eq_meanFactor { M with nu := ν.1, nu_pos := ν.2 } s
  have hE := congrFun (congrFun ((hmean _).2 rfl) 0) 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hE
  rw [← hE]
  exact ((congrFun (eval_integral (fun i ↦ hint.eval i) 0) 0).trans
    (eval_integral (fun j ↦ (hint.eval 0).eval j) 0)).symm

/-- **One block at `ν = 0`, `p ≥ 1`**, with `h = blockLength κ γ`: from the depth `2 + J₀ h` on,
`log 𝒮⁰_p(N + h) ≤ log 𝒮⁰_p(N) + γ A_d(p) h log 3 + C p² γ`. -/
theorem exists_log_inviscidStructureFn_block_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₀ : ℕ, ∃ c C γ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (N : ℤ) (hN : 2 ≤ N) (hN' : 2 ≤ N + blockLength κ γ), 2 + J₀ * blockLength κ γ ≤ N →
        Real.log (inviscidStructureFn M e' p (N + blockLength κ γ) hN').toReal ≤
          Real.log (inviscidStructureFn M e' p N hN).toReal +
            (growthExponent d p * (γ * blockLength κ γ * Real.log 3) + C * p ^ 2 * γ) := by
  obtain ⟨J₀, c, C, Hstar, γ₁, hc, hC, hHstar, hγ₁, -, HB⟩ :=
    OrderOne.Clock.exists_structureFn_block_step d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, HM⟩ := exists_tendsto_meanFactor d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HL⟩ := OrderOne.Validity.exists_tendsto_log_structureFn d hd cstar hcstar
  refine ⟨J₀, c, C, min γ₁ (min γ₂ γ₃), hc, by linarith only [hC], lt_min hγ₁ (lt_min hγ₂ hγ₃),
    fun γ hγ hle M hM hrot p hp hpc e' he N hN hN' hJ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh, -, HB⟩ := HB γ hγ hle.1
  obtain ⟨b, hb, hmean⟩ := HM γ hγ hle.2.1 M hM hrot
  have hp0 : 0 < p := by linarith only [hp]
  have hS := fun (m : ℤ) (hm : 0 + 2 ≤ m) ↦ HL γ hγ hle.2.2 M hM hrot e' he p hp0 m 0 hm
  simp only [sub_zero] at hS
  have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hh0 : (0 : ℝ) ≤ blockLength κ γ := by linarith only [hh, hHstar]
  have hE0 : 0 ≤ growthExponent d p * (γ * blockLength κ γ * Real.log 3) := by positivity
  have hD0 : 0 ≤ C * p ^ 2 * γ := by positivity
  have hH := (OrderOne.Inviscid.tendsto_height_nu γ cstar
    (show N - 2 ≤ N + blockLength κ γ - 2 by linarith only [hN, hN', (by exact_mod_cast hh0 :
      (0 : ℤ) ≤ blockLength κ γ)])).const_mul (growthExponent d p)
  rw [show γ * (((N + blockLength κ γ : ℤ) : ℝ) - ((N - 2 : ℤ) : ℝ) - 2) = γ * blockLength κ γ by
    push_cast; ring] at hH
  have hlog := fun s ↦ ((hmean s).log hb.ne').const_mul p
  have := ivlim_neBot
  -- the step at small viscosity, in logarithms
  have key := le_of_tendsto_of_tendsto
    (((hS (N + blockLength κ γ) (by omega)).sub (hlog (N + blockLength κ γ))).sub ((hS N (by omega)).sub (hlog N)))
    ((hH.rexp.add_const (C * p ^ 2 * γ)).log (by positivity))
    ((exjmain_eventually_molecular γ cstar (0 + 2) one_pos).mono fun ν hν ↦ by
      obtain ⟨h1, h2, hy, hyy, hb⟩ := (HB { M with nu := ν.1, nu_pos := ν.2 } hM hrot p hp hpc e' he 1
        zero_le_one (by linarith only [hh]) 0 hν).2 N (by omega) (by omega) (by linarith only [hJ])
      have hm1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) h1
      have hm2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) h2
      have hy' := hy.trans_le hyy
      have hl := Real.log_le_log (div_pos hy' hy) (sub_le_iff_le_add'.1 (abs_le.1 hb).2)
      have hx := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hm1 p)).1 hy
      have hx' := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hm2 p)).1 hy'
      rwa [Real.log_div hy'.ne' hy.ne', Real.log_div hx.ne' (Real.rpow_pos_of_pos hm1 p).ne',
        Real.log_div hx'.ne' (Real.rpow_pos_of_pos hm2 p).ne', Real.log_rpow hm1,
        Real.log_rpow hm2] at hl)
  -- `e^a + b ≤ e^{a + b}` for `a, b ≥ 0`
  have hexp : Real.exp (growthExponent d p * (γ * blockLength κ γ * Real.log 3)) + C * p ^ 2 * γ ≤
      Real.exp (growthExponent d p * (γ * blockLength κ γ * Real.log 3) + C * p ^ 2 * γ) := by
    rw [Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (C * p ^ 2 * γ))
      (Real.exp_pos (growthExponent d p * (γ * blockLength κ γ * Real.log 3))).le
    have h2 := le_mul_of_one_le_left hD0 (Real.one_le_exp hE0)
    linarith only [h1, h2]
  have h3 := (Real.log_le_log (by positivity) hexp).trans_eq (Real.log_exp _)
  linarith only [key, h3]

end ScalarMultifractal.Growth
