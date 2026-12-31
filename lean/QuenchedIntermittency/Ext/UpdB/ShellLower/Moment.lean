module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import QuenchedIntermittency.Ext.UpdB.ShellLower.Event
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import QuenchedIntermittency.Separation.Growth.Main.Moment

/-! # The probability of growth and the structure function at fixed depth

Step D7 of Section 12 of *Quenched intermittency* (`sections/13-bshells.tex:284-287`): the change of
measure `P[A] ≥ P̃[A]² / E[(dP̃/dP)²]` and (e.bsD.Sp). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.ShellLower

/-- The Cauchy-Schwarz bound `ν(A)² ≤ (∫ (dν/dμ)² dμ) μ(A)`. -/
theorem sq_measure_le_lintegral_rnDeriv_sq {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [SigmaFinite μ] [SigmaFinite ν] (h : ν ≪ μ) (A : Set Ω) :
    ν A ^ 2 ≤ (∫⁻ x, ν.rnDeriv μ x ^ 2 ∂μ) * μ A := by
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A) Real.HolderConjugate.two_two
    (Measure.measurable_rnDeriv ν μ).aemeasurable (g := 1) aemeasurable_const
  simp only [mul_one, Pi.one_apply, one_pow, setLIntegral_one,
    Measure.setLIntegral_rnDeriv h, ENNReal.rpow_two] at hCS
  refine (pow_le_pow_left' hCS 2).trans ?_
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
  exact mul_le_mul_left (setLIntegral_le_lintegral A _) _

variable {d : ℕ} [NeZero d] {M : ABKModel d} {n : ℤ} {N : ℕ} {T : ℝ}

/-- The growth event has probability at least `exp (-K 3^{dL} (N + 3L + 11) - 2 (N + 10 L))`. -/
theorem prob_growthEvent_ge {K : ℝ} {L : ℕ} {Pt : Measure (ℤ → ShellField d)}
    [IsProbabilityMeasure Pt] (hac : Pt ≪ M.P.toMeasure)
    (hgood : Real.exp (-(N + 10 * L)) ≤ Pt.real (growthEvent M n N T))
    (hcost : ∫⁻ ω, Pt.rnDeriv M.P.toMeasure ω ^ 2 ∂M.P.toMeasure ≤
      ENNReal.ofReal (Real.exp (K * ((3 : ℝ) ^ L) ^ d * (N + 3 * L + 11)))) :
    ENNReal.ofReal (Real.exp (-growthCost d K L N)) ≤ M.P.toMeasure (growthEvent M n N T) := by
  set A := growthEvent M n N T
  have h1 : ENNReal.ofReal (Real.exp (-(N + 10 * L))) ^ 2 ≤
      ENNReal.ofReal (Real.exp (K * ((3 : ℝ) ^ L) ^ d * (N + 3 * L + 11))) * M.P.toMeasure A :=
    ((pow_le_pow_left' ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hgood) 2).trans
      (sq_measure_le_lintegral_rnDeriv_sq hac A)).trans (mul_le_mul_left hcost _)
  have h2 := mul_le_mul_right h1
    (ENNReal.ofReal (Real.exp (-(K * ((3 : ℝ) ^ L) ^ d * (N + 3 * L + 11)))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [growthCost]
  congr 2
  push_cast
  ring

/-- **(e.bsD.Sp)**: the central cell bounds the structure function from below, for every order
`p ≥ 2` and every unit `e'`. -/
theorem structureFn_ge_growth (hd : 2 ≤ d) {cstar γ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {cg K : ℝ} {L NL : ℕ}
    {m : ℤ} (hm : m = n + N) (hN : n + 2 ≤ m) {p : ℝ} (hp : 2 ≤ p) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (hprob : ENNReal.ofReal (Real.exp (-growthCost d K L N)) ≤
      M.P.toMeasure (growthEvent M n N (growthThreshold cg γ L NL N))) :
    ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) * (N - 2))) * (4 * √(d : ℝ)) ^ (-p) *
      Real.exp (p * (cg * L * √γ * (N - NL)) - growthCost d K L N)) ≤
        structureFn M e' p m n hN := by
  subst hm
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hT : 0 ≤ growthThreshold cg γ L NL N := mul_nonneg (by norm_num) (Real.exp_pos _).le
  refine le_trans ?_ ((mul_le_mul_right hprob _).trans
    (Separation.qigrowC_structureFn_ge_centralCell hd hc hM hRot hN hp e' he' hT))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : (4 * √(d : ℝ)) ^ (-p) = (1 / 4) ^ p * (d : ℝ) ^ (-p / 2) := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hd0,
      one_div (4 : ℝ), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    congr 2
    ring
  have h2 : ((n + (N : ℤ) : ℤ) : ℝ) - n - 2 = N - 2 := by push_cast; ring
  rw [h1, h2, growthThreshold, Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
    sub_eq_add_neg _ (growthCost d K L N), Real.exp_add, mul_comm p]
  ring

end QuenchedIntermittency.ShellLower
