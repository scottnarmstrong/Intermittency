module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.cubeError
import LagrangianIntermittency.Frozen.cubeError_eighth_moment_le
import LagrangianIntermittency.Cubes.Oscillation.Holder
import LagrangianIntermittency.Cubes.Oscillation.Arith
import IntermittentField.Dissipation.Moments.Osc.Averages
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The moments of the homogenization error `ℰ(P)` (Theorem 3.9, (e.sim.err), `04-similarity.tex:23`)

For `r γ ≤ min{c₄, C₄⁻²}` Lemma 4.1(d) gives `E[(1 + ℰ(P))^r] ≤ 2^r`, for every cube `P` of scale at most `m`,
and so for cubes chosen from a finite family independently of the shells.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The error `ℰ_{1/8}` of a cube of scale `k ≤ m` is measurable in the shells. -/
theorem limomA_measurable_cubeError (M : ABKModel d) (m : ℤ) (z : Vec d) (k : ℤ) :
    Measurable fun ω ↦ cubeError M m z k (1 / 8) ω := by
  have := neZero_of_model M
  exact Root.measurable_rootAdjustedError M.nu_pos (R := 1) (one_mem _) z k m (by norm_num)
    (Annealed.sigmaBar M k).2

/-- (e.sim.err) for one cube: `E[(1 + ℰ(P))^r] ≤ 2^r` if `r γ ≤ c₄` and `C₄² r γ ≤ 1`. -/
theorem limomA_err (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c₄ C₄ : ℝ, 0 < c₄ ∧ 1 ≤ C₄ ∧ ∀ γ : ℝ, 0 < γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (m : ℤ) (z : Vec d) (k : ℤ), k ≤ m → ∀ r : ℝ, 1 ≤ r →
    r * γ ≤ c₄ → C₄ ^ 2 * (r * γ) ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m z k (1 / 8) ω) ^ r) ∂M.P.toMeasure ≤
        ENNReal.ofReal (2 ^ r) := by
  obtain ⟨C, c, hC, hc, -, h⟩ := cubeError_eighth_moment_le d hd cstar hcstar
  refine ⟨c, C, hc, hC, fun γ hγ M hM hRot m z k hk r hr hrc hrC ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hγr : γ ≤ r * γ := by nlinarith
  obtain ⟨-, hE⟩ := h γ hγ (hγr.trans hrc) M hM hRot m z k hk r hr (by rw [le_div_iff₀ hγ]; exact hrc)
  have hCs : C * Real.sqrt (r * γ) ≤ 1 := by
    have : (C * Real.sqrt (r * γ)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hrC
    nlinarith [Real.sqrt_nonneg (r * γ), mul_nonneg (by linarith : 0 ≤ C) (Real.sqrt_nonneg (r * γ))]
  have hmeas := limomA_measurable_cubeError M m z k
  have := neZero_of_model M
  have h0 : ∀ ω, 0 ≤ cubeError M m z k (1 / 8) ω := fun ω ↦ homogErrorS_nonneg (by norm_num) ..
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hadd := eLpNorm_add_le (μ := M.P.toMeasure) (p := ENNReal.ofReal r)
    (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ cubeError M m z k (1 / 8) ω) hr1
  have hc1 : eLpNorm (fun _ : ℤ → ShellField d ↦ (1 : ℝ)) (ENNReal.ofReal r) M.P.toMeasure = 1 := by
    rw [eLpNorm_const _ (by simpa using by linarith) (IsProbabilityMeasure.ne_zero _)]
    simp
  have h2 : eLpNorm (fun ω ↦ 1 + cubeError M m z k (1 / 8) ω) (ENNReal.ofReal r) M.P.toMeasure ≤
      ENNReal.ofReal 2 := by
    have := hadd.trans (add_le_add le_rfl (hE.trans (ENNReal.ofReal_le_ofReal hCs)))
    rw [hc1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one, one_add_one_eq_two]
      at this
    exact this
  have := liosc_eLpNorm_eq M.P.toMeasure hr0 (f := fun ω ↦ 1 + cubeError M m z k (1 / 8) ω)
    (measurable_const.add hmeas) fun ω ↦ by linarith [h0 ω]
  rw [this] at h2
  exact liosc_pow_of_root hr0 (by norm_num) h2

/-- A bound `K` for the shell integral of each cell of a nonempty finite family passes to the cell average. -/
theorem limomA_lintegral_cellAvg_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Set (Fin d → ℤ)) [Fintype I] [Nonempty I] (f : I → Ω → ℝ)
    (hf : ∀ y, Measurable (f y)) (hf₀ : ∀ y ω, 0 ≤ f y ω) {K : ℝ≥0∞}
    (hK : ∀ y, ∫⁻ ω, ENNReal.ofReal (f y ω) ∂μ ≤ K) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂μ) ≤ K := by
  rw [osc_lintegral_cellAvg μ I f hf hf₀]
  refine (mul_le_mul_right (Finset.sum_le_sum fun y _ ↦ hK y) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [Nat.card_eq_fintype_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hN.ne', ENNReal.ofReal_one, one_mul]

end LagrangianIntermittency
