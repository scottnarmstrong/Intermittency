module

public import LagrangianIntermittency.PathMoments.LowerCell.Cell

import LagrangianIntermittency.Frozen.cubeError_eighth_moment_le

/-! # The lower bound, Step 2: the moments of the weight (`sections/09:66-71`, (e.mp.weight))

`W_Q = Ξ (1 + √2 ℰ(Q) + 2 ℰ(Q)²)` has bounded moments of order `p(h−1)/2`, by the Cauchy–Schwarz and
Minkowski inequalities, the moments `5^q` of `Ξ` at `q = p(h−1)` (e.exit.threshold) and Lemma 4.1(d)
at the order `2p(h−1)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- `E[(1 + √2 ℰ + 2 ℰ²)^s] ≤ (1 + √2 C + 2 C²)^s` for `ℰ ≥ 0` with `‖ℰ‖_{L^{2s}} ≤ C`. -/
private theorem ljlowA_lintegral_factor_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Ω → ℝ} (hE : AEMeasurable E P) (hE0 : ∀ ω, 0 ≤ E ω)
    {C s : ℝ} (hC : 0 ≤ C) (hs : 1 ≤ s)
    (h : eLpNorm E (ENNReal.ofReal (2 * s)) P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal ((1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2) ^ s) ∂P ≤
      ENNReal.ofReal ((1 + Real.sqrt 2 * C + 2 * C ^ 2) ^ s) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have h2 := Real.sqrt_nonneg 2
  have hF0 (ω : Ω) : 0 ≤ 1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2 :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg h2 (hE0 ω))) (by positivity)
  have hS : 1 ≤ ENNReal.ofReal s := ENNReal.one_le_ofReal.2 hs
  have hEs : eLpNorm E (ENNReal.ofReal s) P ≤ ENNReal.ofReal C :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans h
  have hsq : eLpNorm (fun ω ↦ E ω ^ 2) (ENNReal.ofReal s) P ≤ ENNReal.ofReal (C ^ 2) := by
    have e : (fun ω ↦ E ω ^ 2) = fun ω ↦ ‖E ω‖ ^ (2 : ℝ) := by
      funext ω
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [e, eLpNorm_norm_rpow E hE.aestronglyMeasurable two_pos, ← ENNReal.ofReal_mul hs0.le, mul_comm s,
      ENNReal.ofReal_pow hC, ← ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow h two_pos.le
  have hnorm : eLpNorm (fun ω ↦ 1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2) (ENNReal.ofReal s) P ≤
      ENNReal.ofReal (1 + Real.sqrt 2 * C + 2 * C ^ 2) := by
    refine (eLpNorm_add_le (f := fun ω ↦ 1 + Real.sqrt 2 * E ω) (g := fun ω ↦ 2 * E ω ^ 2)
      hS).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg h2 hC)) (by positivity),
      ENNReal.ofReal_add zero_le_one (mul_nonneg h2 hC)]
    refine add_le_add ((eLpNorm_add_le (f := fun _ : Ω ↦ (1 : ℝ))
      (g := fun ω ↦ Real.sqrt 2 * E ω) hS).trans (add_le_add ?_ ?_)) ?_
    · rw [eLpNorm_const _ (zero_lt_one.trans_le hS).ne' (IsProbabilityMeasure.ne_zero P)]
      simp
    · rw [show (fun ω ↦ Real.sqrt 2 * E ω) = Real.sqrt 2 • E from rfl, eLpNorm_const_smul,
        Real.enorm_eq_ofReal h2, ENNReal.ofReal_mul h2]
      exact mul_le_mul_right hEs _
    · rw [show (fun ω ↦ 2 * E ω ^ 2) = (2 : ℝ) • fun ω ↦ E ω ^ 2 from rfl, eLpNorm_const_smul,
        Real.enorm_eq_ofReal two_pos.le, ENNReal.ofReal_mul two_pos.le]
      exact mul_le_mul_right hsq _
  have hK : 0 ≤ 1 + Real.sqrt 2 * C + 2 * C ^ 2 :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg h2 hC)) (by positivity)
  have hFm : AEStronglyMeasurable (fun ω ↦ 1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2) P :=
    ((aemeasurable_const.add (hE.const_mul _)).add
      ((hE.pow_const 2).const_mul _)).aestronglyMeasurable
  have hr := ENNReal.rpow_le_rpow hnorm hs0.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top hFm,
    ENNReal.toReal_ofReal hs0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hK hs0.le] at hr
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) hr
  rw [Real.enorm_eq_ofReal (hF0 ω), ENNReal.ofReal_rpow_of_nonneg (hF0 ω) hs0.le]

/-- **(e.mp.weight)** (`sections/09:67-71`): there are `C_W` and `c_loc`, depending on `(d, c_*)`,
such that for `γ ≤ c_loc`, `2phγ ≤ c_loc`, and any `Ξ ≥ 1` with `E Ξ^{p(h−1)} ≤ 5^{p(h−1)}`, the
weight of the cell `y + □_n` satisfies `E W^{p(h−1)/2} ≤ C_W^{p(h−1)/2}`. -/
theorem ljlowA_weight_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ CW cloc : ℝ, 1 ≤ CW ∧ 0 < cloc ∧ cloc ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ cloc →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m n : ℤ, n ≤ m → ∀ y : Fin d → ℤ, ∀ p h : ℝ, 2 ≤ p → 2 ≤ h → 2 * p * h * γ ≤ cloc →
    ∀ Ξ : (ℤ → ShellField d) → ℝ, AEMeasurable Ξ M.P.toMeasure → (∀ ω, 1 ≤ Ξ ω) →
      (∫⁻ ω, ENNReal.ofReal (Ξ ω ^ (p * (h - 1))) ∂M.P.toMeasure) ≤
        ENNReal.ofReal ((5 : ℝ) ^ (p * (h - 1))) →
      AEMeasurable (fun ω ↦ ljlowA_weight M m n y (Ξ ω) ω) M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (ljlowA_weight M m n y (Ξ ω) ω ^ (p * (h - 1) / 2)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (CW ^ (p * (h - 1) / 2)) := by
  obtain ⟨C, c, hC, hc, hc1, hE⟩ := cubeError_eighth_moment_le d hd cstar hcstar
  have h2 := Real.sqrt_nonneg 2
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set K : ℝ := 1 + Real.sqrt 2 * C + 2 * C ^ 2 with hKdef
  have hK1 : 1 ≤ K := by
    have := mul_nonneg h2 hC0
    nlinarith [sq_nonneg C]
  refine ⟨5 * K, c, by linarith, hc, hc1, ?_⟩
  intro γ hγ hγc M hM hRot m n hnm y p h hp hh hphγ Ξ hΞm hΞ1 hΞ
  set r : ℝ := p * (h - 1) / 2 with hr
  have hr1 : 1 ≤ r := by
    have : 2 * 1 ≤ p * (h - 1) := mul_le_mul hp (by linarith) zero_le_one (by linarith)
    rw [hr]
    linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have h2r : p * (h - 1) = 2 * r := by rw [hr]; ring
  have h4γ : 4 * r * γ ≤ c := by
    have : p * (h - 1) ≤ p * h := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right (show 4 * r ≤ 2 * p * h by linarith) hγ.le) hphγ
  obtain ⟨hEm, hEn⟩ := hE γ hγ hγc M hM hRot m (latticePt n y) n hnm (4 * r) (by linarith)
    ((le_div_iff₀ hγ).2 h4γ)
  set E : (ℤ → ShellField d) → ℝ := fun ω ↦ cubeError M m (latticePt n y) n (1 / 8) ω with hEdef
  have hE0 (ω : ℤ → ShellField d) : 0 ≤ E ω := by
    have := neZero_of_model M
    exact homogErrorS_nonneg (by norm_num) ..
  have hEC : eLpNorm E (ENNReal.ofReal (2 * (2 * r))) M.P.toMeasure ≤ ENNReal.ofReal C := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    refine hEn.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC0 ?_))
    exact Real.sqrt_le_one.2 (h4γ.trans hc1)
  have hFm : AEMeasurable (fun ω ↦ 1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2) M.P.toMeasure :=
    (aemeasurable_const.add (hEm.const_mul _)).add ((hEm.pow_const 2).const_mul _)
  refine ⟨hΞm.mul hFm, ?_⟩
  have hΞ0 (ω : ℤ → ShellField d) : 0 ≤ Ξ ω := zero_le_one.trans (hΞ1 ω)
  have hF0 (ω : ℤ → ShellField d) : 0 ≤ 1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2 :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg h2 (hE0 ω))) (by positivity)
  have hhalf (a : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal (a ^ (2 * r)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (a ^ r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha _) (by norm_num),
      ← Real.rpow_mul ha]
    ring_nf
  have hCS := ENNReal.lintegral_mul_norm_pow_le (μ := M.P.toMeasure)
    (f := fun ω ↦ ENNReal.ofReal (Ξ ω ^ (2 * r)))
    (g := fun ω ↦ ENNReal.ofReal ((1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2) ^ (2 * r)))
    (hΞm.pow_const _).ennreal_ofReal (hFm.pow_const _).ennreal_ofReal
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hF := ljlowA_lintegral_factor_le M.P.toMeasure hEm hE0 hC0 (s := 2 * r) (by linarith) hEC
  rw [h2r] at hΞ
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  calc ∫⁻ ω, ENNReal.ofReal (ljlowA_weight M m n y (Ξ ω) ω ^ r) ∂M.P.toMeasure
      = ∫⁻ ω, ENNReal.ofReal (Ξ ω ^ (2 * r)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((1 + Real.sqrt 2 * E ω + 2 * E ω ^ 2) ^ (2 * r)) ^ (1 / 2 : ℝ)
          ∂M.P.toMeasure := by
        refine lintegral_congr fun ω ↦ ?_
        rw [hhalf _ (hΞ0 ω), hhalf _ (hF0 ω), ← ENNReal.ofReal_mul (Real.rpow_nonneg (hΞ0 ω) _),
          ← Real.mul_rpow (hΞ0 ω) (hF0 ω)]
        rfl
    _ ≤ ENNReal.ofReal (5 ^ (2 * r)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (K ^ (2 * r)) ^ (1 / 2 : ℝ) :=
        hCS.trans (mul_le_mul' (ENNReal.rpow_le_rpow hΞ (by norm_num))
          (ENNReal.rpow_le_rpow hF (by norm_num)))
    _ = ENNReal.ofReal ((5 * K) ^ r) := by
        rw [hhalf _ h5, hhalf _ hK0, ← ENNReal.ofReal_mul (Real.rpow_nonneg h5 _),
          ← Real.mul_rpow h5 hK0]

end LagrangianIntermittency.PathMoments
