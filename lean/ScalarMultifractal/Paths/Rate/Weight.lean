module

public import LagrangianIntermittency.PathMoments.LowerCell.Cell

import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.ShellBand
import IntermittentField.Ext.Local.Tail

/-!
# The tail of the weight of a cell

`sections/12-paths.tex:24-28`. The weight `W_Q = Ξ (1 + √2 ℰ + 2 ℰ²)` of one cell exceeds `C (1+t)^13` with
probability at most `C e^{-θt}`, for every rate `θ`: the exit threshold `Ξ` has an exponential tail and the
homogenization error `ℰ` has the tail of *The intermittent field*, Lemma 11.2(a).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open LagrangianIntermittency LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace ScalarMultifractal.Paths.Rate

/-- **The tail of the weight.** The threshold `γ₀` depends on `(d, c_*)` only. -/
theorem weight_tail (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ θ b : ℝ, 1 ≤ θ → 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ {n m : ℤ}, n ≤ m → ∀ (y : Fin d → ℤ) (Ξ : (ℤ → ShellField d) → ℝ), (∀ ω, 1 ≤ Ξ ω) →
      (∀ s : ℝ, 3 ≤ s → M.P.toMeasure {ω | s < Ξ ω} ≤ ENNReal.ofReal (2 * Real.exp (-(s / b)))) →
      ∀ t : ℝ, 1 ≤ t →
        M.P.toMeasure {ω | C * (1 + t) ^ 13 < ljlowA_weight M m n y (Ξ ω) ω} ≤
          ENNReal.ofReal (C * Real.exp (-(θ * t))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, hγ₀, H⟩ := exlocal_tail_cube d hd hcstar
  refine ⟨γ₀, hγ₀, fun θ b hθ hb ↦ ?_⟩
  obtain ⟨C₀, hC₀, H⟩ := H θ hθ
  set A : ℝ := 3 + θ * b with hA
  have hθb : 0 < θ * b := by positivity
  have hA0 : 0 < A := by positivity
  refine ⟨2 * A * C₀ ^ 2 + C₀ + 2, by positivity, fun γ M hM hRot hγ n m hnm y Ξ hΞ1 hΞ t ht ↦ ?_⟩
  have h1 := hΞ (A * (1 + t)) (by nlinarith only [hθb, ht, hA])
  have h2 := H γ M hM hRot hγ hnm (latticePt n y) t ht
  refine (measure_mono (t := {ω | A * (1 + t) < Ξ ω} ∪ _) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨hX, hE'⟩ := hcon
    have hE0 : 0 ≤ cubeError M m (latticePt n y) n (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
    have hE : cubeError M m (latticePt n y) n (1 / 8) ω ≤ _ :=
      homogErrorS_antitone (t := 1 / 32) (by norm_num) (by norm_num) ..
    have hshift : Root.rootCutoffShift M.nu 1 (latticePt n y) n m ω =
        volumeAverageMat (cube (latticePt n y) n) (shellBand ω n m) := by
      rw [Root.rootCutoffShift, ite_eq_left hnm, compare_rotCube_one]
      congr 1
      funext z
      rw [coeffField_eq_add_shellBand M.nu ω n m z, add_sub_cancel_left]
    rw [hshift] at hE
    set E := cubeError M m (latticePt n y) n (1 / 8) ω with hEdef
    have hE1 : 1 + E ≤ C₀ * (1 + t) ^ 6 := (add_le_add_right hE 1).trans hE'
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hF : 1 + Real.sqrt 2 * E + 2 * E ^ 2 ≤ 2 * (C₀ * (1 + t) ^ 6) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hE1 2
      nlinarith only [this, mul_le_mul_of_nonneg_right hs2 hE0, hE0]
    have hW : ljlowA_weight M m n y (Ξ ω) ω ≤ A * (1 + t) * (2 * (C₀ * (1 + t) ^ 6) ^ 2) :=
      mul_le_mul hX hF (by positivity) (by positivity)
    refine absurd (hω : _ < _) (not_lt.2 (hW.trans ?_))
    have : 0 < (1 + t) ^ 13 := by positivity
    nlinarith only [mul_pos hC₀ this, this]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(A * (1 + t) / b)) ≤ Real.exp (-(θ * t)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ((le_div_iff₀ hb).2 ?_))
      nlinarith only [hθb, ht, hA]
    have : 0 < 2 * A * C₀ ^ 2 * Real.exp (-(θ * t)) := by positivity
    linarith only [this, h3]

end ScalarMultifractal.Paths.Rate
