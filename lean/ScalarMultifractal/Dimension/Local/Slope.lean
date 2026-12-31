module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Dimension.Local.Setting.Constants

/-! # The slope and the excess on the inner window (Lemma 5.3, Step 1)

Source: `sections/05-dimension.tex:131-142`, the bounds (e.dm.cmp.slope). Here `l` is the scale of
the inner window, `l + 2` in the paper. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- **(e.dm.cmp.slope).** The constants `k_*`, `ε_*`, `C'`, `C_ch` depend only on `d`. If `w` solves
`-∇·a_0∇w = 0` on `x + □_{l+b}`, `e(x + □_r; 0) ≤ ε₂ ≤ ε_*` for `l ≤ r ≤ l + b` and
`2 C' C_ch b ε₂ ≤ 1`, then `|ζ| + M(x + □_r; w) ≤ 2 C_ch M(x + □_{l+b}; w)` and
`E(w, x + □_l) ≤ C_ch C' (3^{-b/4} + ε₂) M(x + □_{l+b}; w)`, where `ζ = ∇ℓ(w, x + □_l)`. -/
theorem exists_solution_slope_excess (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (εs C' Cch : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ C' ∧ 1 ≤ Cch ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ) (b : ℕ), l + b ≤ 0 →
      ∀ ε₂ : ℝ, ε₂ ∈ Set.Ioc 0 εs → 2 * C' * Cch * b * ε₂ ≤ 1 →
      (∀ r ∈ Finset.Icc l (l + b), cubeError M 0 x r (1 / 32) ω ≤ ε₂) →
      ∀ w : H1Function (cube x (l + b)),
        IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun (cube x (l + b)) w 0 →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x l) w.toFun c ζ →
        (∀ r ∈ Finset.Icc l (l + b), vecNorm ζ + cubeOscillation (cube x r) r w.toFun ≤
          2 * Cch * cubeOscillation (cube x (l + b)) (l + b) w.toFun) ∧
        affineExcessScaled l (cube x l) w.toFun ≤ Cch * C' * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) *
          cubeOscillation (cube x (l + b)) (l + b) w.toFun := by
  obtain ⟨k, εs, C', Cch, hk, hεs, hC', hCch, hstep, hchain⟩ := exists_localComparison_constants d
  refine ⟨k, εs, C', Cch, hk, hεs, hC', hCch, fun M ω x l b hb ε₂ hε hsmall he w hw c ζ hζ ↦ ?_⟩
  have hsub (r : ℤ) (hr : r ≤ l + b) : cube x r ⊆ cube x (l + b) :=
    TwoLevel.chainA_cube_subset x hr
  -- an affine minimizer on every cube, the given one on the smallest
  have hmin (r : ℤ) : ∃ p : ℝ × Vec d, (r = l → p = (c, ζ)) ∧
      (r ∈ Finset.Icc l (l + b) → IsAffineMinimizer (cube x r) w.toFun p.1 p.2) := by
    by_cases hr : r = l
    · exact ⟨(c, ζ), fun _ ↦ rfl, fun _ ↦ hr ▸ hζ⟩
    · by_cases hr' : r ∈ Finset.Icc l (l + b)
      · obtain ⟨c', hc'⟩ := TwoLevel.affineMinimizer_toLp (cube_isDomain x r)
          (w.restrict (cube_isDomain x r).1 (hsub r (Finset.mem_Icc.1 hr').2)).memL2
        exact ⟨(c', _), fun h ↦ absurd h hr, fun _ ↦ hc'⟩
      · exact ⟨(c, ζ), fun _ ↦ rfl, fun h ↦ absurd h hr'⟩
  choose p hpl hp using hmin
  have hξl : (p l).2 = ζ := by rw [hpl l rfl]
  obtain ⟨h₁, h₂⟩ := hchain x l b w.toFun w.memL2 (fun r ↦ (p r).1) (fun r ↦ (p r).2) hp (C' * ε₂)
    (mul_nonneg (by linarith only [hC']) hε.1.le)
    (by
      have h0 : 0 ≤ C' * Cch * b * ε₂ := by
        have := hε.1.le
        positivity
      linarith only [hsmall, h0])
    (fun r hr ↦ by
      have hr' := Finset.mem_Icc.1 hr
      have hmem : r ∈ Finset.Icc l (l + b) := Finset.mem_Icc.2 ⟨by lia, hr'.2⟩
      refine (hstep M ω x (by lia : r ≤ 0) (w.restrict (cube_isDomain x r).1 (hsub r hr'.2))
        (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
          (cube_isDomain x r).1 (hsub r hr'.2) hw) _ _ (hp r hmem)
        ((he r hmem).trans hε.2)).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (he r hmem) (by linarith only [hC'])) (vecNorm_nonneg _)))
  have hosc (r : ℤ) : 0 ≤ cubeOscillation (cube x r) r w.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  constructor
  · intro r hr
    have hl := h₁ l (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)
    have hr := h₁ r hr
    rw [hξl] at hl
    linarith only [hl, hr, hosc l, vecNorm_nonneg (p r).2]
  · refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (hosc _))
    rw [mul_assoc Cch]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hCch])
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hC') le_rfl

end ScalarMultifractal.Dimension.Local
