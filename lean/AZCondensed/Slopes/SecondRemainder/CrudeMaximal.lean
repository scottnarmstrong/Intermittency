module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.Basic.OrderRange

/-! The maximal-observation moment at the scale of a single cell. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Slopes

private theorem coarse_cell_auxiliary_order {C : ℝ} (hC : 0 < C) :
    ∃ γ₀ > 0, ∀ γ p : ℝ, 0 < γ → γ ≤ min γ₀ (1 / 4) →
      2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      2 * p ≤ 1 / (C * Real.sqrt γ) ∧ C * Real.sqrt γ * 2 ≤ 1 := by
  let γ₀ := (3 : ℝ) ^ (-(4 / 3) * (2 * C) ^ (2 : ℕ))
  have hγ₀ : 0 < γ₀ := by positivity
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hγ hsmall hp hpmax
  have hγ₄ := hsmall.trans (min_le_right _ _)
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3) hγ).2
    (show γ ≤ γ₀ from hsmall.trans (min_le_left _ _))
  have hlog0 : Real.logb 3 γ ≤ 0 := by
    exact (Real.logb_neg (by norm_num) hγ (by linarith)).le
  have hceil : (3 / 4 : ℝ) * |Real.logb 3 γ| ≤ (blockLength γ : ℝ) := Int.le_ceil _
  have hh : (2 * C) ^ 2 ≤ (blockLength γ : ℝ) := by
    rw [abs_of_nonpos hlog0] at hceil
    linarith only [hceil, hlog]
  have hh0 : 0 < (blockLength γ : ℝ) := (sq_pos_of_pos (by positivity : 0 < 2 * C)).trans_le hh
  have hsqrt : 2 * C ≤ Real.sqrt (blockLength γ : ℝ) := by
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
      (by rwa [Real.sq_sqrt hh0.le])
  have hpγ := (Maximal.order_range_bounds hγ hγ₄ hp hpmax).1
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hh0.le, ← Real.sqrt_eq_rpow] at hpγ
  have hscaled : (2 * p) * (C * Real.sqrt γ) ≤ 1 := by
    calc
      _ = (2 * C) * (p * Real.sqrt γ) := by ring
      _ ≤ Real.sqrt (blockLength γ : ℝ) * (Real.sqrt (blockLength γ : ℝ))⁻¹ :=
        mul_le_mul hsqrt hpγ (by positivity) (Real.sqrt_nonneg _)
      _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hh0).ne'
  constructor
  · exact (le_div_iff₀ (mul_pos hC (Real.sqrt_pos.2 hγ))).2 hscaled
  · calc
      _ = 2 * (C * Real.sqrt γ) := mul_comm _ _
      _ ≤ (2 * p) * (C * Real.sqrt γ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
      _ ≤ 1 := hscaled

theorem singleCell_maximal_moment_of_inputs (d : ℕ) (cstar : ℝ)
    (e_max_base_point :
      let observationAverage := fun (n : ℤ) (e' : Vec d) (obs : Observation d n)
          (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) ↦
        latticeAverage y n (j - 2) (fun x ↦ |observationValue n e' obs x u du| ^ p)
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (j : ℤ) (a : Fin d → ℤ),
      let z : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (a l : ℝ)
      let W := cube z j
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
        Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ))
          ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion,
          1 ≤ D ω ∧
          ∀ (n : ℤ), n + 2 ≤ j →
          ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
          ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
          let B := ⨆ (u : H1Function W) (g : VectorL2 W)
              (_ : IsNormalizedPair M j W (coeffField M.nu j ω) u g),
              ⨆ x : {x // x ∈ cellIndex d n (j - 2)},
                (ENNReal.ofReal (observationAverage n e' obs p
                  (z + (3 : ℝ) ^ n • fun l ↦ (x.1 l : ℝ)) (n + 2)
                  (shrinkingAverageLimit u) u.grad)) ^ (1 / p)
          maximalAverage M n e' obs p j a ω ≤ B ∧
            B ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n))) *
              ENNReal.ofReal (D ω)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (c : ℤ) (a : Fin d → ℤ) (p : ℝ), 2 ≤ p →
    p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (∫⁻ ω, (maximalAverage M (c - 2) e' none p c a ω) ^ (2 * p)
        ∂M.P.toMeasure.completion) ^ (1 / (2 * p)) ≤ ENNReal.ofReal C := by
  obtain ⟨C, γb, hC, hγb, hγb₄, hb⟩ := e_max_base_point
  obtain ⟨γs, hγs, hs⟩ := coarse_cell_auxiliary_order hC
  refine ⟨6 * C, min γb γs, by positivity, lt_min hγb hγs, (min_le_left _ _).trans hγb₄, ?_⟩
  intro γ hγ hsmall M hM hR c a p hp hpmax e' he'
  have hγb' := hsmall.trans (min_le_left _ _)
  obtain ⟨horder, hexp⟩ := hs γ p hγ (le_min (hsmall.trans (min_le_right _ _)) (hγb'.trans hγb₄)) hp hpmax
  obtain ⟨D, hDm, hDmoms, hDb⟩ := hb γ hγ hγb' M hM hR c a
  let μ := M.P.toMeasure.completion
  have hp₀ : 0 < 2 * p := by linarith only [hp]
  have hp' : 0 ≤ 1 / (2 * p) := by positivity
  have hDmom : (∫⁻ ω, ENNReal.ofReal (D ω) ^ (2 * p) ∂μ) ≤ 2 := by
    refine le_trans (lintegral_mono_ae ?_) hDmoms
    filter_upwards [hDb] with ω hω
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hω.1) horder
  have hcoeff : (3 : ℝ) ^ (C * Real.sqrt γ * ((c : ℝ) - ((c - 2 : ℤ) : ℝ))) ≤ 3 := by
    push_cast
    rw [show (c : ℝ) - ((c : ℝ) - 2) = 2 by ring]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
  have hRae : ∀ᵐ ω ∂μ, maximalAverage M (c - 2) e' none p c a ω ≤
      ENNReal.ofReal (3 * C) * ENNReal.ofReal (D ω) := by
    filter_upwards [hDb] with ω hω
    obtain ⟨h₁, h₂⟩ := hω.2 (c - 2) (by omega) p hp hpmax e' he' none
    refine h₁.trans (h₂.trans ?_)
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm 3 C]
    exact mul_le_mul_of_nonneg_left hcoeff hC.le
  calc
    _ ≤ (∫⁻ ω, (ENNReal.ofReal (3 * C) * ENNReal.ofReal (D ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (hRae.mono fun _ h ↦ ENNReal.rpow_le_rpow h hp₀.le)) hp'
    _ = ENNReal.ofReal (3 * C) * (∫⁻ ω, ENNReal.ofReal (D ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
      rw [lintegral_const_mul'' _ (hDm.ennreal_ofReal.pow_const _).aemeasurable,
        ENNReal.mul_rpow_of_nonneg _ _ hp', one_div, ENNReal.rpow_rpow_inv hp₀.ne']
    _ ≤ ENNReal.ofReal (3 * C) * 2 := by
      apply mul_le_mul_right
      refine (ENNReal.rpow_le_rpow hDmom hp').trans ?_
      have h : 1 / (2 * p) ≤ 1 := (div_le_iff₀ hp₀).2 (by linarith only [hp])
      simpa only [ENNReal.rpow_one] using
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) h
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end AZCondensed.Slopes
