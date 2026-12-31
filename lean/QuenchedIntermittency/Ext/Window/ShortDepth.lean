module

public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
import QuenchedIntermittency.Moments.Second.SmallDepth
import AnomalousScaling.Common.Range.Arithmetic

/-!
# Short-depth second moment below order two

`sections/03-moments.tex:154–158`, Theorem 5.6 Step 1. Specialize the doubled-order bound to the
compact interval `[1, 2]`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- At depth less than four blocks the normalized second moment of the
spatial average is bounded by a constant exponential in the order. The
doubled-order estimate and the AZ structure-function floor suffice. -/
theorem qwindow_second_moment_short_depth_of_growth (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Cmol ≥ (0 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (m : ℤ) (hm : n + 2 ≤ m), m - n < 4 * blockLength κ γ →
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 →
        (∀ g : ℕ, (g : ℤ) ≤ 4 * blockLength κ γ →
          let x := structureFunction M n e e p (n + 2 + (g : ℤ))
          0 < x.toReal ∧ |Real.log x.toReal| ≤ K₀ * p * Real.sqrt γ) →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hm ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C ^ p) * structureFn M e p m n hm ^ 2 := by
  obtain ⟨c, _, C, hc, _, _, hC, H⟩ :=
    qisecond_twop_and_small_depth_of_one_le d hd cstar hcstar κ hκ
  refine ⟨max C K₀, hK₀.trans (le_max_right ..), fun R hR ↦ ?_⟩
  obtain ⟨γs, hγs, H⟩ := H R hR
  obtain ⟨δ, hδ, _, HB⟩ := Range.exists_block_length_threshold hκ.1 1
    (a := 1) one_pos 1 (c' := c ^ 2 / 4) (by positivity)
  refine ⟨min γs δ, lt_min hγs hδ, ?_⟩
  intro γ hγ M hM hrot p hp hp₂ n hmol m hm hdepth e ξ he hξ _
  have hδγ := hγ.2.trans (min_le_right ..)
  let h := blockLength κ γ
  have hhcast : (h.toNat : ℤ) = h :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _)))
  obtain ⟨hh, hsmall⟩ := HB γ hγ.1 hδγ h.toNat hhcast
  rw [← Int.cast_natCast, hhcast] at hh
  rw [Real.rpow_one, Real.rpow_one, ← Int.cast_natCast, hhcast] at hsmall
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh
  have hγh₀ : 0 < γ * (h : ℝ) := mul_pos hγ.1 hh₀
  have horder : (2 : ℝ) ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    change 2 ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg hγh₀.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hγh₀)]
    apply le_of_sq_le_sq _ hc.le
    rw [mul_pow, Real.sq_sqrt hγh₀.le]
    linarith only [hsmall]
  have H' := (H γ hγ.1 (hγ.2.trans (min_le_left ..)) M hM hrot p hp (hp₂.trans horder)
    n hmol m hm e ξ he hξ).2.2 hdepth
  exact H'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (zero_le_one.trans hC) (le_max_left ..) (zero_le_one.trans hp))) le_rfl)

end QuenchedIntermittency
