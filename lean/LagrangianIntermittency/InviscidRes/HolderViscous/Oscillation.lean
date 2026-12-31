module

public import SpontaneousStochasticity.Holdercut.Finite
public import LagrangianIntermittency.InviscidRes.HolderEvent.Main
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The oscillation of a bounded function and the viscosities `2^{-φ k}`

Two small facts used by `lrcut_uniform`: a function bounded by `c` a.e. on `A` has
`normalizedCubeOscillation A u ≤ 2c`, and `2^{-φ k} → 0⁺` along a strictly increasing `φ`
(as a limit in the subtype of positive viscosities). -/

public section

open MeasureTheory Filter Homogenization Topology Set
open SpontaneousStochasticity.Classical Algsuperdiff.Section4.Support

namespace LagrangianIntermittency.InviscidRes

variable {d : ℕ}

/-- A function bounded by `c` a.e. on `A` has normalized oscillation `≤ 2c` on `A`. -/
theorem lrcut_osc_le {A : Set (Vec d)} {u : Vec d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ᵐ x ∂volume.restrict A, |u x| ≤ c) : normalizedCubeOscillation A u ≤ 2 * c := by
  unfold normalizedCubeOscillation
  by_cases hV : (volume A).toReal = 0
  · refine normalizedL2On_le_of_sq_le (by positivity) ?_
    simp [volumeAverage, hV]
    positivity
  have hfin : volume A < ⊤ := lt_top_iff_ne_top.2 fun h ↦ hV (by simp [h])
  have hVpos : 0 < (volume A).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV)
  have hint : ‖∫ x in A, u x‖ ≤ c * (volume A).toReal :=
    norm_setIntegral_le_of_norm_le_const_ae hfin (hu.mono fun x hx ↦ by simpa using hx)
  have hmean : |volumeAverage A u| ≤ c := by
    rw [volumeAverage, abs_mul, abs_inv, abs_of_pos hVpos, inv_mul_le_iff₀ hVpos, mul_comm]
    simpa using hint
  refine normalizedL2On_le_of_sq_le (by positivity) ?_
  have hsq : ‖∫ x in A, (u x - volumeAverage A u) ^ 2‖ ≤ (2 * c) ^ 2 * (volume A).toReal :=
    norm_setIntegral_le_of_norm_le_const_ae hfin (hu.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      have : |u x - volumeAverage A u| ≤ 2 * c := by
        have := abs_sub (u x) (volumeAverage A u); linarith
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  rw [volumeAverage, inv_mul_le_iff₀ hVpos, mul_comm]
  exact (le_abs_self _).trans (by simpa using hsq)

/-- Along a strictly increasing `φ`, the viscosities `2^{-φ k}` tend to `0⁺` in the subtype of
positive viscosities (with the comap filter of `Subtype.val`). -/
theorem lrcut_nu_tendsto {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k ↦ lreventNu (φ k)) atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun k ↦ (lreventNu (φ k)).2⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp hφ.tendsto_atTop
  refine h.congr fun k ↦ ?_
  simp [lreventNu, zpow_neg, inv_pow]

end LagrangianIntermittency.InviscidRes
