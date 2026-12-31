module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import MatrixChaos.Brownian.Sup.MatrixBounds
import MatrixChaos.Brownian.Sup.Moments
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.det_brownianSL

/-! Proof of `MatrixChaos.lintegral_iSup_opNorm_rpow_brownianSL_lt_top`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(i), (e.bm.moments), second bound:
`E[sup_{0 ≤ s ≤ t} (|𝐅_s|^q + |𝐅_s⁻¹|^q)] < ∞` for all real `q` and `t ≥ 0` (operator norm), for
every continuous version of `𝐅`. -/
theorem lintegral_iSup_opNorm_rpow_brownianSL_lt_top (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (brownianSL hG)) (q : ℝ) (t : ℝ≥0) :
    ∫⁻ ω, ⨆ s ≤ t, ENNReal.ofReal (matrixOpNorm (Y s ω) ^ q + matrixOpNorm (Y s ω)⁻¹ ^ q) ∂P
      < ⊤ :=
  by
    let a : ℝ := (d : ℝ) * |q|
    let p : ℝ := max 1 a
    have hp : 1 ≤ p := le_max_left _ _
    have hp0 : 0 ≤ p := zero_le_one.trans hp
    obtain ⟨C, hC, hCbound⟩ := Brownian.opNorm_rpow_add_inv_le_frobNorm d (by omega) q
    let D : ℝ := C * 2 ^ p
    have hD : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
    have hpower (x : ℝ) (hx : 0 ≤ x) : (1 + x) ^ a ≤ 2 ^ p * (1 + x ^ p) := by
      have hbase : 1 ≤ 1 + x := le_add_of_nonneg_right hx
      calc
        _ ≤ (1 + x) ^ p := Real.rpow_le_rpow_of_exponent_le hbase (le_max_right _ _)
        _ ≤ (2 * max 1 x) ^ p := by
          apply Real.rpow_le_rpow (zero_le_one.trans hbase) _ hp0
          linarith [le_max_left 1 x, le_max_right 1 x]
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) (zero_le_one.trans (le_max_left _ _))]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          rcases le_total x 1 with h | h
          · rw [max_eq_left h, Real.one_rpow]
            exact le_add_of_nonneg_right (Real.rpow_nonneg hx _)
          · rw [max_eq_right h]
            exact le_add_of_nonneg_left zero_le_one
    let M (ω : Ω) : ℝ≥0∞ := ⨆ s ≤ t, ENNReal.ofReal (frobNorm (Y s ω) ^ p)
    have hM : (∫⁻ ω, M ω ∂P) < ⊤ :=
      Brownian.lintegral_iSup_frobNorm_rpow_brownianSL_lt_top hd hG hY hp t
    have hdet := MatrixChaos.det_brownianSL hd hG hY
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ω => ENNReal.ofReal D +
      ENNReal.ofReal D * M ω) ?_) ?_
    · filter_upwards [hdet] with ω hω
      refine iSup₂_le fun s hs => ?_
      let x := frobNorm (Y s ω)
      have hx := frobNorm_nonneg (Y s ω)
      have hbound := (hCbound (Y s ω) (hω s)).trans
        (mul_le_mul_of_nonneg_left (hpower x hx) hC)
      rw [← mul_assoc] at hbound
      change _ ≤ D * (1 + x ^ p) at hbound
      rw [mul_add, mul_one] at hbound
      refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
      rw [ENNReal.ofReal_add hD (mul_nonneg hD (Real.rpow_nonneg hx _)), ENNReal.ofReal_mul hD]
      have hsample : ENNReal.ofReal (x ^ p) ≤ M ω :=
        le_iSup₂ (f := fun u (_ : u ≤ t) => ENNReal.ofReal (frobNorm (Y u ω) ^ p)) s hs
      exact add_le_add_right (mul_le_mul_right hsample _) _
    · rw [lintegral_add_left measurable_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM⟩

end MatrixChaos.Provider
