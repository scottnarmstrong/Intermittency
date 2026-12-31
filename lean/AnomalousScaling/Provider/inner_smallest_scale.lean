module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.betaAt
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Fresh.Inner.Symmetry
import AnomalousScaling.Fresh.Inner.Structure

/-! # AZ Proposition 3.8, the inner matrix and the smallest scale -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

open AnomalousScaling.Fresh

private theorem log_one_add_ge_neg_two_abs {b : ℝ} (hb : |b| ≤ 1 / 4) :
    -2 * |b| ≤ Real.log (1 + b) := by
  have hb' := (abs_le.mp hb).1
  have hpos : 0 < 1 + b := by linarith only [hb']
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  have hi : (1 + b)⁻¹ ≤ 1 + 2 * |b| := by
    rw [← one_div, div_le_iff₀ hpos]
    have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le b) (show 0 ≤ (2 : ℝ) * |b| by positivity)
    have h₂ := mul_nonneg (abs_nonneg b) (show 0 ≤ 1 - 2 * |b| by linarith only [hb])
    nlinarith only [h₁, h₂, neg_abs_le b]
  linarith only [hi]

private theorem mean_innerMatrix {d : ℕ} (M : ABKModel d) (l : ℤ)
    (ν : ℝ) (hν : 0 < ν) :
    haveI := neZero_of_model M
    (∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure) =
      (1 + meanInnerFactor M ⟨ν * (3 : ℝ) ^ (-(M.gamma * l)), mul_pos hν (by positivity)⟩) •
        (1 : Mat d) := by
  have := neZero_of_model M
  let t : Set.Ioi (0 : ℝ) := ⟨ν * (3 : ℝ) ^ (-(M.gamma * l)), mul_pos hν (by positivity)⟩
  have heq : (∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure) =
      ∫ ω, innerMatrix t.2 0 0 ω ∂M.P.toMeasure := integral_innerMatrix_dilation M l hν
  obtain ⟨a, ha⟩ := isScalarMatrix_integral_innerMatrix M t.2 0
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hβ : 1 + meanInnerFactor M t = a := by
    unfold meanInnerFactor
    rw [ha, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm a, ← mul_assoc, inv_mul_cancel₀ hdR, one_mul]
    ring
  rw [heq, ha]
  exact congrArg (· • (1 : Mat d)) hβ.symm

/-- The expected central matrix is scalar, its bias and fluctuations are small,
and the smallest-scale structure function is close to one on the logarithmic scale. -/
theorem inner_smallest_scale (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    (∀ M : ABKModel d, haveI := neZero_of_model M
      ∀ (l : ℤ) (ν : ℝ) (hν : 0 < ν), Integrable (fun ω ↦ innerMatrix hν l 0 ω) M.P.toMeasure ∧
        ∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure =
          (1 + meanInnerFactor M ⟨ν * (3 : ℝ) ^ (-(M.gamma * l)), mul_pos hν (by positivity)⟩) •
            (1 : Mat d)) ∧
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ((∀ t, |meanInnerFactor M t| ≤ C * Real.sqrt γ) ∧
      ∀ l : ℤ, (∀ᵐ ω ∂M.P.toMeasure,
          Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1) ≤ C) ∧
        ∀ q : ℝ, 1 ≤ q → eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
          (innerMatrix M.nu_pos l 0 ω - 1)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      (∀ l : ℤ, n + 2 ≤ l → ∀ p : ℝ, 2 ≤ p →
        0 < 1 + betaAt M l ∧ (3 / 4 : ℝ) ^ p ≤ (1 + betaAt M l) ^ p ∧
        ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤ structureFunction M n e e' p l) ∧
      ∀ p : ℝ, 2 ≤ p → p ≤ γ ^ (-(1 / 2 : ℝ)) →
        0 < structureFunction M n e e' p (n + 2) ∧ structureFunction M n e e' p (n + 2) < ⊤ ∧
        |Real.log (structureFunction M n e e' p (n + 2)).toReal| ≤ C * p * Real.sqrt γ :=
  by
    refine ⟨?_, ?_⟩
    · intro M
      have := neZero_of_model M
      intro l ν hν
      exact ⟨integrable_innerMatrix M hν l 0, mean_innerMatrix M l ν hν⟩
    · have : NeZero d := ⟨(zero_lt_two.trans_le hd).ne'⟩
      obtain ⟨A, δ, hA, hδ, hmoment⟩ := inner_norm_moment d cstar hcstar.1
      let γ₀ := min δ ((4 * A)⁻¹ ^ 2)
      let E := 2 * Real.exp (8 * A ^ 2)
      let C := max (2 * A) E
      have hA0 : 0 < A := zero_lt_one.trans_le hA
      have hAC : A ≤ C := (by linarith only [hA] : A ≤ 2 * A).trans (le_max_left _ _)
      refine ⟨γ₀, C, lt_min hδ.1 (by positivity), (min_le_left _ _).trans hδ.2,
        hA.trans hAC, fun γ hγ hγ₀ M hM hR ↦ ?_⟩
      obtain ⟨hβ, hQl⟩ := hmoment γ M hM hR (hγ₀.trans (min_le_left _ _))
      have hγs : A * Real.sqrt γ ≤ 1 / 4 := by
        have h := Real.sqrt_le_sqrt (hγ₀.trans (min_le_right δ ((4 * A)⁻¹ ^ 2)))
        rw [Real.sqrt_sq (by positivity)] at h
        have h4A : 0 < 4 * A := by positivity
        have hh := (le_div_iff₀ h4A).1 (show Real.sqrt γ ≤ 1 / (4 * A) by rwa [one_div])
        linarith only [hh]
      refine ⟨⟨fun t ↦ (hβ t).trans (mul_le_mul_of_nonneg_right hAC (Real.sqrt_nonneg _)),
        fun l ↦ ⟨Filter.Eventually.of_forall fun ω ↦ ((hQl l 0).1 ω).trans hAC,
          fun q hq ↦ ((hQl l 0).2 q hq).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hAC (Real.sqrt_nonneg _)))⟩⟩, ?_⟩
      have hb (l : ℤ) : |betaAt M l| ≤ A * Real.sqrt γ := hβ _
      have hfloor (l : ℤ) : (3 / 4 : ℝ) ≤ 1 + betaAt M l := by
        have h := neg_abs_le (betaAt M l)
        linarith only [h, (hb l).trans hγs]
      have hpos (l : ℤ) : 0 < 1 + betaAt M l := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hfloor l)
      have hmean (l : ℤ) : (∫ ω, innerMatrix M.nu_pos l 0 ω ∂M.P.toMeasure) =
          (1 + betaAt M l) • (1 : Mat d) := mean_innerMatrix M l M.nu M.nu_pos
      have hγ256 := hγ₀.trans ((min_le_left _ _).trans hδ.2)
      intro n e e' he he'
      have hlower (l : ℤ) (hl : n + 2 ≤ l) (p : ℝ) (hp : 2 ≤ p) :
          ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤ structureFunction M n e e' p l :=
        (inner_power_of_mean_le M l (one_le_two.trans hp) he' (hQl l 0).1 (hmean l)
          (hpos l).le).trans
          (inner_power_le_structureFunction d hd cstar hcstar γ ⟨hγ, hγ256⟩ M hM hR hl he he' hp)
      refine ⟨fun l hl p hp ↦ ⟨hpos l, Real.rpow_le_rpow (by norm_num) (hfloor l)
        (by linarith only [hp]), hlower l hl p hp⟩, fun p hp hpγ ↦ ?_⟩
      let l := n + 2
      let S := structureFunction M n e e' p l
      have hp0 : 0 ≤ p := by linarith only [hp]
      have hps : p * Real.sqrt γ ≤ 1 := by
        rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div] at hpγ
        exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).1 hpγ
      have hSlo : ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤ S := hlower l le_rfl p hp
      have hShi : S ≤ ENNReal.ofReal (1 + E * p * Real.sqrt γ) := by
        dsimp only [S, l]
        rw [structureFunction_base_eq_inner_power d hd cstar hcstar γ ⟨hγ, hγ256⟩ M hM hR n he he' hp]
        exact inner_power_upper M l he' hγ hA0.le hp0 hps (hQl l 0).2
      have hSpos : 0 < S := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hpos l) p)).trans_le hSlo
      have hSfin : S < ⊤ := hShi.trans_lt ENNReal.ofReal_lt_top
      refine ⟨hSpos, hSfin, abs_le.2 ⟨?_, ?_⟩⟩
      · have hbnd : (1 + betaAt M l) ^ p ≤ S.toReal := by
          have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hSfin.ne).2 hSlo
          simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (hpos l).le p)] using h
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos (hpos l) p) hbnd
        rw [Real.log_rpow (hpos l)] at hlog
        have hb' : |betaAt M l| ≤ 1 / 4 := (hb l).trans hγs
        have h₁ := mul_le_mul_of_nonneg_left (log_one_add_ge_neg_two_abs hb') hp0
        have h₂ := mul_le_mul_of_nonneg_left (hb l) (show 0 ≤ 2 * p by positivity)
        have h₃ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left (2 * A) E) hp0) (Real.sqrt_nonneg γ)
        linarith only [h₁, h₂, h₃, hlog]
      · have hspos := ENNReal.toReal_pos hSpos.ne' hSfin.ne
        have hh := (ENNReal.toReal_le_toReal hSfin.ne ENNReal.ofReal_ne_top).2 hShi
        rw [ENNReal.toReal_ofReal (by dsimp only [E]; positivity)] at hh
        have h₁ := Real.log_le_sub_one_of_pos hspos
        have h₂ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right (2 * A) E) hp0) (Real.sqrt_nonneg γ)
        linarith only [hh, h₁, h₂]

end AnomalousScaling.Provider
