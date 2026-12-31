module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import IntermittentField.Frozen.exists_isEnergyMeasure
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Pressure.EnergyLimit.Bounds
import ScalarMultifractal.Pressure.Exponent.Limit

/-!
# The exponents of the annealed energy

End of Step 3 of the proof of Theorem 3.6(a) of *The multifractal structure* (`sections/06-pressure.tex:140`): if
`N⁻¹ log₃ 𝒮⁰_p(N) → x`, then `N⁻¹ log₃ 𝔼 E_N(p/2) → x - γp/2` for the trace, for every direction `ξ` and for the
average over the sphere. The convergence of `N⁻¹ log₃ 𝒮⁰_p(N)`, for the one order `p` and one unit vector, is a
hypothesis of both theorems of this file (Step 2 of the proof provides it).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Pressure.EnergyLimit

/-- A sequence comparable to `3^{-aN} S`, `N = k + 2`, up to polynomial factors has the exponent `x - a`, if `S` has the
exponent `x`. -/
private theorem tendsto_log_of_mem_Icc {S E : ℕ → ℝ≥0∞} {C B a x : ℝ} (hC : 0 < C) (hS : ∀ k, 0 < S k ∧ S k < ⊤)
    (hE : ∀ k : ℕ, E k ∈ Set.Icc
      (ENNReal.ofReal (C⁻¹ * (((k : ℝ) + 2) + 3) ^ (-B) * (3 : ℝ) ^ (-(a * ((k : ℝ) + 2)))) * S k)
      (ENNReal.ofReal (C * (((k : ℝ) + 2) + 3) ^ B * (3 : ℝ) ^ (-(a * ((k : ℝ) + 2)))) * S k))
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k).toReal / ((k : ℝ) + 2)) atTop (𝓝 x)) :
    Tendsto (fun k : ℕ ↦ ENNReal.log (E k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
      (𝓝 ((x - a : ℝ) : EReal)) := by
  have hE0 (k : ℕ) : 0 < E k ∧ E k < ⊤ :=
    ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (hS k).1.ne').trans_le (hE k).1,
      (hE k).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hS k).2)⟩
  let T (k : ℕ) : ℝ := (3 : ℝ) ^ (a * ((k : ℝ) + 2))
  have hT (k : ℕ) : 0 < T k := by positivity
  have hTn (k : ℕ) : (3 : ℝ) ^ (-(a * ((k : ℝ) + 2))) = (T k)⁻¹ := Real.rpow_neg (by norm_num) _
  have h1 := Exponent.tendsto_logb_div_of_comparable (S' := fun k ↦ ENNReal.ofReal (T k) * E k) (B := B)
    (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop) hC (.of_forall hS)
    (.of_forall fun k ↦ ?_) (.of_forall fun k ↦ ?_) h
  · refine Common.qicommon_tendsto_logRate (.of_forall hE0) ((h1.sub_const a).congr fun k ↦ ?_)
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hT k).le,
      Real.logb_mul (hT k).ne' (ENNReal.toReal_pos (hE0 k).1.ne' (hE0 k).2.ne).ne',
      Real.logb_rpow (by norm_num) (by norm_num)]
    field_simp
    ring
  · have hx : (0 : ℝ) < ((k : ℝ) + 2 + 3) ^ B := by positivity
    calc S k = ENNReal.ofReal (C * ((k : ℝ) + 2 + 3) ^ B * T k) * (ENNReal.ofReal
          (C⁻¹ * (((k : ℝ) + 2) + 3) ^ (-B) * (3 : ℝ) ^ (-(a * ((k : ℝ) + 2)))) * S k) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hTn, Real.rpow_neg (by positivity),
            show C * ((k : ℝ) + 2 + 3) ^ B * T k * (C⁻¹ * (((k : ℝ) + 2 + 3) ^ B)⁻¹ * (T k)⁻¹) = 1 by
              have := hT k
              field_simp, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := (mul_le_mul' le_rfl (hE k).1).trans_eq (by rw [ENNReal.ofReal_mul (by positivity), mul_assoc])
  · refine (mul_le_mul' le_rfl (hE k).2).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hT k).le, hTn]
    congr 2
    have := hT k
    field_simp

/-- **The exponents of the annealed energy, trace and directions** (Theorem 3.6(a)). The limit `x` of
`N⁻¹ log₃ 𝒮⁰_p(N)`, for the order `p` and one unit vector `e'`, is a hypothesis. Then `N⁻¹ log₃ 𝔼 E_N(p/2) → x - γp/2` for
the trace and for every direction `ξ`. -/
theorem energy_tendsto_of_exponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ p0 : ℝ, ∀ hp0 : 1 < p0, ∀ p (hp : p ∈ Set.Icc p0 P), ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ x : ℝ,
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 x) →
          let hq : 0 < p / 2 := by linarith [hp.1]
          let Ftr : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) (p / 2) hq 0 (-2)
              (-((N : ℤ) + 2)) (by omega)
          let Fdir : Vec d → ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun ξ N ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (vecDot ξ (matVecMul (μ ω Q) ξ))) (p / 2) hq 0
              (-2) (-((N : ℤ) + 2)) (by omega)
          Tendsto (fun N : ℕ ↦ ENNReal.log (∫⁻ ω, Ftr N ω ∂M.P.toMeasure) *
              ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 ((x - γ * (p / 2) : ℝ) : EReal)) ∧
          ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            Tendsto (fun N : ℕ ↦ ENNReal.log (∫⁻ ω, Fdir ξ N ω ∂M.P.toMeasure) *
                ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
              (𝓝 ((x - γ * (p / 2) : ℝ) : EReal)) := by
  obtain ⟨γ₁, h₁, H₁⟩ := exists_mean_energy_two_sided d hd cstar hcstar (max P 1) (le_max_right _ _)
  obtain ⟨γ₂, h₂, H₂⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle M hM hrot μ hμ p0 hp0 p hp e' he' x hx ↦ ?_⟩
  intro hq Ftr Fdir
  have hp1 : 1 ≤ p := hp0.le.trans hp.1
  obtain ⟨C, B, hC, -, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _))
  have hS (k : ℕ) := ((H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he' p (by linarith)).2 ((k : ℤ) + 2)
    (by omega)).2
  have key (s) (k : ℕ) := (H₁ M hM hrot μ hμ e' he' p hp1 (hp.2.trans (le_max_left _ _)) ((k : ℤ) + 2) (by omega)).1 s
  push_cast at key
  exact ⟨tendsto_log_of_mem_Icc hC hS (key none) hx, fun ξ hξ ↦ tendsto_log_of_mem_Icc hC hS (key (some ⟨ξ, hξ⟩)) hx⟩

/-- **The dissipation exponent** (Theorem 3.6(a)). The limit `x` of `N⁻¹ log₃ 𝒮⁰_{2q}(N)`, for one unit vector `e'`, is a
hypothesis. Then `x - γq` is the exponent of the average over the sphere `𝒟_q(N)`, and the only one. -/
theorem isDissipationExponent_of_exponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ q ∈ Set.Icc (1 / 2) (P / 2), ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ x : ℝ,
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' (2 * q) (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 x) →
        IsDissipationExponent M q (x - γ * q) ∧
          ∀ y : ℝ, IsDissipationExponent M q y → y = x - γ * q := by
  obtain ⟨γ₁, h₁, H₁⟩ := exists_mean_energy_two_sided d hd cstar hcstar (max P 1) (le_max_right _ _)
  obtain ⟨γ₂, h₂, H₂⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨γ₃, h₃, H₃⟩ := exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle M hM hrot q hq e' he' x hx ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨C, B, hC, -, H₁⟩ := H₁ γ hγ hle.1
  have hS (k : ℕ) := ((H₂ γ hγ hle.2.1 M hM hrot e' he' (2 * q) (by linarith [hq.1])).2 ((k : ℤ) + 2) (by omega)).2
  have hlim : IsDissipationExponent M q (x - γ * q) := fun μ hμ ↦ by
    have key (k : ℕ) := (H₁ M hM hrot μ hμ e' he' (2 * q) (by linarith [hq.1])
      ((by linarith [hq.2] : 2 * q ≤ P).trans (le_max_left _ _)) ((k : ℤ) + 2) (by omega)).2
    simp only [mul_div_cancel_left₀ q (two_ne_zero (α := ℝ))] at key
    push_cast at key
    exact tendsto_log_of_mem_Icc hC hS key hx
  obtain ⟨μ, hμ⟩ := (H₃ γ hγ hle.2.2 M hM hrot).1 0
  exact ⟨hlim, fun y hy ↦ EReal.coe_injective (tendsto_nhds_unique (hy μ hμ) (hlim μ hμ))⟩

end ScalarMultifractal.Pressure.EnergyLimit
