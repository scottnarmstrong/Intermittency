module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Inviscid.Limit.Dict
import ScalarMultifractal.OrderOne.Clock.Growth
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# The growth of the inviscid structure functions on a compact set of orders

For a fixed `P` and small `γ` the bound of Theorem 3.5 of *The multifractal structure* at `ν = 0`
(`sections/02-results.tex:72`) holds for all orders `p ∈ [1, P]`, as `P ≤ c (γ h)^{-1/2}`. It is the limit `ν ↓ 0` of
the growth relative to the depth at positive viscosity (`Clock.exists_structureFn_growth`), whose molecular error
tends to zero.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Pressure.Exponent

/-- **Growth at `ν = 0` for the orders `p ∈ [1, P]`.** The constant `C` depends only on the data, the threshold for `γ`
also on `P`. -/
theorem exists_abs_log_inviscidStructureFn_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      1 ≤ (blockLength κ γ : ℝ) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        |Real.log (inviscidStructureFn M e' p N hN).toReal - γ * growthExponent d p * (N - 2) * Real.log 3| ≤
          C * p * Real.sqrt γ + C * (blockLength κ γ : ℝ)⁻¹ * γ * growthExponent d p * (N - 2) := by
  obtain ⟨c, C, Hstar, γ₁, hc, hC, hHstar, hγ₁, -, hG, -⟩ :=
    OrderOne.Clock.exists_structureFn_growth d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, hL⟩ := OrderOne.Validity.exists_tendsto_log_structureFn d hd cstar hcstar
  refine ⟨C, by linarith, fun P ↦ ?_⟩
  set Q := max P 1 with hQ
  have hQ0 : 0 < Q := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨γ₃, hγ₃, -, hT⟩ := exconv_blockLength_threshold hκ.1 1 (show 0 < (c / Q) ^ 2 by positivity)
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂, hle₃⟩ : γ ≤ γ₁ ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ := by simpa only [le_min_iff] using hle
  obtain ⟨hh, hγh⟩ := hT γ hγ hle₃
  refine ⟨hh, fun M hM hrot p hp hpP e' he N hN ↦ ?_⟩
  -- the range of orders
  have hrange : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hγh (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    have h2 : ((c / Q) ^ 2) ^ (-(1 / 2 : ℝ)) = Q / c := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity), inv_div]
    rw [h2, div_le_iff₀' hc] at h1
    exact (hpP.trans (le_max_left _ _)).trans h1
  have := ivlim_neBot
  have hS := hL γ hγ hle₂ M hM hrot e' he p (by linarith) 0 (-N) (by omega)
  simp only [zero_sub, neg_neg] at hS
  -- the molecular error tends to zero
  have hρ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ growthExponent d p *
      (1 / 2 * Real.log (1 + molecularRatio ν.1 γ cstar (-N + 2)))) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h : ContinuousAt (fun v : ℝ ↦ growthExponent d p *
        (1 / 2 * Real.log (1 + molecularRatio v γ cstar (-N + 2)))) 0 := by
      refine ((ContinuousAt.log ?_ ?_).const_mul _).const_mul _
      · unfold molecularRatio
        fun_prop
      · simp [molecularRatio]
    have hv : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    simpa [molecularRatio, Function.comp_def] using h.tendsto.comp hv
  have hE := hρ.const_add
    (C * p * Real.sqrt γ + C * (blockLength κ γ : ℝ)⁻¹ * γ * growthExponent d p * ((N : ℝ) - 2))
  rw [add_zero] at hE
  refine le_of_tendsto_of_tendsto (hS.sub_const _).abs hE
    ((exjmain_eventually_molecular γ cstar (-N + 2) one_pos).mono fun ν hν ↦ ?_)
  have h := ((hG γ hγ hle₁).2.2 { M with nu := ν.1, nu_pos := ν.2 } hM hrot p hp hrange e' he).2 (-N) hν 0
    (by omega)
  simpa only [Int.cast_zero, Int.cast_neg, zero_sub, neg_neg] using h

end ScalarMultifractal.Pressure.Exponent
