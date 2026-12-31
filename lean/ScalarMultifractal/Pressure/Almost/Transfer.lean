module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Ext.Join.StructureLimit
import QuenchedIntermittency.Zero.Limits.Core
import QuenchedIntermittency.Zero.Limits.Lower
import QuenchedIntermittency.Zero.Limits.Rates
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# Lower bounds at zero viscosity, at every order `p > 0`

Step 1 of the proof of Theorem 3.6(b) of *The multifractal structure* (`sections/06-pressure.tex:164`), the passage
`ν → 0`: a lower bound `⨍_{𝒞_{-N}(U)} |𝔹_Q ξ|^p ≥ c (N+3)^{-E} 𝒮^ν_p(0;-N)` at small viscosity, on events of
probability `1 - C₁ (N+3)^{-3}`, for all slopes `ξ` with `ξ·𝕐_U ξ ≥ η`, gives almost surely the lower exponent `ξ_p`
for all slopes which charge `U`. The set of arrays which violate the bound is open (`qizero_core₂_at`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Almost

/-- Polynomial factors do not change the lower exponent. -/
private theorem eventually_rpow_le_mul {S : ℕ → ℝ≥0∞} {c E x ε : ℝ} (hc : 0 < c) (hS : ∀ k, 0 < S k ∧ S k < ⊤)
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k).toReal / ((k : ℝ) + 2)) atTop (𝓝 x)) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (3 : ℝ) ^ ((x - ε) * ((k : ℝ) + 2)) ≤
      c * (((k : ℝ) + 2) + 3) ^ (-E) * (S k).toReal := by
  have h1 := (Zero.qizero_tendsto_logb_polyExp hc E 0).add h
  rw [zero_add] at h1
  filter_upwards [h1.eventually (lt_mem_nhds (sub_lt_self x hε))] with k hk
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hp : 0 < c * (((k : ℝ) + 2) + 3) ^ (-E) := by positivity
  have hSk : 0 < (S k).toReal := ENNReal.toReal_pos (hS k).1.ne' (hS k).2.ne
  push_cast at hk
  rw [zero_mul, Real.rpow_zero, mul_one, ← add_div, lt_div_iff₀ hk2, ← Real.logb_mul hp.ne' hSk.ne',
    Real.lt_logb_iff_rpow_lt (by norm_num) (mul_pos hp hSk)] at hk
  exact hk.le

/-- **The passage to zero viscosity and Borel–Cantelli** (Theorem 3.6(b), Step 1) for one cube `U ⊆ □_0` and one order
`p > 0`. The premise `hev` is the lower bound at small viscosity, for each level `η` of the energy; `Interior.lean`
provides it. -/
theorem exists_ae_lower_of_events (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ p : ℝ, 0 < p → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ x : ℝ,
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 x) →
      ∀ (m' : ℤ) (z : Fin d → ℤ), cube (latticePt m' z) m' ⊆ cube (0 : Vec d) 0 →
      (∀ η : ℝ, 0 < η → ∃ (c E C₁ : ℝ) (N₀ : ℕ), 0 < c ∧
        ∀ N : ℕ, N₀ ≤ N → -(N : ℤ) ≤ m' ∧ ∀ hl : -(N : ℤ) + 2 ≤ 0,
          ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
            ∃ G : Set (ℤ → ShellField d),
              M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
              ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
                η ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                  (cube (latticePt m' z) m') ω) ξ) →
                ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-E)) *
                  structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N : ℤ)) hl ≤
                ENNReal.ofReal (cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ Book.Ch02.vecNorm
                  (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) ξ) ^ p)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((x - ε) * N) ≤
          cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ Book.Ch02.vecNorm
            (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^ p := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, H₁⟩ := Zero.qizero_core₂_at d hd cstar hcstar
  obtain ⟨γ₂, h₂, H₂⟩ := exjoin_structure_limit d hd cstar hcstar
  obtain ⟨γ₃, h₃, H₃⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle M hM hrot μ hμ p hp e' he x hx m' z hU hev ↦ ?_⟩
  simp only [le_min_iff] at hle
  have hS := ((H₃ γ hγ hle.2.2 M hM hrot e' he p hp).2)
  -- one rational level of the energy
  have key (η : {η : ℚ // 0 < η}) : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ((η : ℚ) : ℝ) < vecDot ξ (matVecMul ((volume (cube (latticePt m' z) m')).toReal⁻¹ •
        μ ω (cube (latticePt m' z) m')) ξ) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((x - ε) * N) ≤
        cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ Book.Ch02.vecNorm
          (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^ p := by
    obtain ⟨c, E, C₁, N₀, hc, hev⟩ := hev η (by exact_mod_cast η.2)
    let b (N : ℕ) : ℝ := if h : 2 ≤ (N : ℤ) then
      c / 2 * ((N : ℝ) + 3) ^ (-E) * (inviscidStructureFn M e' p N h).toReal else 0
    have hb (k : ℕ) : b (k + 2) = c / 2 * (((k : ℝ) + 2) + 3) ^ (-E) *
        (inviscidStructureFn M e' p (k + 2) (by omega)).toReal := by
      refine (dite_eq_left (by push_cast; omega)).trans ?_
      push_cast
      rfl
    have hcore := H₁ γ hγ hle.1 M hM hrot μ hμ (fun N ↦ lowCellsOf (-(N : ℤ)) m' z) m' z hU p η C₁ b
      (max N₀ 2) hp.le
      (fun N hN ↦ ⟨lowCellsOf_finite (hev N (le_of_max_le_left hN)).1 z, fun y hy ↦
        (Cells.cube_subset_of_mem (hev N (le_of_max_le_left hN)).1 hy (Cells.latticePt_mem_cube _ y)).trans hU⟩)
      fun N hN ↦ ?_
    · filter_upwards [hcore] with ω hω ξ hξ hη ε hε
      have h := eventually_rpow_le_mul (E := E) (half_pos hc) (fun k ↦ (hS ((k : ℤ) + 2) (by omega)).2) hx hε
      have h' : ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((x - ε) * N) ≤ b N := by
        rw [← map_add_atTop_eq_nat 2, eventually_map]
        filter_upwards [h] with k hk
        rw [hb]
        push_cast
        exact hk
      filter_upwards [h', hω] with N h1 h2 using h1.trans (h2 ξ hξ hη)
    · have h2 : 2 ≤ (N : ℤ) := by exact_mod_cast le_of_max_le_right hN
      have hl : -(N : ℤ) + 2 ≤ 0 := by omega
      obtain ⟨-, h0, htop⟩ := hS N h2
      have hlim := H₂ γ hγ hle.2.1 M hM hrot e' he p hp 0 (-(N : ℤ)) hl
      simp only [zero_sub, neg_neg] at hlim
      filter_upwards [hlim.eventually_const_lt (ENNReal.half_lt_self h0.ne' htop.ne),
        (hev N (le_of_max_le_left hN)).2 hl] with ν hν ⟨G, hG, hGb⟩
      refine ⟨G, hG, fun ω hω ξ hξ hη ↦ ?_⟩
      have h3 := (mul_le_mul' le_rfl hν.le).trans (hGb ω hω ξ hξ hη.le)
      have hav : 0 ≤ cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ Book.Ch02.vecNorm
          (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) ξ) ^ p :=
        div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _) (Nat.cast_nonneg _)
      rw [← ENNReal.ofReal_toReal (ENNReal.div_lt_top htop.ne two_ne_zero).ne, ENNReal.toReal_div,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hav] at h3
      refine ((dite_eq_left h2).trans_le (le_of_eq ?_)).trans h3
      rw [ENNReal.toReal_ofNat]
      ring
  filter_upwards [ae_all_iff.2 key] with ω hω ξ hξ hpos
  have hY : 0 < vecDot ξ (matVecMul ((volume (cube (latticePt m' z) m')).toReal⁻¹ •
      μ ω (cube (latticePt m' z) m')) ξ) := by
    rw [quenched_vecDot_smul]
    exact mul_pos (Zero.qizero_volume_inv_pos _ _) hpos
  obtain ⟨η, hη₀, hηY⟩ := exists_rat_btwn hY
  exact hω ⟨η, by exact_mod_cast hη₀⟩ ξ hξ hηY

end ScalarMultifractal.Pressure.Almost
