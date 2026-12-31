module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MatrixChaos.Frozen.Defs.frobNorm
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import IntermittentField.Exponents.Existence.Cells
import IntermittentField.Exponents.Existence.Seq
import ScalarMultifractal.Growth.Directions.Inviscid
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Pressure.Exponent.Limit

/-!
# Convexity in the order, and independence of the direction

At each depth `p ↦ log₃ 𝒮⁰_p(N)` is convex on the orders `p > 0` (Hölder). If `N⁻¹ log₃ 𝒮⁰_p(N)` converges for one unit
vector `e'`, then it converges to the same limit for every unit vector, and so do the logarithms of the moments of
`|𝔹_Q e'|` and of the Frobenius norm of `𝔹_Q` (Lemma 6.4(b) of *The multifractal structure*): Step 2 of the proof of
Theorem 3.6(a) (`sections/06-pressure.tex:132`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Exponent

/-- At a fixed depth `p ↦ log₃ 𝒮⁰_p(N)` is convex on the orders `p > 0`. -/
theorem exists_convexOn_logb_inviscidStructureFn (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ConvexOn ℝ (Set.Ioi 0) fun p ↦ Real.logb 3 (inviscidStructureFn M e' p N hN).toReal := by
  obtain ⟨γ1, h1, H1⟩ := exexist_cells d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot e' he N hN ↦ ?_⟩
  obtain ⟨ι, _, _, g, h0, hg, heq⟩ := H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' N hN
  have hS (p : ℝ) (hp : 0 < p) := ((H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he p hp).2 N hN).2
  refine convexOn_iff_forall_pos.2 ⟨convex_Ioi 0, fun p hp q hq s t hs ht hst ↦ ?_⟩
  obtain rfl : t = 1 - s := by linarith
  have hr : 0 < s * p + (1 - s) * q := add_pos (mul_pos hs hp) (mul_pos ht hq)
  have h := exexistMom_convex g h0 hg hp hq hs (by linarith)
  rw [← heq, ← heq, ← heq] at h
  have h := exexist_log_convex hs (by linarith) (hS p hp) (hS q hq) (hS _ hr) h
  simp only [smul_eq_mul, Real.logb]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num)).le

/-- **Independence of the direction.** For `p ∈ [1, P]`, if `N⁻¹ log₃ 𝒮⁰_p(N) → ξ` for one unit vector `e₀`, then the
moments of `|𝔹_Qᵗ e'|`, of `|𝔹_Q e'|`, for every unit vector `e'`, and of `|𝔹_Q|_F` have the exponent `ξ`. -/
theorem exists_tendsto_logb_directions (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ e₀ : Vec d, Book.Ch02.vecNorm e₀ = 1 → ∀ ξ : ℝ,
      Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e₀ p (k + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 ξ) →
      (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 ξ) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (∫⁻ ω, ENNReal.ofReal
          (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) e' ω) ∂M.P.toMeasure).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 ξ)) ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (∫⁻ ω, ENNReal.ofReal
        (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦ frobNorm (inviscidCellMatrix 0
          (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ^ p) ∂M.P.toMeasure).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 ξ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := Growth.exists_inviscidStructureFn_directions d hd cstar hcstar P
  obtain ⟨γ2, h2, H2⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot p hp hpP e₀ he₀ ξ h ↦ ?_⟩
  have hd0 : (0 : ℝ) < d := by positivity
  set c : ℝ := min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans
    ((div_le_one hd0).2 (by exact_mod_cast (by omega : 1 ≤ d)))
  have hN : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hD := H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot p hp hpP
  have hV (e' : Vec d) (he : Book.Ch02.vecNorm e' = 1) :=
    (H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he p (by linarith)).2
  -- `c F ≤ X ≤ F` in the form of the comparison lemma
  have key {X F : ℝ≥0∞} (h1 : ENNReal.ofReal c * F ≤ X) (h2 : X ≤ F) (k : ℕ) :
      X ≤ ENNReal.ofReal (c⁻¹ * ((k : ℝ) + 2 + 3) ^ (0 : ℝ)) * F ∧
      F ≤ ENNReal.ofReal (c⁻¹ * ((k : ℝ) + 2 + 3) ^ (0 : ℝ)) * X := by
    rw [Real.rpow_zero, mul_one]
    constructor
    · refine h2.trans (le_mul_of_one_le_left zero_le ?_)
      rw [ENNReal.one_le_ofReal]
      exact (one_le_inv₀ hc0).2 hc1
    · calc F = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * F) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc0.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ _ := by gcongr
  have hF := tendsto_logb_div_of_comparable hN (inv_pos.2 hc0)
    (.of_forall fun k ↦ (hV e₀ he₀ ((k : ℤ) + 2) (by omega)).2)
    (.of_forall fun k ↦ (key (hD e₀ he₀ ((k : ℤ) + 2) (by omega)).2.2.2.2.1
      (hD e₀ he₀ ((k : ℤ) + 2) (by omega)).2.2.2.2.2.1 k).1)
    (.of_forall fun k ↦ (key (hD e₀ he₀ ((k : ℤ) + 2) (by omega)).2.2.2.2.1
      (hD e₀ he₀ ((k : ℤ) + 2) (by omega)).2.2.2.2.2.1 k).2) h
  have hFfin : ∀ᶠ k : ℕ in atTop, 0 < ∫⁻ ω, ENNReal.ofReal
      (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦ frobNorm (inviscidCellMatrix 0
        (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ^ p) ∂M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦ frobNorm (inviscidCellMatrix 0
        (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ^ p) ∂M.P.toMeasure < ⊤ :=
    .of_forall fun k ↦ ⟨(hV e₀ he₀ ((k : ℤ) + 2) (by omega)).2.1.trans_le
      (hD e₀ he₀ ((k : ℤ) + 2) (by omega)).2.2.2.2.2.1, (hD e₀ he₀ ((k : ℤ) + 2) (by omega)).2.2.2.1⟩
  refine ⟨fun e' he ↦ ⟨?_, ?_⟩, hF⟩
  · have hk (k : ℕ) := key (hD e' he ((k : ℤ) + 2) (by omega)).2.2.2.2.1
      (hD e' he ((k : ℤ) + 2) (by omega)).2.2.2.2.2.1 k
    exact tendsto_logb_div_of_comparable hN (inv_pos.2 hc0) hFfin (.of_forall fun k ↦ (hk k).2)
      (.of_forall fun k ↦ (hk k).1) hF
  · have hk (k : ℕ) := key (hD e' he ((k : ℤ) + 2) (by omega)).2.2.2.2.2.2.1
      (hD e' he ((k : ℤ) + 2) (by omega)).2.2.2.2.2.2.2 k
    exact tendsto_logb_div_of_comparable hN (inv_pos.2 hc0) hFfin (.of_forall fun k ↦ (hk k).2)
      (.of_forall fun k ↦ (hk k).1) hF

end ScalarMultifractal.Pressure.Exponent
