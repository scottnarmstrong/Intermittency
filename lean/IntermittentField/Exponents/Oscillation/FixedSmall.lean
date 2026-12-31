module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Shared.OrthogonalHaar
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Inviscid.Limit.Solution

/-!
# Lemma 8.5, Step 1 for bounded depths (08:178)

For the finitely many depths `2 ≤ k ≤ K` the sum is bounded deterministically: `|𝔹_Q ξ| ≤ d² 3^k √d` for the cells in
`□_0` (`ivcells_entry_bound`), there are `3^{kd}` of them of volume `3^{-kd}`, and `𝒮⁰_p(k) ≥ (3/4)^p` (`exconv_face`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- (e.ex.fixed) for the depths `2 ≤ k ≤ K`, for the cells meeting any `W`: no restriction on `p`. -/
theorem exosc_fixed_shallow (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB → ∀ p : ℝ, 2 ≤ p → ∀ K : ℤ,
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ k : ℤ, ∀ hk2 : 2 ≤ k, ∀ _hk : k ≤ K, ∀ W : Set (Vec d),
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
            (cube (latticePt (-k) y) (-k) ∩ W).Nonempty},
          (3 : ℝ) ^ (-(k * d : ℤ)) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ^ p)
          ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e' p k (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, HA⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ2, h2, HFace⟩ := exconv_face d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle p hp K ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  set R : ℝ := ((d : ℝ) * d * ((3 : ℝ) ^ K * Real.sqrt d)) ^ p / (3 / 4) ^ p with hR
  have hR0 : 0 < R := by positivity
  refine ⟨R, hR0, fun M hM hrot e' ξ he' hξ k hk2 hkK W ↦ ?_⟩
  obtain ⟨α, -, hα⟩ := HA γ hγ (hle.trans (min_le_left _ _))
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω) :=
    ((hα M hM hrot).1).mono fun ω h ξ ↦ (h 0 ξ).1
  have hface := (HFace γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he' p hp).2 k (by omega)
  set Y := {y ∈ cellIndex d (-k) 0 |
    (cube (latticePt (-k) y) (-k) ∩ W).Nonempty} with hY
  set R0 : ℝ := (d : ℝ) * d * ((3 : ℝ) ^ K * Real.sqrt d) with hR0d
  have hR00 : 0 ≤ R0 := by positivity
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, ∑ᶠ y ∈ Y, (3 : ℝ) ^ (-(k * d : ℤ)) *
      vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ^ p ≤ R0 ^ p := by
    filter_upwards [hae] with ω hω
    have hYf : Y.Finite := exosc_finite_cellsIn k W
    have hterm : ∀ y ∈ Y, vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ≤ R0 := by
      intro y hy
      have hQ : cube (latticePt (-k) y) (-k) ⊆ cube 0 0 := by
        have h := hy.1
        rwa [← gndesc_cellIndex_eq (by omega : -k ≤ 0)] at h
      have h1 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ
      rw [hξ, mul_one] at h1
      refine h1.trans ((matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
        ((matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_))
      have h3K : ((3 : ℝ) ^ (-k))⁻¹ ≤ 3 ^ K := by
        rw [← zpow_neg, neg_neg]
        exact zpow_le_zpow_right₀ (by norm_num) hkK
      calc ∑ i, ∑ j, |inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω i j|
          ≤ ∑ _i : Fin d, ∑ _j : Fin d, ((3 : ℝ) ^ K * Real.sqrt d) := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (ivcells_entry_bound hω hQ i j).trans (by gcongr)
        _ = R0 := by simp [Finset.sum_const, hR0d, mul_assoc]
    have hcard : (Y.ncard : ℝ) * (3 : ℝ) ^ (-(k * d : ℤ)) ≤ 1 := by
      have hsub : Y.ncard ≤ (cellIndex d (-k) 0).ncard :=
        Set.ncard_le_ncard (fun y hy ↦ hy.1) (finite_cellIndex d _ 0)
      rw [TwoLevel.ncard_cellIndex_eq_pow (by omega)] at hsub
      have hsub' : (Y.ncard : ℝ) ≤ 3 ^ (d * (0 - -k).toNat) := by exact_mod_cast hsub
      have hkk : ((0 - -k).toNat : ℤ) = k := by omega
      calc (Y.ncard : ℝ) * (3 : ℝ) ^ (-(k * d : ℤ)) ≤ 3 ^ (d * (0 - -k).toNat) * (3 : ℝ) ^ (-(k * d : ℤ)) := by gcongr
        _ = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          have : ((d * (0 - -k).toNat : ℕ) : ℤ) + -(k * d : ℤ) = 0 := by push_cast; rw [hkk]; ring
          rw [this]; simp
    rw [finsum_mem_eq_finite_toFinset_sum _ hYf]
    calc ∑ y ∈ hYf.toFinset, (3 : ℝ) ^ (-(k * d : ℤ)) *
          vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ^ p
        ≤ ∑ _y ∈ hYf.toFinset, (3 : ℝ) ^ (-(k * d : ℤ)) * R0 ^ p :=
          Finset.sum_le_sum fun y hy ↦ by
            have := hterm y (hYf.mem_toFinset.1 hy)
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vecNorm_nonneg _) this hp0.le) (by positivity)
      _ = (Y.ncard : ℝ) * (3 : ℝ) ^ (-(k * d : ℤ)) * R0 ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card Y hYf]; ring
      _ ≤ R0 ^ p := by
          calc _ ≤ 1 * R0 ^ p := by gcongr
            _ = _ := one_mul _
  calc ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ Y, (3 : ℝ) ^ (-(k * d : ℤ)) *
          vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ^ p) ∂M.P.toMeasure
      ≤ ∫⁻ _ω, ENNReal.ofReal (R0 ^ p) ∂M.P.toMeasure :=
        lintegral_mono_ae (hpt.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (R0 ^ p) := by simp
    _ = ENNReal.ofReal R * ENNReal.ofReal ((3 / 4 : ℝ) ^ p) := by
        rw [← ENNReal.ofReal_mul hR0.le, hR]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal R * inviscidStructureFn M e' p k (by omega) := by gcongr

/-- (e.ex.fixed) for `2 ≤ k ≤ 4`: no restriction on `p`. -/
theorem exosc_fixed_small (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB → ∀ p : ℝ, 2 ≤ p →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ k : ℤ, ∀ hk2 : 2 ≤ k, ∀ _hk4 : k ≤ 4,
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
            (cube (latticePt (-k) y) (-k) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
          (3 : ℝ) ^ (-(k * d : ℤ)) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ) ^ p)
          ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e' p k (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γB, hγB, H⟩ := exosc_fixed_shallow d hd cstar hcstar
  refine ⟨γB, hγB, fun γ hγ hle p hp ↦ ?_⟩
  obtain ⟨C, hC, H'⟩ := H γ hγ hle p hp 4
  exact ⟨C, hC, fun M hM hrot e' ξ he' hξ k hk2 hk4 ↦ H' M hM hrot e' ξ he' hξ k hk2 hk4 _⟩

end IntermittentField
