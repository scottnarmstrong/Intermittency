module
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.annealedExponent
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import LagrangianIntermittency.Frozen.Defs.inviscidAnnealedExponent

import LagrangianIntermittency.Ext.Floor.Main.Exponents
import LagrangianIntermittency.Ext.Floor.Main.InviscidCell
import LagrangianIntermittency.Ext.Floor.Main.Moments
import LagrangianIntermittency.Floor.Face.Cell
import LagrangianIntermittency.Floor.Range.Bound
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Similarity.Share.Average
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Variance.Main.Large
import IntermittentField.Variance.Main.Middle
import IntermittentField.Zero.Corollaries.Average

/-! # `annealedExponent_growth_and_inviscid_floor`

Source: *Lagrangian intermittency*, sections/01-statements.tex:330-344, sections/06-floor.tex:214-228. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.Provider

noncomputable section

/-- Proposition 3.16(b,c). A single calibration gives the growth bound for the viscous exponent
and the two regularity bounds and growth bound for the inviscid exponent. Integrability of the
underlying viscous and inviscid cell moments certifies the expectations. -/
theorem annealedExponent_growth_and_inviscid_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS γ₂ c C : ℝ,
      1 ≤ Creg ∧ 0 < γ₂ ∧ γ₂ ≤ γSS ∧ γSS ≤ 1 / 32 ∧ 0 < c ∧ 1 ≤ C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
      let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
      let p₀ : ℝ := (Creg * γ * Real.log 3)⁻¹
      let A : ℝ → EReal := fun p ↦
        ((p - max (Creg * Real.sqrt γ * p) (Creg * Real.log 3 / 2 * γ * p ^ 2) : ℝ) : EReal)
      let B : EReal := (((2 * Creg * γ * Real.log 3)⁻¹ : ℝ) : EReal)
      let G : ℝ → EReal := fun p ↦
        ((c * Mγ * Real.log (p / Mγ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) : ℝ) : EReal)
      (∀ (p : ℝ), 0 < p → ∀ m n : ℤ, n + 2 ≤ m →
        Integrable (cellGradientSum M p m n ξ) M.P.toMeasure) ∧
      (γ ≤ γ₂ →
        (∀ n : ℤ, ∀ p : ℝ, C * Mγ ≤ p → G p ≤ annealedExponent M p n ξ) ∧
        (∀ p : ℝ, 0 < p → ∀ N : ℕ, 2 ≤ N →
          haveI := neZero_of_model M
          Integrable (fun ω ↦ cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
            ((3 : ℝ) ^ (-(N : ℤ)) * Book.Ch02.vecNorm
              (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ)) ^ p)
            M.P.toMeasure) ∧
        (∀ (p : ℝ) (hp : 0 < p), p < 2 / (Creg * γ * Real.log 3) →
          A p ≤ inviscidAnnealedExponent M hd p hp ξ hξ) ∧
        (∀ (p : ℝ) (hp : 0 < p), p₀ ≤ p →
          B ≤ inviscidAnnealedExponent M hd p hp ξ hξ) ∧
        (∀ (p : ℝ) (hp : 0 < p), C * Mγ ≤ p →
          G p ≤ inviscidAnnealedExponent M hd p hp ξ hξ)) :=
  by
    obtain ⟨γvis, c, C, hγvis, _, hc, hC, Htail⟩ := floorMain_viscous_tail d hd cstar hcstar
    obtain ⟨Creg, γSS, γreg, hCreg, hγSS, hγ32, hγreg, Hreg⟩ :=
      floorMain_inviscid_regular_exponents d hd cstar hcstar
    obtain ⟨γmat, hγmat, Hmat⟩ := floorMain_inviscid_cell d hd cstar hcstar
    let γ₂ := min γvis (min γSS (min γreg γmat))
    refine ⟨Creg, γSS, γ₂, c, C, hCreg, by dsimp [γ₂]; positivity,
      (min_le_right _ _).trans (min_le_left _ _), hγ32, hc, hC, ?_⟩
    intro γ hγ hγle M hM hrot ξ hξ Mγ p₀ A B G
    refine ⟨fun p hp m n hnm ↦ floorMain_viscous_integrable M ξ hξ hp hnm, ?_⟩
    intro hγ₂
    have := neZero_of_model M
    have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    obtain ⟨hγv, -, hγr, hγm⟩ : γ ≤ γvis ∧ γ ≤ γSS ∧ γ ≤ γreg ∧ γ ≤ γmat := by
      simpa only [γ₂, le_min_iff] using hγ₂
    have hMat := Hmat γ hγ hγm M hM hrot ξ hξ
    obtain ⟨hA, hB⟩ := Hreg γ hγ hγle hγr M hM hrot ξ hξ
    have hg₀ {w : Vec d} (x : ℤ) :
        0 ≤ (3 : ℝ) ^ x * Book.Ch02.vecNorm w :=
      mul_nonneg (by positivity) (Book.Ch02.vecNorm_nonneg _)
    refine ⟨?_, ?_, hA, hB, ?_⟩
    · intro n p hpC
      let β : ℝ := c * Mγ * Real.log (p / Mγ) ^ ((1 : ℝ) / ((d : ℝ) - 1))
      have hMγ : 0 < Mγ := by dsimp [Mγ]; positivity
      have hp : 0 < p := (mul_pos (zero_lt_one.trans_le hC) hMγ).trans_le hpC
      obtain ⟨Nstar, hNstar, H⟩ := Htail γ hγ hγv p hpC
      refine lirange_le_liminf n _ β fun ε hε ↦ ⟨3 * (d : ℝ) ^ p, by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop (n + (Nstar : ℤ))] with m hm
      have hdepth : (Nstar : ℤ) ≤ m - n := by omega
      have hnm : n + 2 ≤ m := by omega
      let S := cellIndex d n (m - 2)
      let g (y : S) (ω : ℤ → ShellField d) :=
        (3 : ℝ) ^ (-(m - n)) * Book.Ch02.vecNorm
          (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)
      have hgm (y : S) : AEMeasurable (g y) M.P.toMeasure :=
        (liratio_aemeasurable_cubeMatrix_norm M m n (latticePt n y) ξ
          (crvar2_cell_subset_zero hnm y.2).2).const_mul _
      have hN : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := Int.cast_nonneg (by omega)
      have hα : 0 ≤ ((m - n : ℤ) : ℝ) * Real.log 3 := by positivity
      refine (crvar2_lintegral_avg_le (finite_cellIndex d n (m - 2)) (zcor_cellIndex_nonempty (by omega))
        (F := fun y ω ↦ g y ω ^ p) (fun y ↦ (hgm y).pow_const _) (fun y ω ↦ Real.rpow_nonneg (hg₀ _) _)
        (fun y ↦ floorMain_moment_of_tail (hgm y) (fun _ ↦ hg₀ _) hd₀.le hp
          (Eventually.of_forall fun ω ↦ by
            simpa only [g, hξ, mul_one] using liface_cellGradient_le M hnm y.2 ω ξ)
          (H M hM hrot ξ hξ m n hdepth y y.2))).trans ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      nlinarith only [mul_nonneg hε.le hα]
    · intro p hp N hN
      let n := -(N : ℤ)
      have hn : n + 2 ≤ 0 := by dsimp [n]; omega
      refine Share.integrable_cellAvg (P := M.P.toMeasure) (finite_cellIndex d n (-2))
        (F := fun y ω ↦ ((3 : ℝ) ^ n * Book.Ch02.vecNorm
          (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)) ^ p) fun y hy ↦ ?_
      obtain ⟨hgm, hmax, _⟩ := hMat n hn y hy
      refine Integrable.mono' (integrable_const ((d : ℝ) ^ p))
        (hgm.pow_const p).aestronglyMeasurable (hmax.mono fun ω hω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg₀ n) _)]
      exact Real.rpow_le_rpow (hg₀ n) hω hp.le
    · intro p hp hpC
      let β : ℝ := c * Mγ * Real.log (p / Mγ) ^ ((1 : ℝ) / ((d : ℝ) - 1))
      obtain ⟨Nstar, hNstar, H⟩ := Htail γ hγ hγv p hpC
      refine floorMain_inviscid_le_of_moment M hd hp ξ hξ (K := 3 * (d : ℝ) ^ p) (by positivity) ?_
      filter_upwards [eventually_ge_atTop Nstar] with N hN
      let n := -(N : ℤ)
      have hn : n + 2 ≤ 0 := by dsimp [n]; omega
      let S := cellIndex d n (-2)
      let g (y : S) (ω : ℤ → ShellField d) :=
        (3 : ℝ) ^ n * Book.Ch02.vecNorm
          (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)
      let t := β * N * Real.log 3
      have hdata (y : S) := hMat n hn y y.2
      have htail (y : S) : M.P.toMeasure {ω | d * Real.exp (-(t / p)) < g y ω} ≤
          ENNReal.ofReal (2 * Real.exp (-t)) := by
        refine (hdata y).2.2 _ _ fun ν ↦ ?_
        let Mν := { M with nu := ν.1, nu_pos := ν.2 }
        have hb := H Mν hM hrot ξ hξ 0 n (by dsimp [n]; omega) y (by simpa only [zero_sub] using y.2)
        simpa only [t, n, zero_sub, neg_neg, Int.cast_natCast] using hb
      have he : -β * N * Real.log 3 = -t := by dsimp [t]; ring
      rw [he]
      exact crvar2_lintegral_avg_le (finite_cellIndex d n (-2)) (zcor_cellIndex_nonempty (by omega))
        (F := fun y ω ↦ g y ω ^ p) (fun y ↦ (hdata y).1.pow_const _) (fun y ω ↦ Real.rpow_nonneg (hg₀ _) _)
        (fun y ↦ floorMain_moment_of_tail (hdata y).1 (fun _ ↦ hg₀ _) hd₀.le hp (hdata y).2.1 (htail y))

end

end LagrangianIntermittency.Provider
