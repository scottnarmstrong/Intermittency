module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.Upd.Bounded.CellMoment
import QuenchedIntermittency.Ext.Upd.Bounded.ExpTail
import QuenchedIntermittency.Ext.UpdB.ShellBounds.AnnularRates
import QuenchedIntermittency.Ext.UpdB.Shells.DivFormTails
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Structure function rates of bounded divergence-form shells

Step C3 of `sections/13-bshells.tex` (lines 299–300): the rates in Theorem 3.23(a). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- Theorem 3.23(a), the rates (`01-statements.tex:418–420`): Theorem 3.22(a) holds for laws with bounded
divergence-form shells with constant `M₁` and the bound `C(1+M₁)Λ√log(2+Λ)`. -/
theorem divForm_shells_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ M1 : ℝ, 0 < M1 → ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M1) →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (p : ℝ), 2 ≤ p → ∀ (m n : ℤ) (hmn : n + 2 ≤ m) (e' : Vec d),
        Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) ≤
          ((C * (1 + M1) * Λ * Real.sqrt (Real.log (2 + Λ)) : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M1) * Λ * Real.sqrt (Real.log (2 + Λ)) : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hrate⟩ := shell_rates_of_annular_tail d hd cstar hcstar
  obtain ⟨_, _, _, _, _, C₈, C₁₀, c₄, c₅, c₇, _, _, _, _, _, _, _, hC₈, hC₁₀, hc₄, _, hc₅, _, hc₇, _,
    htail⟩ := divForm_cell_annulus_tail d hd cstar hcstar
  let C₉ := max C₈ (max (2 * A / c₄) (1 / c₅))
  have hC₉ : 1 ≤ C₉ := hC₈.trans (le_max_left _ _)
  obtain ⟨C, hC, hrate⟩ := hrate C₁₀ C₉ hC₁₀ (by linarith)
  refine ⟨C, hC, fun M1 hM1 Λ hΛ ↦ ?_⟩
  have hlog := one_le_log_two_add hΛ
  let L := Real.sqrt (Real.log (2 + Λ))
  have hL : 1 ≤ L := Real.one_le_sqrt.2 hlog
  obtain ⟨g, hg, htail⟩ := htail M1 hM1
  let δ := c₇ / (2 * (A * Λ))
  have hδ : 0 < δ := by positivity
  refine hrate 1 one_pos le_rfl M1 hM1 Λ hΛ L hL (fun j ↦ IsDivFormShell j M1) (fun _ hj ↦ hj.1)
    (min g (δ ^ 2)) (by positivity) ?_
  intro γ hγ hle M hM hrot hdiv i K hK hK'
  rw [one_mul] at hK'
  obtain ⟨-, -, -, htail⟩ := htail γ hγ (hle.trans (min_le_left _ _)) M hM hrot hdiv
  have hK₁ : C₉ * (1 + M1) ≤ K :=
    le_trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL) hK
  have hK₂ : C₉ ≤ K := (le_mul_of_one_le_right (by linarith) (by linarith)).trans hK₁
  refine (htail 0 i K (le_trans (by gcongr; exact le_max_left _ _) hK₁) hK').trans
    (ENNReal.ofReal_le_ofReal (two_exp_neg_le (by linarith) ?_ ?_))
  · have hpow : Λ ≤ (3 : ℝ) ^ (c₅ * K ^ 2 / (1 + M1) ^ 2) := by
      have h₁ : Real.log (2 + Λ) ≤ c₅ * K ^ 2 / (1 + M1) ^ 2 := by
        have h₅ : 1 ≤ c₅ * C₉ := (div_le_iff₀' hc₅).1 ((le_max_right _ _).trans (le_max_right _ _))
        rw [le_div_iff₀ (by positivity)]
        calc
          _ = L ^ 2 * (1 + M1) ^ 2 := by rw [Real.sq_sqrt (by linarith)]
          _ ≤ c₅ * C₉ * C₉ * (L ^ 2 * (1 + M1) ^ 2) :=
            le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h₅ hC₉)
          _ = c₅ * (C₉ * ((1 + M1) * L)) ^ 2 := by ring
          _ ≤ _ := by gcongr
      have h₂ : 1 ≤ Real.log 3 := by
        simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using one_le_log_two_add le_rfl
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h₃ := (Real.log_le_iff_le_exp (by linarith)).1
        (h₁.trans (le_mul_of_one_le_left (by linarith) h₂))
      linarith
    have hK₀ : 0 ≤ K := by linarith
    have h₄ : 2 * A ≤ c₄ * K :=
      (div_le_iff₀' hc₄).1 (((le_max_left _ _).trans (le_max_right _ _)).trans hK₂)
    calc
      _ = 2 * A * K * Λ := by ring
      _ ≤ c₄ * K * K * (3 : ℝ) ^ (c₅ * K ^ 2 / (1 + M1) ^ 2) := by gcongr
      _ = _ := by ring
  · rw [div_one, ← mul_assoc]
    refine linear_rate_le_div (by positivity) hγ hK' ?_
    exact (le_div_iff₀' (by positivity)).1
      ((Real.sqrt_le_left hδ.le).2 (hle.trans (min_le_right _ _)))

end QuenchedIntermittency
