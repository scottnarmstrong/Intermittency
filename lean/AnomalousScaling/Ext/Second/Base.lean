module

public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Ext.Tree.StructureFloor
import AnomalousScaling.Fresh.Inner.Structure
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Block.Defect12.Pathwise

/-!
# The structure function at the smallest scale, for orders at least one

The positivity and finiteness of the structure function on the first scale `n + 2`
(AZ Proposition 3.8, used to start the almost-monotone induction), for every order `p ≥ 1`
below `γ^(-1/2)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Fresh
open scoped ENNReal

namespace AnomalousScaling.Second

/-- At the smallest scale the structure function is positive and finite, for orders `1 ≤ p ≤ γ^(-1/2)`. -/
theorem structureFunction_base_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
      ∀ p : ℝ, 1 ≤ p → p ≤ γ ^ (-(1 / 2 : ℝ)) →
        0 < structureFunction M n e e' p (n + 2) ∧ structureFunction M n e e' p (n + 2) < ⊤ := by
  obtain ⟨-, γ₀, C, hγ₀, hγ₀', hC, hinner⟩ := inner_smallest_scale d hd cstar hcstar
  obtain ⟨γ₁, hγ₁, hfloor⟩ := Fresh.exists_structureFunction_floor_of_one_le d hd hcstar
  refine ⟨min γ₀ γ₁, ⟨lt_min hγ₀ hγ₁.1, (min_le_left _ _).trans hγ₀'⟩, ?_⟩
  intro γ hγ hγle M hM hR n e e' he he' p hp hpγ
  obtain ⟨⟨-, hQ⟩, -⟩ := hinner γ hγ (hγle.trans (min_le_left _ _)) M hM hR
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine ⟨(ENNReal.ofReal_pos.2 (by positivity)).trans_le
    (hfloor hγ (hγle.trans (min_le_right _ _)) M hM hR (le_rfl : n + 2 ≤ n + 2) he he' hp), ?_⟩
  have hps : p * Real.sqrt γ ≤ 1 := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div] at hpγ
    exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).1 hpγ
  have hι : cellIndex d n (n + 2 - 2) = {0} := by
    rw [add_sub_cancel_right]
    exact cellIndex_self_eq_singleton d n
  have h0 : (0 : Fin d → ℤ) ∈ cellIndex d n (n + 2 - 2) := hι ▸ rfl
  have hcard : Nat.card (cellIndex d n (n + 2 - 2)) = 1 := by rw [hι]; simp
  rw [structureFunction_eq_cellAvg_of_pos M hR (le_rfl : n + 2 ≤ n + 2) he he'
    (zero_lt_one.trans_le hp)]
  have hQl : (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (n + 2 - 2)) fun y ↦ vecNorm
      (matVecMul (matTranspose (cellMatrix M.nu_pos (le_rfl : n + 2 ≤ n + 2) (z := 0) (z' := y)
        (by rw [sub_zero]; exact y.2) ω)) e') ^ p) ∂M.P.toMeasure) =
      ∫⁻ ω, ENNReal.ofReal (vecNorm
        (matVecMul (matTranspose (innerMatrix M.nu_pos (n + 2) 0 ω)) e') ^ p) ∂M.P.toMeasure := by
    refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_
    have hc := Block.blk_cellMatrix_child M.nu_pos n 0 le_rfl (by rw [sub_self]; exact h0) ω
    rw [show latticePt n (0 : Fin d → ℤ) = 0 by
      simp only [latticePt, Pi.zero_apply, Int.cast_zero]
      exact smul_zero _] at hc
    rw [cellAvg, finsum_eq_single _ ⟨0, h0⟩ fun y hy ↦ absurd (Subtype.ext (by
      simpa only [hι, Set.mem_singleton_iff] using y.2)) hy, hcard, Nat.cast_one, div_one]
    exact congrArg (fun A ↦ vecNorm (matVecMul (matTranspose A) e') ^ p) hc
  rw [hQl]
  exact (Fresh.inner_power_upper M (n + 2) he' hγ (zero_le_one.trans hC) hp0 hps (hQ (n + 2)).2).trans_lt
    ENNReal.ofReal_lt_top


private theorem log_one_add_ge_neg_two_abs {b : ℝ} (hb : |b| ≤ 1 / 4) :
    -2 * |b| ≤ Real.log (1 + b) := by
  have hb' := abs_le.mp hb
  have hpos : 0 < 1 + b := by linarith only [hb'.1]
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : 1 - (1 + b)⁻¹ = b / (1 + b) := by field_simp; ring
  rw [hinv] at hlog
  refine le_trans ?_ hlog
  rw [le_div_iff₀ hpos]
  rcases abs_cases b with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [h] <;> nlinarith only [hb'.1, hb'.2, hs]

/-- The logarithmic lower bound `log S_p(n + 2) ≥ -C p √γ` for orders `1 ≤ p`. -/
theorem structureFunction_base_log_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
      ∀ p : ℝ, 1 ≤ p → p ≤ γ ^ (-(1 / 2 : ℝ)) →
        0 < structureFunction M n e e' p (n + 2) ∧ structureFunction M n e e' p (n + 2) < ⊤ ∧
          -(C * p * Real.sqrt γ) ≤ Real.log (structureFunction M n e e' p (n + 2)).toReal := by
  obtain ⟨hmean, γ₀, C, hγ₀, hγ₀', hC, hinner⟩ := inner_smallest_scale d hd cstar hcstar
  obtain ⟨γ₁, hγ₁, hbase⟩ := structureFunction_base_of_one_le d hd hcstar
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min (min γ₀ γ₁) ((4 * C)⁻¹ ^ 2), ⟨lt_min (lt_min hγ₀ hγ₁.1) (by positivity),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hγ₀'⟩, 2 * C, by positivity, ?_⟩
  intro γ hγ hγle M hM hR n e e' he he' p hp hpγ
  have hγ' := hγle.trans (min_le_left _ _)
  obtain ⟨⟨hb, hQ⟩, -⟩ := hinner γ hγ (hγ'.trans (min_le_left _ _)) M hM hR
  obtain ⟨hS0, hStop⟩ := hbase γ hγ (hγ'.trans (min_le_right _ _)) M hM hR n e e' he he' p hp hpγ
  refine ⟨hS0, hStop, ?_⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hps : p * Real.sqrt γ ≤ 1 := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div] at hpγ
    exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).1 hpγ
  have hγs : C * Real.sqrt γ ≤ 1 / 4 := by
    have h := Real.sqrt_le_sqrt (hγle.trans (min_le_right _ _))
    rw [Real.sqrt_sq (by positivity)] at h
    have h4C : 0 < 4 * C := by positivity
    have hh := (le_div_iff₀ h4C).1 (show Real.sqrt γ ≤ 1 / (4 * C) by rwa [one_div])
    linarith only [hh]
  let l := n + 2
  have hβ : |betaAt M l| ≤ C * Real.sqrt γ := hb _
  have hβ' : |betaAt M l| ≤ 1 / 4 := hβ.trans hγs
  have hpos : 0 < 1 + betaAt M l := by linarith only [(abs_le.1 hβ').1]
  have hlow : ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤ structureFunction M n e e' p l :=
    (Fresh.inner_power_of_mean_le_ae M l hp he' (hQ l).1 (hmean M l M.nu M.nu_pos).2 hpos.le).trans
      (Fresh.inner_power_le_structureFunction_of_one_le M hR (le_rfl : n + 2 ≤ l) he he' hp)
  have hbnd : (1 + betaAt M l) ^ p ≤ (structureFunction M n e e' p l).toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hStop.ne).2 hlow
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le p)] using h
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos p) hbnd
  rw [Real.log_rpow hpos] at hlog
  have h₁ := mul_le_mul_of_nonneg_left (log_one_add_ge_neg_two_abs hβ') hp0
  have h₂ := mul_le_mul_of_nonneg_left hβ (show 0 ≤ 2 * p by positivity)
  nlinarith only [h₁, h₂, hlog]

end AnomalousScaling.Second
