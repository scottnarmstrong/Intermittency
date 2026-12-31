module

public import IntermittentField.Signed.NinthProof.Event
public import IntermittentField.Frozen.integral_inviscidCellMatrix
import IntermittentField.Signed.NinthId.Cell

/-!
# The constancy event has probability less than one

`sections/07-inviscid.tex:300-301`. On the event that `u⁰₀[e]` is constant on `A_*`, `𝔹^{(0,0)}_{A_*} e = 0`
(`cnid_cellMatrix_of_const`), while `E[e · 𝔹^{(0,0)}_{A_*} e] = b ≥ 3/4` for a unit vector `e`
(`integral_inviscidCellMatrix`).
-/

public section

open MeasureTheory Homogenization Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

/-- **`ℙ(u⁰₀[e] constant on A_*) < 1`** for a unit vector `e` (`01-statements.tex:213-215`). -/
theorem cnproof_prob_lt_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, vecDot e e = 1 →
        M.P.toMeasure {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a} < 1 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, hnm⟩ := cnproof_nullMeasurable d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hcell⟩ := cnid_cellMatrix_of_const d hd cstar hcstar
  obtain ⟨C, γ₃, hC, hγ₃, hint⟩ := integral_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) γ₃, lt_min (lt_min hγ₁ hγ₂) hγ₃, fun γ hγ hle M hM hrot e he ↦ ?_⟩
  have h1 : γ ≤ γ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : γ ≤ γ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : γ ≤ γ₃ := hle.trans (min_le_right _ _)
  obtain ⟨hCγ, hb⟩ := hint γ hγ h3
  obtain ⟨b, hb1, hbij⟩ := hb M hM hrot
  have hb34 : 3 / 4 ≤ b := by
    have := (abs_le.1 (hb1.trans hCγ)).1
    linarith
  by_contra hge
  rw [not_lt] at hge
  set S := {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a} with hS
  have hnmS := hnm γ hγ h1 M hM hrot e
  have hS1 : M.P.toMeasure S = 1 := le_antisymm prob_le_one hge
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ S := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff₀ hnmS).2 hS1
  set g : (ℤ → ShellField d) → ℝ := fun ω ↦ ∑ i, ∑ j, e i * inviscidCellMatrix 0 0 (-2) ω i j * e j with hg
  have hgint : ∫ ω, g ω ∂M.P.toMeasure = b := by
    rw [hg, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (((hbij i j).1.const_mul (e i)).mul_const (e j))]
    have hc : ∀ i, ∑ j, e i * (b * (1 : Mat d) i j) * e j = b * (e i * e i) := fun i ↦ by
      simp [Matrix.one_apply, mul_comm, mul_left_comm]
    have hv : vecDot e e = ∑ i, e i * e i := rfl
    calc _ = ∑ i, ∑ j, e i * (b * (1 : Mat d) i j) * e j := Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finsetSum _ fun j _ ↦ (((hbij i j).1.const_mul (e i)).mul_const (e j))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_mul_const, integral_const_mul, (hbij i j).2]
      _ = b := by
          rw [Finset.sum_congr rfl fun i _ ↦ hc i, ← Finset.mul_sum, ← hv, he, mul_one]
  have hg0 : ∀ᵐ ω ∂M.P.toMeasure, g ω = 0 := by
    filter_upwards [hae, hcell γ hγ h2 M hM hrot e] with ω hω hc
    have := hc hω
    have h' := congrFun this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h'
    simp only [hg]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := h' i
    calc ∑ j, e i * inviscidCellMatrix 0 0 (-2) ω i j * e j
        = e i * ∑ j, inviscidCellMatrix 0 0 (-2) ω i j * e j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  rw [integral_congr_ae hg0, integral_zero] at hgint
  linarith

end IntermittentField
