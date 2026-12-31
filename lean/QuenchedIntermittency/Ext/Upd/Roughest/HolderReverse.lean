module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.holderExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Oscillation.Sum.Linear
import QuenchedIntermittency.Ext.Upd.Roughest.Chaining
import QuenchedIntermittency.Ext.Upd.Roughest.Decay
import QuenchedIntermittency.Ext.Upd.Roughest.Main

/-! # The roughest-cell exponent is the Hölder exponent

The reverse inequality of Theorem 3.15(b), `sections/11-large.tex:16-20`, and
the complete clauses (a) and (b) on one event for all slopes.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

section

variable {d : ℕ} [NeZero d]

/-- On a realization with slope linearity, every positive exponent strictly
below the roughest-cell exponent is a Hölder exponent on the closed central ninth. -/
theorem qirough_holder_of_lt_exponent {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1)
    {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    {α : ℝ} (hα : 0 < α) (hs : (α : EReal) < roughestExponent ξ hξ ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closure (cube 0 (-2)), ∀ z ∈ closure (cube 0 (-2)),
      |inviscidSolution 0 ξ ω x - inviscidSolution 0 ξ ω z| ≤ K * ‖x - z‖ ^ α := by
  obtain ⟨C, hC, hdecay⟩ := qirough_cell_decay hξ hs
  refine qirough_holder_of_faceGrad (continuous_inviscidSolution 0 ξ ω) hα hC.le fun m hm y hy ↦ ?_
  obtain ⟨N, rfl⟩ : ∃ N : ℤ, m = -N := ⟨-m, (neg_neg m).symm⟩
  have hL : (0 : ℝ) < (3 : ℝ) ^ (-N) := by positivity
  have : Finite (cellIndex d (-N) (-2)) := finite_cellIndex d _ _
  rw [exosc_faceGrad_inviscid ξ hlin]
  have hsup := le_ciSup (f := fun y : cellIndex d (-N) (-2) ↦ Book.Ch02.vecNorm
    (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ))
      (Set.finite_range _).bddAbove ⟨y, hy⟩
  have h := (mul_le_mul_of_nonneg_left hsup hL.le).trans (hdecay N (by omega))
  have hp : (3 : ℝ) ^ (-α * (N : ℝ)) = ((3 : ℝ) ^ (-N)) ^ α := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hp] at h
  rw [Real.rpow_sub_one hL.ne', ← mul_div_assoc, le_div_iff₀ hL, mul_comm]
  exact h

/-- On a realization with slope linearity, the roughest-cell exponent of a
nonconstant solution is at most its Hölder exponent. -/
theorem qirough_exponent_le_holder {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1)
    {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    (hnc : ¬ ∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a)
    (hH : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ K : ℝ≥0,
      HolderOnWith K α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2)))) :
    roughestExponent ξ hξ ω ≤ (holderExponent ξ hξ ω hH : EReal) := by
  have hbdd : BddAbove {α : ℝ | 0 < α ∧ α ≤ 1 ∧ ∃ K : ℝ≥0,
      HolderOnWith K α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2)))} :=
    ⟨1, fun _ h ↦ h.2.1⟩
  have hpos : 0 < holderExponent ξ hξ ω hH := by
    obtain ⟨α, hα⟩ := hH
    exact hα.1.trans_le (le_csSup hbdd hα)
  by_contra! hlt
  obtain ⟨α, hα, hαs⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hα' : holderExponent ξ hξ ω hH < α := by exact_mod_cast hα
  have hα0 := hpos.trans hα'
  obtain ⟨K, hK, h⟩ := qirough_holder_of_lt_exponent hξ hlin hα0 hαs
  rcases le_or_gt α 1 with h1 | h1
  · let J : ℝ≥0 := ⟨K, hK⟩
    refine hα'.not_ge (le_csSup hbdd ⟨hα0, h1, J, fun x hx z hz ↦ ?_⟩)
    rw [edist_dist, edist_dist, Real.dist_eq, Real.coe_toNNReal _ hα0.le, dist_eq_norm,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le,
      ← ENNReal.ofReal_mul J.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h x hx z hz)
  · exact hnc (qirough_constant_of_holder_gt_one h1
      fun x hx z hz ↦ h x (subset_closure hx) z (subset_closure hz))

end

/-- Theorem 3.15(a),(b): on one conull event, for every unit slope, the order
bounds and the large-order limit, the regularity lower bound, the constant
case, and the equality of the roughest-cell and Hölder exponents of a
nonconstant solution. -/
theorem qirough_large_order_holder_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA Creg : ℝ, 0 < γA ∧ 1 ≤ Creg ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        0 ≤ roughestExponent ξ hξ ω ∧
        (∀ p : ℝ, 2 ≤ p →
          (p : EReal) * roughestExponent ξ hξ ω ≤ (p : EReal) - upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ∧
          (p : EReal) - upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤
            (p : EReal) * roughestExponent ξ hξ ω + ((d : ℝ) : EReal)) ∧
        Tendsto (fun p : ℝ ↦ upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
            ((p⁻¹ : ℝ) : EReal)) atTop (𝓝 (1 - roughestExponent ξ hξ ω)) ∧
        ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
        ((∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a) →
          roughestExponent ξ hξ ω = ⊤) ∧
        (∀ _hnc : ¬ ∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a,
          ∃ hH : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ K : ℝ≥0,
            HolderOnWith K α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2))),
          roughestExponent ξ hξ ω = (holderExponent ξ hξ ω hH : EReal) ∧
          holderExponent ξ hξ ω hH ≤ 1)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, Creg, h₁, hC, H₁⟩ := qirough_large_order_ae d hd cstar hcstar
  obtain ⟨γ₂, _, h₂, _, H₂⟩ := qirough_regular_ae d hd cstar hcstar.1
  refine ⟨min γ₁ γ₂, Creg, lt_min h₁ h₂, hC, fun γ hγ hγA M hM hrot ↦ ?_⟩
  filter_upwards [H₁ γ hγ (hγA.trans (min_le_left _ _)) M hM hrot,
    H₂ γ hγ (hγA.trans (min_le_right _ _)) M hM hrot] with ω hω hreg ξ hξ
  obtain ⟨hpos, horder, hlimit, hlow, hconst, hH, hle, hone⟩ := hω ξ hξ
  exact ⟨hpos, horder, hlimit, hlow, hconst, fun hnc ↦
    ⟨hH, (qirough_exponent_le_holder hξ (hreg ξ hξ).1 hnc hH).antisymm hle, hone⟩⟩

end QuenchedIntermittency
