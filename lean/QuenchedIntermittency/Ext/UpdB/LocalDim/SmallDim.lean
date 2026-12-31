module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Exponents.Second.Pass2.Integrate
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Zero.Cells.Seq
import QuenchedIntermittency.Ext.UpdB.LocalDim.Balls
import QuenchedIntermittency.Ext.UpdB.LocalDim.InteriorRate
import QuenchedIntermittency.Ext.UpdB.LocalDim.LargeCell
import QuenchedIntermittency.Ext.UpdB.LocalDim.SmallPoint
import QuenchedIntermittency.Frozen.exponents_one_realization
import QuenchedIntermittency.Frozen.inviscidExponent_spec
import QuenchedIntermittency.Lower.Cells.Index

/-! # A point of small dimension, almost surely (Theorem 3.17, Step 6)

The hypotheses of `qidim_exists_point_le_of_max_rate` hold almost surely: null cell boundaries, the local lower rate
of Step 5, the upper rate of Theorem 3.3 at the order `t`, and (e.l.mass). The integrability of the
annealed averages at the orders of Theorem 3.15(c) is recorded here as well.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The averages which define the inviscid structure functions are integrable. -/
theorem qidim_integrable_cellAvg (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → ∀ N : ℤ, 2 ≤ N → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := inviscidStructureFn_eq d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot p hp N hN e' he ↦ ?_⟩
  have hfin : (cellIndex d (-N) (-2)).Finite :=
    Weighted.finite_cellIndex_window (by omega)
  obtain ⟨h₁, h₂⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he p hp 0 (-N) (by omega)
  have hmeas : AEMeasurable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
      Book.Ch02.vecNorm (matVecMul (matTranspose
        (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure := by
    refine gndesc_aemeasurable_cellAvg hfin fun y ↦ ?_
    have hsub := quenched_cellIndex_mono (d := d) (n := -N) (show (-2 : ℤ) ≤ 0 by norm_num) y.2
    exact (((gndesc_continuous_vecNorm_transpose e').measurable.comp_aemeasurable
      (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot 0 (-N) y
        (quenched_cells_subset (by omega) hsub)))).pow_const p
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)).1 (ne_of_lt (lt_of_eq_of_lt h₁ h₂))
  exact div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) p)
    (Nat.cast_nonneg _)

/-- (e.l.mass) for the slope energy measure (`11-large.tex:66`). -/
private theorem qidim_mass_bound {μω : VectorMeasure (Vec d) (Mat d)}
    (hpsd : ∀ E, MeasurableSet E → (μω E).PosSemidef) (ξ : Vec d) {C γ v : ℝ} (hC : 0 < C) (N : ℕ)
    (y : Fin d → ℤ) (h : v ≤ C * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * N) * vecDot ξ (matVecMul
      ((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal⁻¹ •
        μω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ξ)) :
    ENNReal.ofReal v ≤
      ENNReal.ofReal (C * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (((d : ℝ) + γ) * N)) *
        slopeEnergyMeasure ξ μω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) := by
  rw [qidim_slopeEnergyMeasure_apply hpsd ξ (measurableSet_cube _ _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
  have hV : (((3 : ℝ) ^ (-(N : ℤ))) ^ d)⁻¹ = (3 : ℝ) ^ ((d : ℝ) * N) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← Real.rpow_intCast]
    push_cast
    congr 1
    ring
  rw [quenched_vecDot_smul, TwoLevel.chain_volume_cube, hV, add_mul, Real.rpow_add (by norm_num)]
  ring

/-- The nested cells of Step 6 of the proof of Theorem 3.17 (`11-large.tex:64-73`) under a general lower bound
(`sections/12-order.tex:578`): almost surely, for every slope with positive energy on `A_*`, if the largest
coefficient has lower rate at least `b` on every cell of `A_*` with positive energy, then a point of `A_*` has lower
local dimension at most `d + γ - 2b`. -/
theorem qidim_exists_small_dim_of_max_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, 0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
        ∀ b : ℝ, (∀ (m' : ℤ) (z : Fin d → ℤ), cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
          0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
          (b : EReal) ≤ lowerLogRate (fun k ↦
            ⨆ y ∈ {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'},
              ENNReal.ofReal (Book.Ch02.vecNorm (matVecMul
                (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ)))) →
        ∃ x ∈ cube (0 : Vec d) (-2), MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤
          (((d : ℝ) + γ - 2 * b : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, H₁⟩ := quenched_as_B d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := qidim_energyMeasure_regular d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  filter_upwards [H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ,
    H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ] with ω h₁ ⟨hpsd, hnull⟩ ξ hpos b hb
  refine qidim_exists_point_le_of_max_rate (F := fun n y ↦ Book.Ch02.vecNorm
      (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)) hC (hnull ξ)
    (fun m' z hU hU₀ ↦ hb m' z hU ?_) ?_ ?_
  · rw [qidim_slopeEnergyMeasure_apply hpsd ξ (measurableSet_cube _ _)] at hU₀
    exact ENNReal.ofReal_pos.1 hU₀
  · filter_upwards [h₁] with N hN y hy
    refine qidim_mass_bound hpsd ξ hC N y ?_
    rw [Book.Ch02.vecNorm_sq_eq_vecNormSq]
    exact hN y hy ξ
  · rw [qidim_slopeEnergyMeasure_apply hpsd ξ (measurableSet_cube _ _)]
    exact ENNReal.ofReal_pos.2 hpos

/-- Step 6 of the proof of Theorem 3.17 (`11-large.tex:64-73`): for two orders in the common range, almost surely, for
every unit slope with positive energy on `A_*`, a point of `A_*` has lower local dimension at most `d + γ - 2b`. -/
theorem qidim_exists_small_dim (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ cflat : ℝ, 0 < γ₀ ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ P t ξP ξt : ℝ, 2 ≤ t → t < P → P ≤ cflat * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) →
      IsInviscidExponent M P ξP → IsInviscidExponent M t ξt →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
        ∃ x ∈ cube (0 : Vec d) (-2), MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤
          (((d : ℝ) + γ - 2 * ((ξP - ξt) / (P - t)) : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, c₁, hγ₁, hc₁, H₁⟩ := qidim_interior_lower_rate d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, hγ₂, hc₂, H₂⟩ := exponents_one_realization d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, H₃⟩ := qidim_exists_small_dim_of_max_rate d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) γ₃, min c₁ c₂, lt_min (lt_min hγ₁ hγ₂) hγ₃,
    lt_min hc₁ hc₂, fun γ hγ hle M hM hrot μ hμ P t ξP ξt ht htP hP hξP hξt ↦ ?_⟩
  simp only [le_min_iff] at hle
  have hx : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    refine (pos_of_mul_pos_right (a := min c₁ c₂) ?_ (lt_min hc₁ hc₂).le).le
    linarith only [hP, htP, ht]
  have hP₁ := hP.trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hx)
  have hP₂ := hP.trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hx)
  obtain ⟨hex, _, Hrate⟩ := H₂ γ hγ hle.1.2 M hM hrot
  filter_upwards [H₁ γ hγ hle.1.1 M hM hrot μ hμ P ξP (ht.trans htP.le) hP₁ hξP, Hrate μ hμ,
    H₃ γ hγ hle.2 M hM hrot μ hμ] with ω h₁ h₂ h₃ ξ hξ hpos
  have hrate := (h₂ t 1 ht (htP.le.trans hP₂) le_rfl
    (by linarith only [hP₂, htP, ht]) ξ hξ hpos).1
  rw [← (inviscidExponent_spec (hex t ht (htP.le.trans hP₂))).2 ξt hξt] at hrate
  exact h₃ ξ hpos _ fun m' z hU hU₀ ↦ qidim_secant_le_max_rate
    (F := fun n y ↦ Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ))
    hU (fun _ _ ↦ Book.Ch02.vecNorm_nonneg _) (by linarith only [ht]) htP (h₁ m' z hU ξ hξ hU₀)
    hrate.limsup_eq.le

end

end QuenchedIntermittency
