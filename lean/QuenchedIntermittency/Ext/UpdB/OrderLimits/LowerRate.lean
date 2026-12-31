module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Exponents.Quenched.Upper
import QuenchedIntermittency.Ext.UpdB.LocalDim.InteriorRate
import QuenchedIntermittency.Ext.UpdB.OrderLimits.LocalEvent
import QuenchedIntermittency.Zero.Limits.Lower
import QuenchedIntermittency.Zero.Limits.Ninth
import QuenchedIntermittency.Zero.Limits.Rates
import QuenchedIntermittency.Zero.Limits.Scale

/-! # The local lower rate at the orders `p ≤ Λ γ ^ (-1/2)`

§11, Step 8.5. The local lower events have summable failure probabilities, and they pass to zero
viscosity. Almost surely, on every cell of the central cube of scale `-2` and for every slope which
charges it, the average of `|B_Q ξ| ^ p` over the small cells of the cell has a lower logarithmic
rate at least the exponent of the inviscid structure function. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Zero
open scoped ENNReal

namespace QuenchedIntermittency

/-- The local lower rate from the window bound (B1), at one order `2 ≤ p ≤ Λ γ ^ (-1/2)`, for all
cells `U ⊆ □_{-2}` and all unit slopes of positive energy in `U`. -/
theorem order_lower_rate_of_window (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {cw : ℝ} (hcw : cw ∈ Set.Ioc 0 1) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ p ∈ Set.Icc 2 (Λ * γ ^ (-(1 / 2 : ℝ))), ∀ x : ℝ, IsInviscidExponent M p x →
      (∃ e' : Vec d, vecNorm e' = 1 ∧ ∃ kin : ℤ, ∀ N : ℕ, kin + 2 ≤ N →
        ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
        ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
        M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
          hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
        cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) → ∀ ξ : Vec d, vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
          (x : EReal) ≤ lowerLogRate fun k ↦ ENNReal.ofReal
            (cellAvg (lowCellsOf (-((k : ℤ) + 2)) m' z) fun y ↦ vecNorm (matVecMul
              (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ p) := by
  obtain ⟨C₁, H₁⟩ := order_local_lower_event d hd cstar hcstar hcw
  obtain ⟨γ₁, hγ₁, H₁⟩ := H₁ Λ hΛ
  obtain ⟨γ₂, hγ₂, H₂⟩ := qizero_lower_pt_at d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  rintro γ hγ hle M hM hrot μ hμ p hp x hx ⟨e', he, kin, hwin⟩
  have H₁ := H₁ γ hγ (hle.trans (min_le_left ..)) M hM hrot e' he p hp kin hwin
  have H₂ := H₂ γ hγ (hle.trans (min_le_right ..)) M hM hrot μ hμ
  refine ae_all_iff.2 fun m' ↦ ae_all_iff.2 fun z ↦ ?_
  by_cases hU : cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2)
  swap
  · exact Eventually.of_forall fun _ h ↦ absurd h hU
  have hU₀ := hU.trans (qizero_ninth_sub d)
  suffices h : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
      0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
      (x : EReal) ≤ lowerLogRate fun k ↦ ENNReal.ofReal
        (cellAvg (lowCellsOf (-((k : ℤ) + 2)) m' z) fun y ↦ vecNorm (matVecMul
          (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ p) by
    filter_upwards [h] with ω hω _ using hω
  refine order_ae_of_rational_levels m' z fun η hη ↦ ?_
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨c, E, N₀, hc, H⟩ := H₁ m' z hU (η / 2) (by positivity)
  have hcells (N : ℕ) (hN : N₀ ≤ N) : (lowCellsOf (-(N : ℤ)) m' z).Finite ∧
      ∀ y ∈ lowCellsOf (-(N : ℤ)) m' z, qizeroCell N y ⊆ cube (0 : Vec d) 0 :=
    ⟨lowCellsOf_finite (H N hN).1 z, fun y hy ↦ (qidim_subcell (H N hN).1 hy).trans hU₀⟩
  filter_upwards [H₂ _ m' z hU₀ e' he p η C₁ (fun N ↦ c * ((N : ℝ) + 3) ^ (-E)) N₀ hp.1 hη'
    (fun N ↦ by positivity) hcells fun N hN ↦ (H N hN).2] with ω hω ξ hξ hξη
  have hev := (tendsto_add_atTop_nat 2).eventually hω
  rw [← add_zero x]
  refine qizero_liminf_of_mul (E := E) (s := 0) (show 0 < c * (2 : ℝ) ^ (-p) by positivity) ?_
    (hx e' he).liminf_eq.ge
  filter_upwards [hev] with k hk
  have h := hk (by omega) ξ hξ hξη
  push_cast at h ⊢
  rw [zero_mul, Real.rpow_zero, mul_one, mul_right_comm]
  exact h

end QuenchedIntermittency
