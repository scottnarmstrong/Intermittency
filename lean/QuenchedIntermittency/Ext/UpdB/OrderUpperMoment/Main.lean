module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Ext.Upd.Bounded.Samples
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.CellPower
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.ViscousProfile

/-! # The upper profile

Step 5 of the proof of the order theorem, Section 11 (`sections/12-order.tex:116–262`): the bound at
positive viscosity, and the passage `ν ↓ 0` at `m = 0`, `n = -N`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

/-- Step 5 of the proof of Theorem 3.19 (`12-order.tex:116–262`): the upper profile. For
`ε ∈ (0, 1/2)` and `0 < Λ₀ ≤ Λ₁` there are `C_+ ≥ 1` and `γ_p > 0` with `Λ₀γ_p^{−1/2} ≥ 2` such that
for `γ ≤ γ_p` and every law (the cell moments of `𝒮⁰_p`, and of `𝒮_p` at the model's viscosity, are
integrable), every `λ ∈ [Λ₀, Λ₁]`, `p = λγ^{−1/2}` and unit `e′`:
`𝒮_p(m;n) ≤ C_+^p 3^{(1+ε)Υ(λ)(m−n)}` for all `n + 2 ≤ m`, and `𝒮⁰_p(N) ≤ C_+^p 3^{(1+ε)Υ(λ)N}` for
all `N ≥ 2`. -/
theorem structureFn_upper_profile (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → Λ₀ ≤ Λ₁ →
    ∃ Cp : ℝ, 1 ≤ Cp ∧ ∃ γp : ℝ, 0 < γp ∧ 2 ≤ Λ₀ * γp ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γp →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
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
      ∀ t ∈ Set.Icc Λ₀ Λ₁,
        let p : ℝ := t * γ ^ (-(1 / 2 : ℝ))
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        let Υ : ℝ := strainProfile cstar ρ hρ t
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          (∀ (m n : ℤ) (hmn : n + 2 ≤ m), structureFn M e' p m n hmn ≤
            ENNReal.ofReal (Cp ^ p * (3 : ℝ) ^ ((1 + ε) * Υ * ((m : ℝ) - n)))) ∧
          ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' p N hN ≤
            ENNReal.ofReal (Cp ^ p * (3 : ℝ) ^ ((1 + ε) * Υ * N)) := by
  have : NeZero d := ⟨by omega⟩
  intro ε hε hε₁ Λ₀ Λ₁ hΛ₀ hΛ
  obtain ⟨γA, hγA, hsamples⟩ := structure_samples_integrable_and_limit d hd cstar hcstar
  obtain ⟨C, γ₁, hC, hγ₁, hbound⟩ :=
    OrderMoment.exists_structureFn_profile_le d hd cstar hcstar hε hε₁ hΛ₀ hΛ
  let γp : ℝ := min (min γA γ₁) ((Λ₀ / 2) ^ 2)
  have hγp : 0 < γp := lt_min (lt_min hγA hγ₁) (by positivity)
  refine ⟨C, hC, γp, hγp, OrderMoment.two_le_order hΛ₀ hγp (min_le_right _ _), ?_⟩
  intro γ hγ hle M hM hRot
  have hγ' : γ ≤ γA := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hγ'' : γ ≤ γ₁ := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  refine ⟨fun p hp N hN e' he ↦ ((hsamples γ hγ hγ' M hM hRot e' he p hp).2 N hN).1,
    fun p hp m n hmn e' he ↦ (hsamples γ hγ hγ' M hM hRot e' he p hp).1 m n hmn, ?_⟩
  intro t ht p ρ hρ Υ e' he
  have hp : 2 ≤ p := (OrderMoment.two_le_order hΛ₀ hγ (hle.trans (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_right ht.1 (Real.rpow_nonneg hγ.le _))
  refine ⟨fun m n hmn ↦ hbound γ hγ hγ'' M hM hRot t ht e' he m n hmn, fun N hN ↦ ?_⟩
  have := ivlim_neBot
  refine le_of_tendsto ((hsamples γ hγ hγ' M hM hRot e' he p hp).2 N hN).2
    (Eventually.of_forall fun ν ↦ ?_)
  have h := hbound γ hγ hγ'' { M with nu := ν.1, nu_pos := ν.2 } hM hRot t ht e' he 0 (-N) (by omega)
  rwa [show ((0 : ℤ) : ℝ) - ((-N : ℤ) : ℝ) = N by push_cast; ring] at h

end

end QuenchedIntermittency
