module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import LagrangianIntermittency.Frozen.lagMaxStructureFn_fixed_upper
import LagrangianIntermittency.PathMoments.Quenched.BorelCantelli
import LagrangianIntermittency.PathMoments.Quenched.Limsup
import LagrangianIntermittency.PathMoments.Quenched.Lyapunov

/-! Proof of the theorem `LagrangianIntermittency.lagMaxStructureFn_quenched_limsup` (Corollary
3.3(c), `sections/09-path.tex:164-169`): Markov's inequality on the Corollary 3.3(a) at the orders
`q ∈ (ℚ ∩ [2, p♯]) ∪ {p♯}` and rational `η`, Borel–Cantelli over `m`, countable intersections, then
`p ↦ ‖·‖_{L^p}` nondecreasing and the limits `η ↓ 0`, `q ↓ p`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

/-- Corollary 3.3(c); see `LagrangianIntermittency.lagMaxStructureFn_quenched_limsup`. -/
theorem lagMaxStructureFn_quenched_limsup (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ᵐ ω ∂M.P.toMeasure,
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
        Filter.limsup (fun m : ℤ ↦
            ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
                quenchedLagMaxStructureFn M hd hγ p m n ξ ω) *
              ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop ≤
          ((γ * growthExponent d p * (1 + C / blockLength κ γ) : ℝ) : EReal) := by
  obtain ⟨cs, C, hcs, hcs1, hC, hup⟩ :=
    LagrangianIntermittency.lagMaxStructureFn_fixed_upper d hd cstar hcstar κ hκ
  refine ⟨cs, C, hcs, hcs1, hC, fun R ↦ ?_⟩
  obtain ⟨γR, hγR, hγR32, hupR⟩ := hup R
  refine ⟨γR, hγR, hγR32, fun γ hγ hγle M hM hRot ξ hξ ↦ ?_⟩
  set h : ℝ := (blockLength κ γ : ℝ) with hh
  set ps : ℝ := cs * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) with hps
  let T : Set ℝ := {q | 2 ≤ q ∧ q ≤ ps ∧ ((∃ r : ℚ, (r : ℝ) = q) ∨ q = ps)}
  have hTc : T.Countable :=
    (((Set.countable_range ((↑) : ℚ → ℝ)).union (Set.countable_singleton ps))).mono
      fun q hq ↦ hq.2.2.imp (fun ⟨r, hr⟩ ↦ ⟨r, hr⟩) id
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hev : ∀ q ∈ T, ∀ n : ℤ, ∀ k : ℕ, ∀ᵐ ω ∂M.P.toMeasure,
      molecularRatio M.nu γ cstar (n + 2) ≤ R → ∀ᶠ m : ℤ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * quenchedLagMaxStructureFn M hd hγ q m n ξ ω ≤
        ENNReal.ofReal (Real.exp (Real.log ((C * Real.sqrt q) ^ q) +
          C / h * growthExponent d q * (1 / 2 * Real.log (1 + R)) +
          ((growthExponent d q + C / h * growthExponent d q + 1 / ((k : ℝ) + 1)) * γ) *
            (((m - n : ℤ) : ℝ) * Real.log 3))) := by
    intro q hq n k
    by_cases hR : molecularRatio M.nu γ cstar (n + 2) ≤ R
    · have hq0 : 0 < q := by linarith [hq.1]
      have hK : 0 < (C * Real.sqrt q) ^ q := by positivity
      have hA : 0 ≤ growthExponent d q := by unfold growthExponent; positivity
      have hh0 : 0 ≤ h := Int.cast_nonneg
        (Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _)))
      have hE : 0 ≤ C / h * growthExponent d q := by positivity
      have hη : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      filter_upwards [ljquen_ae_eventually_le M hd hcstar hγ hM ξ hK hA hE hη hR
        (fun m hm ↦ (hupR γ hγ hγle M hM hRot ξ hξ n m hm hR q hq.1 hq.2.1).1)] with ω hω _
      filter_upwards [hω] with m hm
      refine hm.trans (le_of_eq ?_)
      congr 1
      rw [show ∀ x y z : ℝ, Real.exp (x + y + z) = Real.exp x * Real.exp (y + z) from
        fun x y z ↦ by rw [add_assoc, Real.exp_add], Real.exp_log hK]
    · exact Filter.Eventually.of_forall fun ω hR' ↦ absurd hR' hR
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ q ∈ T, ∀ n : ℤ, ∀ k : ℕ,
      molecularRatio M.nu γ cstar (n + 2) ≤ R → ∀ᶠ m : ℤ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * quenchedLagMaxStructureFn M hd hγ q m n ξ ω ≤
        ENNReal.ofReal (Real.exp (Real.log ((C * Real.sqrt q) ^ q) +
          C / h * growthExponent d q * (1 / 2 * Real.log (1 + R)) +
          ((growthExponent d q + C / h * growthExponent d q + 1 / ((k : ℝ) + 1)) * γ) *
            (((m - n : ℤ) : ℝ) * Real.log 3))) :=
    (ae_ball_iff hTc).2 fun q hq ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hev q hq n k
  filter_upwards [hall] with ω hω p hp hpps n hn
  have hp0 : 0 < p := by linarith
  refine (ljquen_le_of_forall_order (T := T) (ps := ps)
    (g := fun q ↦ p / q * (γ * growthExponent d q * (1 + C / h))) hpps
    ⟨hp.trans hpps, le_rfl, Or.inr rfl⟩
    (fun q hq1 hq2 ↦ ⟨by linarith, hq2, Or.inl ⟨q, rfl⟩⟩) ?_ ?_).trans_eq ?_
  · unfold growthExponent
    fun_prop (disch := exact hp0.ne')
  · intro q hqT hpq
    have hq0 : 0 < q := hp0.trans_le hpq
    refine ljquen_le_of_forall_nat (a := p / q * (γ * growthExponent d q * (1 + C / h)))
      (b := p / q * γ) fun k ↦ ?_
    refine (ljquen_limsup_le_of_rpow n hp0 hpq
      (fun m ↦ ljquen_scaled_le_rpow M hM hcstar.1 hd hγ hp0 hpq m n ξ ω)
      (hω q hqT n k hn)).trans (le_of_eq ?_)
    congr 1
    ring
  · rw [div_self hp0.ne', one_mul]

end

end LagrangianIntermittency.Provider
