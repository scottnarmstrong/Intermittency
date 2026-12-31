module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Exponents.Second.Step
import IntermittentField.Frozen.structureFn_eq_structureFunction
import QuenchedIntermittency.Ext.UpdB.Extended.WindowMoments
import QuenchedIntermittency.Ext.Window.DirectionMoment

/-! # The mean of the maximal observables, by the running maximum

`sections/12-order.tex:88` (Step 3 for the window moments) and `:513` (Step 8.4, the event `B₄`): no molecular
condition is needed. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

/-- The mean of the maximal observables of a coordinate direction (Step 3 for the window moments), by the running
maximum of the structure functions in one direction. -/
theorem exists_flatObservable_mean_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C Cδ : ℝ, 1 ≤ C ∧ 1 ≤ Cδ ∧ ∀ Λ : ℝ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ Λ * γ ^ (-(1 / 2 : ℝ)) → ∀ n s top : ℤ, n + 2 ≤ s → s ≤ top →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ T : ℝ≥0∞,
      (∀ (k : ℤ) (hk : n + 2 ≤ k), k ≤ s → structureFn M e' p k n hk ≤ 2 * T) →
      ∀ (i : Fin d) (v : Window d), v.scale = s →
        (∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top v ω ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C ^ p) * T := by
  obtain ⟨C, Cδ, _, _, _, hC, hCδ, -, -, -, H⟩ := orderStep3_windowMoments_fixedOrder d hd ⟨hcstar.1, hcstar.2⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨C * d * 2, Cδ, by nlinarith, hCδ, fun Λ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H κ hκ 1 le_rfl Λ
  refine ⟨γ₀, hγ₀.1, ?_⟩
  intro γ hγ hle M hM hR p hp hpΛ n s top hs htop e' he' T hT i v hv
  have hp0 : 0 ≤ p := by linarith
  have hh : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hi := extwo_vecNorm_single i
  refine (H γ ⟨hγ, hle⟩ p ⟨by linarith, by simpa using hpΛ⟩ M hM hR _ hh n _ hi v (hv ▸ hs) top
    (hv ▸ htop)).1.trans ?_
  have hsup : (Finset.Icc (n + 2) v.scale).sup
      (structureFunction M n (Pi.single i 1) (Pi.single i 1) p) ≤ ENNReal.ofReal ((d : ℝ) ^ p) * (2 * T) := by
    refine Finset.sup_le fun k hk ↦ ?_
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.1 hk
    rw [← structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hle.trans hγ₀.2⟩ M hM hR n _ _ hi hi p hp
      k hk₁]
    exact (qwindow_structureFn_direction_le_of_one_le hd hcstar M hM hR (by linarith only [hp]) hk₁ he' hi).trans
      (mul_le_mul' le_rfl (hT k hk₁ (hv ▸ hk₂)))
  refine (mul_le_mul' le_rfl hsup).trans ?_
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ p) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le one_le_two (by linarith only [hp]))
  rw [Real.mul_rpow (by positivity) zero_le_two, Real.mul_rpow (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))

end QuenchedIntermittency.OrderLocalWindow
