module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Exponents.Second.Pass2.Limit
import IntermittentField.Frozen.isEnergyMeasure_properties

/-!
# Almost sure trace moments of the energy measure from the dissipation exponent

`sections/12-order.tex:67-115` (`01-statements.tex:85-94`): the trace moments of the cell averages
of the energy measure are controlled in mean by `d ^ q 𝒟_q(N)`. Their almost sure upper rates at one
order follow from the rate of `𝒟_q(N)`, and at all orders from the convexity of the exponent.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝔼 ⨍ (tr |Q|⁻¹ μ(Q)) ^ q ≤ d ^ q 𝒟_q(N)`. -/
private theorem lintegral_trace_le [NeZero d] (M : ABKModel d)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) {q : ℝ} (hq : 1 ≤ q)
    (N : ℤ) (hN : 2 ≤ N) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦ Matrix.trace
        (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
          μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ q) * dissipationMoment M μ q N hN := by
  rw [dissipationMoment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hpsd.mono fun ω hω ↦ ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (quenched_cellAvg_mono (finite_cellIndex d _ _) fun y ↦
    quenched_trace_le_sphere (NeZero.pos d)
      ((hω _ (measurableSet_cube _ _)).smul (inv_nonneg.2 ENNReal.toReal_nonneg)) hq)

private theorem trace_nonneg_ae {M : ABKModel d}
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (c : Vec d) (l : ℤ),
      0 ≤ Matrix.trace (((volume (cube c l)).toReal)⁻¹ • μ ω (cube c l)) :=
  hpsd.mono fun _ hω _ _ ↦
    ((hω _ (measurableSet_cube _ _)).smul (inv_nonneg.2 ENNReal.toReal_nonneg)).trace_nonneg

/-- The almost sure upper rates of the trace moments at all orders `q ∈ [1, P / 2]`. -/
theorem order_trace_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (P : ℝ) (ξ : ℝ → ℝ), 2 ≤ P → ConvexOn ℝ (Set.Icc 2 P) ξ →
      (∀ p ∈ Set.Icc 2 P, γ * p / 2 ≤ ξ p) →
      (∀ q ∈ Set.Icc 1 (P / 2), (∀ k : ℕ, 0 < dissipationMoment M μ q ((k : ℤ) + 2) (by omega) ∧
          dissipationMoment M μ q ((k : ℤ) + 2) (by omega) < ⊤) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q ((k : ℤ) + 2)
          (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 (ξ (2 * q) - γ * q))) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ q ∈ Set.Icc 1 (P / 2), ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ Matrix.trace
          (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
            μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
          (3 : ℝ) ^ (N * (ξ (2 * q) - γ * q + η)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, γA, -, hγA, HP⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ P ξ hP hconv hlow hrate ↦ ?_⟩
  have hpsd := (HP γ hγ hle M hM hrot μ hμ).1
  have hconv' : ConvexOn ℝ (Set.Icc 2 P) (fun s ↦ ξ s + -(γ / 2) * s) :=
    hconv.add ((-(γ / 2) • LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Icc 2 P))
  have hone (r : ℝ) (hr : r ∈ Set.Icc 2 P) (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop,
        cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ Matrix.trace
          (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
            μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ (r / 2)) ≤
          (3 : ℝ) ^ ((N : ℝ) * (ξ r + -(γ / 2) * r + ε)) := by
    have hq : 1 ≤ r / 2 := by linarith only [hr.1]
    obtain ⟨hfin, hlim⟩ := hrate (r / 2) ⟨hq, by linarith only [hr.2]⟩
    rw [show ξ (2 * (r / 2)) - γ * (r / 2) = ξ r + -(γ / 2) * r by
      rw [mul_div_cancel₀ r two_ne_zero]; ring] at hlim
    refine quenched_ae_eventually_le M.P.toMeasure (Eventually.of_forall fun N ↦
      (quenched_measurable_cellAvg (finite_cellIndex d _ _) fun y ↦
        ((continuous_id.matrix_trace.measurable.comp (extwo_energyMeasure_meas hμ.2.1 _
          (measurableSet_cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ))))).pow_const
            (r / 2))).aemeasurable) _ hε ?_
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
      (show ξ r + -(γ / 2) * r < ξ r + -(γ / 2) * r + ε / 4 by linarith only [hε])))
    filter_upwards [eventually_ge_atTop (n₀ + 2),
      quenched_poly_le_exp ((d : ℝ) ^ (r / 2)) 0 (ε / 4) (by positivity)] with N hN hb
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hD : dissipationMoment M μ (r / 2) ((k : ℤ) + 2) (by omega) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (((k : ℝ) + 2) * (ξ r + -(γ / 2) * r + ε / 4))) := by
      refine (ENNReal.le_ofReal_iff_toReal_le (hfin k).2.ne (by positivity)).2 ?_
      refine (Real.logb_le_iff_le_rpow (by norm_num)
        (ENNReal.toReal_pos (hfin k).1.ne' (hfin k).2.ne)).1 ?_
      rw [mul_comm]
      exact ((div_lt_iff₀ hk).1 (hn₀ k (by omega))).le
    refine (lintegral_trace_le M hpsd hq ((k + 2 : ℕ) : ℤ) (by omega)).trans
      ((mul_le_mul' le_rfl hD).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_zero, mul_one] at hb
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans (le_of_eq ?_)
    push_cast
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have key := quenched_interp_ae (fun N : ℕ ↦ finite_cellIndex d (-(N : ℤ)) (-2))
    ((trace_nonneg_ae hpsd).mono fun ω hω N y ↦ hω (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))
    (a := 2) (b := P) (c := 2) two_pos hP two_pos hconv'
    (fun p hp ↦ by linarith only [hlow p hp]) hone
  filter_upwards [key] with ω hω q hq η hη
  have h := hω (2 * q) ⟨by linarith only [hq.1], by linarith only [hq.2]⟩ η hη
  rwa [mul_div_cancel_left₀ q two_ne_zero,
    show ξ (2 * q) + -(γ / 2) * (2 * q) = ξ (2 * q) - γ * q by ring] at h

end QuenchedIntermittency
