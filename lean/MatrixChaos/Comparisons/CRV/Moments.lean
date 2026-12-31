module

public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MatrixChaos.Frozen.ae_energyLimit_eq_zero
import MatrixChaos.Frozen.energyLimit_ball_moment_bounds
import MatrixChaos.Frozen.lintegral_energyLimit_ball_sq_eq_top
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Comparisons.CRV.Asymptotics
import MatrixChaos.Comparisons.CRV.Trace

/-! # The energy limit's ball second moment differs from the CRV profile

For the limit `𝓜_∞ = Π ν` of the energy chaos, `E tr(𝓜_∞(B_ℓ)²)` is eventually different from
any `m(ℓ) ∼ C ℓ^{2d - g} (g log(1/ℓ))^{-(d-1)/2}` (`C, g > 0`): the three cases `a_E ≥ 2d`,
`d ≤ a_E < 2d`, `a_E < d` of `sections/11-pf-comparisons.tex:59`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Asymptotics
open scoped NNReal ENNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(iv), last sentence (first part), against the profile of Theorem 5.3. -/
theorem eventually_lintegral_trace_energyLimit_sq_ne (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {C g : ℝ} (hC : 0 < C) (hg : 0 < g) {m : ℝ → ℝ≥0}
    (hm : (fun ℓ => (m ℓ : ℝ)) ~[𝓝[>] 0] fun ℓ => C * ℓ ^ (2 * (d : ℝ) - g) *
      (g * Real.log (1 / ℓ)) ^ (-((d : ℝ) - 1) / 2)) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∫⁻ ω, ENNReal.ofReal
      ((symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) ∂P ≠ m ℓ := by
  have hm' := hm.congr_right (Eventually.of_forall fun ℓ => by rw [neg_div])
  have hsymm : ∀ ℓ : ℝ, ∀ ω, (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ))ᵀ =
      symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) := fun ℓ ω => by
    have := (hν.1 ω).locallyFinite
    have := ((hν.1 ω).posSemidef_symRadonApply (A := Metric.ball 0 ℓ) measurableSet_ball
      Metric.isBounded_ball.measure_lt_top.ne).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hnn : ∀ ℓ : ℝ, ∀ ω, 0 ≤ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace :=
    fun ℓ ω => by
      rw [trace_sq_eq_sum_of_transpose_eq (hsymm ℓ ω)]
      positivity
  rcases lt_or_ge (energyExponent d σS2 β) d with haE | haE
  · -- `a_E < d`: two-sided bounds
    obtain ⟨c₁, C₁, hc₁, -, hb⟩ := energyLimit_ball_moment_bounds hd hS hΩ hβ k₀ haE
    have hlt := eventually_not_between_of_isEquivalent (q := 2 * (d : ℝ) - energyExponent d σS2 β)
      (c := c₁) (C' := C₁) hC hg (s := ((d : ℝ) - 1) / 2) (by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith) hc₁ hm'
    filter_upwards [hlt, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ℓ h1 h2 hE
    obtain ⟨-, hint, h3, h4, h5⟩ := hb φ hk₀ P X hX ν dens hν
      (Pi.single ⟨0, by lia⟩ 1) (by simp) ℓ h2.1 h2.2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hnn ℓ))] at hE
    have hE' := congrArg ENNReal.toReal hE
    rw [ENNReal.toReal_ofReal (integral_nonneg (hnn ℓ)), ENNReal.coe_toReal] at hE'
    exact h1 ⟨hE' ▸ h3.trans h4, hE' ▸ h5⟩
  · have hm0 := eventually_pos_of_isEquivalent hC hg hm'
    have hone : (Pi.single ⟨0, by lia⟩ 1 : Fin d → ℝ) ⬝ᵥ Pi.single ⟨0, by lia⟩ 1 = 1 := by simp
    rcases lt_or_ge (energyExponent d σS2 β) (2 * d) with haE' | haE'
    · filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
      have htop : ∫⁻ ω, ENNReal.ofReal
          ((symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) ∂P = ⊤ :=
        top_le_iff.1 ((lintegral_energyLimit_ball_sq_eq_top hd hS hΩ hk₀ hX hβ haE haE' hν hone
          hℓ).symm.le.trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
            (directional_sq_le_trace_sq (hsymm ℓ ω) hone)))
      rw [htop]
      exact ENNReal.top_ne_coe
    · have hz := ae_energyLimit_eq_zero hd hS hΩ hk₀ hX hβ haE' hν
      filter_upwards [hm0] with ℓ hℓ
      have h0 : ∫⁻ ω, ENNReal.ofReal
          ((symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) ∂P = 0 := by
        rw [lintegral_congr_ae (g := 0) (by
          filter_upwards [hz] with ω hω
          have : symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) = 0 := by
            ext i j
            simp [symRadonApply, matrixIntegral, hω]
          simp [this])]
        simp
      rw [h0]
      exact (ENNReal.coe_ne_zero.2 fun h => by simp [h] at hℓ).symm

end MatrixChaos.Comparisons
