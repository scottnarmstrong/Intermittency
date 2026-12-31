module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Exponents.Main
import ScalarMultifractal.Forced.Rates.Main
import ScalarMultifractal.Forced.Rates.Slope

/-!
# The rate of the flatness of the forced scalar

The rates used for Theorem 3.21(d) of *The multifractal structure*
(`sections/02-results.tex:280-284`; proof in `sections/14-forced.tex:170-171`, printed Section 13):
the difference of the rates of the orders `4` and `2`, and `ξ₂ = γ`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- **The rates used for Theorem 3.21(d)** (`sections/02-results.tex:280-284`,
`sections/14-forced.tex:170-171`). In the setting of `forcedScalar_ae_increment_rates`, for
`γ ≤ γ₀(c)`: `P ≥ 4`, `ξ₄ - 2γ = 4γ / (d + 2) + O(γ / h) > 0`, and
`log (X₄(r) / X₂(r)²) / log (1/r) → ξ₄ - 2γ` almost surely for all `χ` with `∫ χ dμ_θ > 0`; if
`ℙ[∫ χ dμ_θ > 0] > 0`, the same for the means. The numerators and the denominators are positive and
finite for small `r`. -/
theorem forcedScalar_flatness_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat C : ℝ, 0 < cflat ∧ 0 < C ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      4 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ ξe : ℝ → ℝ, (∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
        IsInviscidExponent M p (ξe p)) →
      (|ξe 4 - 2 * γ - 4 * γ / (d + 2)| ≤ C * γ / blockLength κ γ ∧ 0 < ξe 4 - 2 * γ) ∧
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ)
        (μθ : (ℤ → ShellField d) → Measure (Vec d))
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ IsFiniteMeasure (μθ ω) ∧
        θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      let X : (Vec d → ℝ) → ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun χ p r ω ↦
        ∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
          (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p) ∂sphereProb d
      (∀ᵐ ω ∂M.P.toMeasure, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        0 < ∫ x, χ x ∂μθ ω →
          (∀ᶠ r in 𝓝[>] 0, (0 < X χ 4 r ω ∧ X χ 4 r ω < ⊤) ∧ 0 < X χ 2 r ω ∧ X χ 2 r ω < ⊤) ∧
          Tendsto (fun r ↦ ENNReal.log (X χ 4 r ω / X χ 2 r ω ^ 2) *
            (((Real.log r⁻¹)⁻¹ : ℝ) : EReal)) (𝓝[>] 0)
            (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal))) ∧
      ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        0 < M.P.toMeasure {ω | 0 < ∫ x, χ x ∂μθ ω} →
          let S : ℝ → ℝ → ℝ≥0∞ := fun p r ↦ ∫⁻ ω, X χ p r ω ∂M.P.toMeasure
          (∀ᶠ r in 𝓝[>] 0, (0 < S 4 r ∧ S 4 r < ⊤) ∧ 0 < S 2 r ∧ S 2 r < ⊤) ∧
          Tendsto (fun r ↦ ENNReal.log (S 4 r / S 2 r ^ 2) * (((Real.log r⁻¹)⁻¹ : ℝ) : EReal))
            (𝓝[>] 0)
            (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal)) := by
  obtain ⟨c₁, hc₁, HB⟩ := forcedScalar_ae_increment_rates d hd cstar hcstar κ hκ
  obtain ⟨c₂, hc₂, HC⟩ := forcedScalar_mean_increment_rates d hd cstar hcstar κ hκ
  obtain ⟨c₃, C, hc₃, hC, HE⟩ := forcedScalar_exponents d hd cstar hcstar κ hκ
  obtain ⟨γ₄, hγ₄, H2⟩ := exists_isInviscidExponent_two_iff d hd cstar hcstar
  refine ⟨min c₁ (min c₂ c₃), C, by positivity, hC, fun c ⟨hc, hcle⟩ ↦ ?_⟩
  simp only [le_min_iff] at hcle
  obtain ⟨γ₁, hγ₁, hγ₁', HB⟩ := HB c ⟨hc, hcle.1⟩
  obtain ⟨γ₂, hγ₂, -, HC⟩ := HC c ⟨hc, hcle.2.1⟩
  obtain ⟨γ₃', γ₃, hγ₃, hγ₃', -, HE⟩ := HE c ⟨hc, hcle.2.2⟩
  refine ⟨min γ₁ (min γ₂ (min γ₃ γ₄)), by positivity, (min_le_left _ _).trans hγ₁',
    fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  intro M hM hrot
  obtain ⟨ξ, hiff, -, -, -, h⟩ := (HE γ hγ.1 (hle.2.2.1.trans hγ₃')).2 M hM hrot
  obtain ⟨hP, hnum⟩ := h hle.2.2.1
  refine ⟨hP, fun ξe hξe ↦ ?_⟩
  have hm4 : (4 : ℝ) ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))) := ⟨by norm_num, hP⟩
  have hm2 : (2 : ℝ) ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))) :=
    ⟨le_rfl, by linarith only [hP]⟩
  have hξ2 : ξe 2 = γ := (H2 γ hγ.1 hle.2.2.2 M hM hrot _).1 (hξe 2 hm2)
  have e : 2 * (2 - ξe 2) - (4 - ξe 4) = ξe 4 - 2 * γ := by rw [hξ2]; ring
  refine ⟨(hiff 4 hm4 _).1 (hξe 4 hm4) ▸ hnum, fun lam hlam f hfc hf0 hf θ μθ g hθ hg hlim ↦
    ⟨?_, ?_⟩⟩
  · filter_upwards [HB γ hγ hle.1 M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim] with ω
      hω χ hχ hχc h0 hpos
    exact e ▸ tendsto_log_slope_div_sq (hω χ hχ hχc h0 hpos 4 hm4).1 (hω χ hχ hχc h0 hpos 2 hm2).1
  · intro χ hχ hχc h0 hE
    have h := HC γ hγ hle.2.1 M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim χ
      hχ hχc h0 hE
    exact e ▸ tendsto_log_slope_div_sq (h 4 hm4) (h 2 hm2)

end ScalarMultifractal.Forced
