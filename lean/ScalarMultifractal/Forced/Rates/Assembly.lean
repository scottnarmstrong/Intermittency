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
import ScalarMultifractal.Forced.Rates.Event
import ScalarMultifractal.Forced.Rates.Flatness
import ScalarMultifractal.Forced.Rates.Main
import ScalarMultifractal.Forced.UpperRate.Increments

/-!
# The rates of the forced scalar with common constants

The rates used for Theorem 3.21(b), (c), (d) of *The multifractal structure*
(`sections/02-results.tex:274-286`; proofs in `sections/14-forced.tex:163-171`, printed Section 13),
with one choice of the constants, together with the measurability of the event of positive
dissipation and of the increments.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- **The rates used for Theorem 3.21(b), (c), (d), with common constants**
(`sections/02-results.tex:274-286`, `sections/14-forced.tex:163-171`). There are `c_♭, C > 0`,
depending only on `d`, `c_*`, `κ`, and for every `c ≤ c_♭` numbers `γ_flat ≤ γ₀`, such that for
`γ ≤ γ₀`, `P = c (γh)^{-1/2} > 2` and every law the exponents `ξ_p` exist and are unique on
`[2, P]`, and for all data and every `χ ∈ C_c^∞`, `χ ≥ 0`, with `E = {∫ χ dμ_θ > 0}`, `X_p(r)` the
increments averaged over the sphere, `X_p^axis(r)` those averaged over the axes and
`S_p(r) = 𝔼[X_p(r)]`:
* `E` and `X_p(r)` are measurable for the completed law, and `S_p(r) < ∞`;
* (b) almost surely on `E`, for all real `p ∈ [2, P]`, the slopes of `X_p` and of `X_p^axis` tend to
  `p - ξ_p`;
* (c) if `ℙ[E] > 0`, the slope of `S_p` tends to `p - ξ_p` for every `p ∈ [2, P]`;
* (d) if `γ ≤ γ_flat`, then `P ≥ 4`, `ξ₄ - 2γ = 4γ / (d + 2) + O(γ / h) > 0`, and
  `log (X₄ / X₂²) / log (1/r) → ξ₄ - 2γ` almost surely on `E`; if `ℙ[E] > 0`, the same for
  `S₄ / S₂²`. -/
theorem forcedScalar_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat C : ℝ, 0 < cflat ∧ 0 < C ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 γflat : ℝ, 0 < γflat ∧
      γflat ≤ γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → 2 < c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∃ ξ : ℝ → ℝ, ∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))), ∀ x : ℝ,
        IsInviscidExponent M p x ↔ x = ξ p) ∧
      ∀ ξe : ℝ → ℝ, (∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
        IsInviscidExponent M p (ξe p)) →
      (γ ≤ γflat → 4 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
        |ξe 4 - 2 * γ - 4 * γ / (d + 2)| ≤ C * γ / blockLength κ γ ∧ 0 < ξe 4 - 2 * γ) ∧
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
      ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        let E : Set (ℤ → ShellField d) := {ω | 0 < ∫ x, χ x ∂μθ ω}
        let X : ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun p r ω ↦ ∫⁻ x, ENNReal.ofReal (χ x) *
          ∫⁻ v, ENNReal.ofReal
          (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p) ∂sphereProb d
        let Xaxis : ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun p r ω ↦ ∫⁻ x, ENNReal.ofReal (χ x) *
          ((d : ℝ≥0∞)⁻¹ *
          ∑ a : Fin d, ENNReal.ofReal (|θ ω (x + r • (Pi.single a 1 : Vec d)) - θ ω x| ^ p))
        let S : ℝ → ℝ → ℝ≥0∞ := fun p r ↦ ∫⁻ ω, X p r ω ∂M.P.toMeasure
        let rate : (ℝ → ℝ≥0∞) → ℝ → EReal := fun F r ↦ ENNReal.log (F r) *
          (((Real.log r)⁻¹ : ℝ) : EReal)
        (NullMeasurableSet E M.P.toMeasure ∧
          ∀ p : ℝ, 0 ≤ p → ∀ r : ℝ, AEMeasurable (X p r) M.P.toMeasure ∧ S p r < ⊤) ∧
        (∀ᵐ ω ∂M.P.toMeasure, ω ∈ E → ∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
          Tendsto (rate fun r ↦ X p r ω) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal)) ∧
          Tendsto (rate fun r ↦ Xaxis p r ω) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal))) ∧
        (0 < M.P.toMeasure E → ∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
          Tendsto (rate (S p)) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal))) ∧
        (γ ≤ γflat →
          (∀ᵐ ω ∂M.P.toMeasure, ω ∈ E →
            (∀ᶠ r in 𝓝[>] 0, (0 < X 4 r ω ∧ X 4 r ω < ⊤) ∧ 0 < X 2 r ω ∧ X 2 r ω < ⊤) ∧
            Tendsto (fun r ↦ ENNReal.log (X 4 r ω / X 2 r ω ^ 2) * (((Real.log r⁻¹)⁻¹ : ℝ) : EReal))
              (𝓝[>] 0)
              (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal))) ∧
          (0 < M.P.toMeasure E →
            (∀ᶠ r in 𝓝[>] 0, (0 < S 4 r ∧ S 4 r < ⊤) ∧ 0 < S 2 r ∧ S 2 r < ⊤) ∧
            Tendsto (fun r ↦ ENNReal.log (S 4 r / S 2 r ^ 2) * (((Real.log r⁻¹)⁻¹ : ℝ) : EReal))
              (𝓝[>] 0)
              (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal)))) := by
  obtain ⟨c₁, hc₁, HB⟩ := forcedScalar_ae_increment_rates d hd cstar hcstar κ hκ
  obtain ⟨c₂, hc₂, HC⟩ := forcedScalar_mean_increment_rates d hd cstar hcstar κ hκ
  obtain ⟨c₃, C, hc₃, hC, HD⟩ := forcedScalar_flatness_rates d hd cstar hcstar κ hκ
  obtain ⟨c₄, _, hc₄, -, HE⟩ := forcedScalar_exponents d hd cstar hcstar κ hκ
  obtain ⟨γ₅, hγ₅, -, HM⟩ := forcedScalar_increments_aemeasurable d hd cstar hcstar.1
  refine ⟨min c₁ (min c₂ (min c₃ c₄)), C, by positivity, hC, fun c ⟨hc, hcle⟩ ↦ ?_⟩
  simp only [le_min_iff] at hcle
  obtain ⟨γ₁, hγ₁, hγ₁', HB⟩ := HB c ⟨hc, hcle.1⟩
  obtain ⟨γ₂, hγ₂, -, HC⟩ := HC c ⟨hc, hcle.2.1⟩
  obtain ⟨γ₃, hγ₃, -, HD⟩ := HD c ⟨hc, hcle.2.2.1⟩
  obtain ⟨γ₄, γ₄', hγ₄', hγ₄, -, HE⟩ := HE c ⟨hc, hcle.2.2.2⟩
  have hγ₄0 : 0 < γ₄ := hγ₄'.trans_le hγ₄
  refine ⟨min γ₁ (min γ₂ (min γ₄ γ₅)), min (min γ₁ (min γ₂ (min γ₄ γ₅))) γ₃, by positivity,
    min_le_left _ _,
    (min_le_left _ _).trans hγ₁', fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hP, HE⟩ := HE γ hγ.1 hle.2.2.1
  refine ⟨hP, fun M hM hrot ↦ ⟨(HE M hM hrot).imp fun _ h ↦ h.1, fun ξe hξe ↦ ⟨fun hfl ↦ ?_, ?_⟩⟩⟩
  · have h := HD γ hγ (hfl.trans (min_le_right _ _)) M hM hrot
    exact ⟨h.1, (h.2 ξe hξe).1⟩
  intro lam hlam f hfc hf0 hf θ μθ g hθ hg hlim χ hχ hχc h0 E X Xaxis S rate
  have hb := HB γ hγ hle.1 M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim
  refine ⟨⟨nullMeasurableSet_lt aemeasurable_const
    (aemeasurable_integral_dissipationMeasure hd hγ hlam hg hχ hχc (hlim χ hχ hχc)),
      fun p hp r ↦ ?_⟩,
    hb.mono fun ω h hω ↦ h χ hχ.continuous hχc h0 hω,
    HC γ hγ hle.2.1 M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim χ hχ.continuous hχc h0,
      fun hfl ↦ ?_⟩
  · have h := HM γ hγ hle.2.2.2 M hM lam hlam f hfc hf0 hf θ (hθ.mono fun ω h ↦ ⟨h.1, h.2.2⟩) χ
      hχ.continuous hχc h0 p hp r
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  · obtain ⟨h1, h2⟩ := ((HD γ hγ (hfl.trans (min_le_right _ _)) M hM hrot).2 ξe hξe).2 lam hlam f
      hfc hf0 hf θ μθ g hθ hg hlim
    exact ⟨h1.mono fun ω h hω ↦ h χ hχ.continuous hχc h0 hω, h2 χ hχ.continuous hχc h0⟩

end ScalarMultifractal.Forced
