module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.sphereProb
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.IsForcedScalarSetting
import ScalarMultifractal.Forced.Joint.Main

/-! # The forced damped scalar (Theorem 3.21)

Source: `sections/14-forced.tex`, proof of Theorem 3.21. The proof is in `Forced/Joint/`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency LagrangianIntermittency
open SpontaneousStochasticity
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Theorem 3.21 (the forced damped scalar, `02-results.tex:274-286`). `γ_join`, `γ_flat ≤ γ_join`, `c_rg`
(`p_* = c_rg (γh)^{-1/2}`), `c_♭ ≤ c_rg` (`p_♭ = c_♭ (γh)^{-1/2} > 2`, so `p_♭ ≤ p_*`, `01-setting.tex:13`) and the
constant `C` of (d) depend only on the data (`d`, `c_*`, `κ`). For `γ ≤ γ_join` and every law, `ξ_p` is the exponent
of the cell moments, which exists and is unique for `p ∈ [2, p_*] ∪ [2, p_♭]`. For every `λ > 0` and real
`f ∈ C₀(ℝ^d) ∩ L²(ℝ^d)` the setting `(θ, θ^ν, ∇θ^ν, μ_θ)` exists, and for every such setting and every nonnegative
`χ ∈ C^∞_c(ℝ^d)` with `∫ χ = 1`, with `E_+ = {∫ χ dμ_θ > 0}`:
the event `E_+` and the variables `X_p(r)` are measurable for the completed law and `S_p(r) < ∞`;
(a) almost surely, for all real `p ∈ [2, p_*]`,
`liminf_{r↓0} log sup_v ∫ χ|θ(x + rv) - θ(x)|^p dx / log r ≥ p - ξ_p`;
(b) almost surely on `E_+`, for all real `p ∈ [2, p_♭]`, `log X_p(r) / log r → p - ξ_p`, and the same with
the average over `v ∈ {e₁, …, e_d}` in place of the integral over the sphere;
(c) if `ℙ[E_+] > 0`, then `log S_p(r) / log r → p - ξ_p` for `p ∈ [2, p_♭]`; and `ℙ[E_+] = 1` if `f` is not
almost everywhere constant on some connected component of `{χ > 0}`;
(d) if `γ ≤ γ_flat`, then `p_♭ ≥ 4`, `|ξ_4 - 2γ - 4γ/(d+2)| ≤ Cγ/h`, `ξ_4 - 2γ > 0`, almost surely on `E_+`
`log(X_4(r) / X_2(r)²) / log(1/r) → ξ_4 - 2γ`, and the same for `S_4 / S_2²` if `ℙ[E_+] > 0`. -/
theorem forced_damped_scalar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    ∃ γjoin γflat crg cflat C : ℝ, ∃ hγ032 : γjoin ≤ 1 / 32,
      0 < γflat ∧ γflat ≤ γjoin ∧ 0 < crg ∧ 0 < cflat ∧ cflat ≤ crg ∧ 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ) (hγj : γ ≤ γjoin),
      have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hγj.trans hγ032⟩
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      2 ≤ pstar ∧ 2 < pflat ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pstar ∪ Set.Icc 2 pflat, ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξe p) ∧
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f →
        Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
      (∃ θ u g μθ, IsForcedScalarSetting hd hγ' M lam f hf θ u g μθ) ∧
      ∀ θ u g μθ, IsForcedScalarSetting hd hγ' M lam f hf θ u g μθ →
      ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        ∫ x, χ x = 1 →
        let Eplus : Set (ℤ → ShellField d) := {ω | 0 < ∫ x, χ x ∂μθ ω}
        let X : ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun p r ω ↦
          ∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
            (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p) ∂sphereProb d
        let Xaxis : ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun p r ω ↦
          ∫⁻ x, ENNReal.ofReal (χ x) * ((d : ℝ≥0∞)⁻¹ * ∑ a : Fin d,
            ENNReal.ofReal (|θ ω (x + r • (Pi.single a 1 : Vec d)) - θ ω x| ^ p))
        let S : ℝ → ℝ → ℝ≥0∞ := fun p r ↦ ∫⁻ ω, X p r ω ∂M.P.toMeasure
        let rate : (ℝ → ℝ≥0∞) → ℝ → EReal := fun F r ↦
          ENNReal.log (F r) * (((Real.log r)⁻¹ : ℝ) : EReal)
        -- measurability and finiteness
        (NullMeasurableSet Eplus M.P.toMeasure ∧ ∀ p ∈ Set.Icc 2 pflat, ∀ r : ℝ, 0 < r →
          AEMeasurable (X p r) M.P.toMeasure ∧ S p r < ⊤) ∧
        -- (a)
        (∀ᵐ ω ∂M.P.toMeasure, ∀ p ∈ Set.Icc 2 pstar,
          ((p - ξe p : ℝ) : EReal) ≤ liminf (rate fun r ↦ ⨆ v : Sph, ∫⁻ x, ENNReal.ofReal (χ x) *
            ENNReal.ofReal (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p))
            (𝓝[>] 0)) ∧
        -- (b)
        (∀ᵐ ω ∂M.P.toMeasure, ω ∈ Eplus → ∀ p ∈ Set.Icc 2 pflat,
          Tendsto (rate fun r ↦ X p r ω) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal)) ∧
          Tendsto (rate fun r ↦ Xaxis p r ω) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal))) ∧
        -- (c)
        (0 < M.P.toMeasure Eplus → ∀ p ∈ Set.Icc 2 pflat,
          Tendsto (rate fun r ↦ S p r) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal))) ∧
        ((∃ x₀, 0 < χ x₀ ∧ ¬ ∃ c : ℝ, ∀ᵐ y ∂volume.restrict
            (connectedComponentIn {y | 0 < χ y} x₀), f y = c) →
          M.P.toMeasure Eplus = 1) ∧
        -- (d)
        (γ ≤ γflat →
          4 ≤ pflat ∧ |ξe 4 - 2 * γ - 4 * γ / (d + 2)| ≤ C * γ / h ∧ 0 < ξe 4 - 2 * γ ∧
          (∀ᵐ ω ∂M.P.toMeasure, ω ∈ Eplus →
            Tendsto (fun r : ℝ ↦ ENNReal.log (X 4 r ω / X 2 r ω ^ 2) *
                (((Real.log r⁻¹)⁻¹ : ℝ) : EReal))
              (𝓝[>] 0) (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal))) ∧
          (0 < M.P.toMeasure Eplus →
            Tendsto (fun r : ℝ ↦ ENNReal.log (S 4 r / S 2 r ^ 2) *
                (((Real.log r⁻¹)⁻¹ : ℝ) : EReal))
              (𝓝[>] 0) (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal)))) := by
  obtain ⟨γjoin, γflat, crg, cflat, C, h32, hflat, hle, hcrg, hcflat, hcc, hC, H⟩ :=
    Forced.forcedScalar_common_constants d hd cstar hcstar κ hκ
  refine ⟨γjoin, γflat, crg, cflat, C, h32, hflat, hle, hcrg, hcflat, hcc, hC, fun γ hγ hγj ↦ ?_⟩
  obtain ⟨h2, h2', HM⟩ := H γ ⟨hγ, hγj.trans h32⟩ hγj
  refine ⟨h2, h2', fun M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hξ, Hξ⟩ := HM M hM hrot
  refine ⟨ξe, hξ, fun lam hlam f hfc hf0 hf ↦ ?_⟩
  obtain ⟨hex, hall⟩ := Hξ lam hlam f hfc hf0 hf
  exact ⟨hex, fun θ u g μθ ⟨hθ, hfin, hlim⟩ χ hχ hχc h0 _ ↦ hall θ u g μθ hθ hfin hlim χ hχ hχc h0⟩

end

end ScalarMultifractal.Provider
