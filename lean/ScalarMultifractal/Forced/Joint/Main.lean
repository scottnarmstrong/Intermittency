module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Inviscid.Bridge.Diffusivity
import ScalarMultifractal.Forced.Exponents.Main
import ScalarMultifractal.Forced.Joint.Family
import ScalarMultifractal.Forced.Joint.Objects
import ScalarMultifractal.Forced.Measure.Positive
import ScalarMultifractal.Forced.Rates.Assembly
import ScalarMultifractal.Forced.UpperRate.Main

/-!
# The increments of the forced scalar: one choice of the constants

`sections/02-results.tex:269-286` (proofs in `sections/14-forced.tex`, printed Section 13). The
upper rates, the rates on the event of positive dissipation, the flatness, the positivity of the
dissipation and the existence of the objects are proved elsewhere with their own constants. Here
they are put together with one choice of the constants, for functions `θ`, `u ν`, `g ν` and measures
`μ_θ` described by their written-out properties, as in `forcedScalar_objects`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- **The increment exponents of the forced scalar, with common constants**
(`sections/02-results.tex:269-286`). There are `γ_join ≤ 1/32`, `γ_flat ≤ γ_join`, `c_rg`,
`c_♭ ≤ c_rg` and `C`, positive and depending only on `d`, `c_*`, `κ` (their existence is asserted,
no values), such that the following holds. For `γ ≤ γ_join`, `p_* = c_rg (γh)^{-1/2}` and
`p_♭ = c_♭ (γh)^{-1/2} > 2`, and for every law, `ξ_p` exists and is unique for
`p ∈ [2, p_*] ∪ [2, p_♭]`. For `λ > 0` and `f ∈ C₀ ∩ L²` there are `θ`, `θ^ν = u ν`, `∇θ^ν = g ν`
and `μ_θ`; and for every such family and every `χ ≥ 0` in `C_c^∞`, with `E_+ = {∫ χ dμ_θ > 0}`:
* `E_+` and `X_p(r)` are measurable for the completed law and `S_p(r) = 𝔼[X_p(r)] < ∞`, so
  `X_p(r) < ∞` almost surely;
* (a) almost surely, for all `p ∈ [2, p_*]`, the lower limit of the slope of
  `sup_v ∫ χ |θ(· + rv) - θ|^p` is at least `p - ξ_p`;
* (b) almost surely on `E_+`, for all `p ∈ [2, p_♭]`, the slope of `X_p` tends to `p - ξ_p`, for the
  sphere and for the axes;
* (c) if `ℙ[E_+] > 0`, the same for `S_p`; and `ℙ[E_+] = 1` if `f` is not almost everywhere constant
  on some connected component of `{χ > 0}`;
* (d) if `γ ≤ γ_flat`, then `p_♭ ≥ 4`, `ξ₄ - 2γ = 4γ / (d + 2) + O(γ / h) > 0`, and this is the
  exponent of `X₄ / X₂²` almost surely on `E_+`, and of `S₄ / S₂²` if `ℙ[E_+] > 0`.

The logarithms are extended: `log 0 = -∞` and `log ∞ = ∞`. In (d) the numerators and denominators
are positive and finite for small `r`, see `forcedScalar_rates`. The normalization `∫ χ = 1` of the
source is not needed. -/
theorem forcedScalar_common_constants (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    ∃ γjoin γflat crg cflat C : ℝ, γjoin ≤ 1 / 32 ∧ 0 < γflat ∧ γflat ≤ γjoin ∧ 0 < crg ∧
      0 < cflat ∧ cflat ≤ crg ∧ 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γjoin →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      2 ≤ pstar ∧ 2 < pflat ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ, (∀ p ∈ Set.Icc 2 pstar ∪ Set.Icc 2 pflat, ∀ x : ℝ, IsInviscidExponent M p x ↔
        x = ξe p) ∧
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume,
      (∃ (θ : (ℤ → ShellField d) → Vec d → ℝ) (u : ℝ → (ℤ → ShellField d) → Vec d → ℝ)
        (g : ℝ → (ℤ → ShellField d) → Vec d → Vec d) (μθ : (ℤ → ShellField d) → Measure (Vec d)),
        (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, Continuous (θ ω) ∧
          θ ω =ᵐ[volume] (inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
            (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) ∧
          ∀ ν : ℝ, 0 < ν → MemLp (u ν ω) 2 volume ∧ (∀ i, MemLp (fun x ↦ g ν ω x i) 2 volume) ∧
            ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
              (∀ i, ∫ x, u ν ω x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g ν ω x i * φ x) ∧
              lam * (∫ x, u ν ω x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
                (ν • g ν ω x + matVecMul (anchoredStream hγ ⟨_, hω⟩ x) (g ν ω x)) =
                  ∫ x, f x * φ x) ∧
        (∀ ω, IsFiniteMeasure (μθ ω)) ∧
        ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2)) (𝓝[>] 0)
            (fun ω ↦ ∫ x, χ x ∂μθ ω)) ∧
      ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ) (u : ℝ → (ℤ → ShellField d) → Vec d → ℝ)
        (g : ℝ → (ℤ → ShellField d) → Vec d → Vec d) (μθ : (ℤ → ShellField d) → Measure (Vec d)),
        (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, Continuous (θ ω) ∧
          θ ω =ᵐ[volume] (inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
            (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) ∧
          ∀ ν : ℝ, 0 < ν → MemLp (u ν ω) 2 volume ∧ (∀ i, MemLp (fun x ↦ g ν ω x i) 2 volume) ∧
            ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
              (∀ i, ∫ x, u ν ω x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g ν ω x i * φ x) ∧
              lam * (∫ x, u ν ω x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
                (ν • g ν ω x + matVecMul (anchoredStream hγ ⟨_, hω⟩ x) (g ν ω x)) =
                  ∫ x, f x * φ x) →
        (∀ ω, IsFiniteMeasure (μθ ω)) →
        (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2)) (𝓝[>] 0)
            (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        let Eplus : Set (ℤ → ShellField d) := {ω | 0 < ∫ x, χ x ∂μθ ω}
        let X : ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun p r ω ↦
          ∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
            (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p) ∂sphereProb d
        let Xaxis : ℝ → ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun p r ω ↦
          ∫⁻ x, ENNReal.ofReal (χ x) * ((d : ℝ≥0∞)⁻¹ * ∑ a : Fin d,
            ENNReal.ofReal (|θ ω (x + r • (Pi.single a 1 : Vec d)) - θ ω x| ^ p))
        let S : ℝ → ℝ → ℝ≥0∞ := fun p r ↦ ∫⁻ ω, X p r ω ∂M.P.toMeasure
        let rate : (ℝ → ℝ≥0∞) → ℝ → EReal := fun F r ↦ ENNReal.log (F r) *
          (((Real.log r)⁻¹ : ℝ) : EReal)
        (NullMeasurableSet Eplus M.P.toMeasure ∧ ∀ p ∈ Set.Icc 2 pflat, ∀ r : ℝ, 0 < r →
          AEMeasurable (X p r) M.P.toMeasure ∧ S p r < ⊤) ∧
        (∀ᵐ ω ∂M.P.toMeasure, ∀ p ∈ Set.Icc 2 pstar,
          ((p - ξe p : ℝ) : EReal) ≤ liminf (rate fun r ↦ ⨆ v : Sph, ∫⁻ x, ENNReal.ofReal (χ x) *
            ENNReal.ofReal (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p))
              (𝓝[>] 0)) ∧
        (∀ᵐ ω ∂M.P.toMeasure, ω ∈ Eplus → ∀ p ∈ Set.Icc 2 pflat,
          Tendsto (rate fun r ↦ X p r ω) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal)) ∧
          Tendsto (rate fun r ↦ Xaxis p r ω) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal))) ∧
        (0 < M.P.toMeasure Eplus → ∀ p ∈ Set.Icc 2 pflat,
          Tendsto (rate fun r ↦ S p r) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal))) ∧
        ((∃ x₀, 0 < χ x₀ ∧ ¬ ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (connectedComponentIn {y | 0 < χ y} x₀),
          f y = c) →
          M.P.toMeasure Eplus = 1) ∧
        (γ ≤ γflat →
          4 ≤ pflat ∧ |ξe 4 - 2 * γ - 4 * γ / (d + 2)| ≤ C * γ / h ∧ 0 < ξe 4 - 2 * γ ∧
          (∀ᵐ ω ∂M.P.toMeasure, ω ∈ Eplus →
            Tendsto (fun r : ℝ ↦ ENNReal.log (X 4 r ω / X 2 r ω ^ 2) *
              (((Real.log r⁻¹)⁻¹ : ℝ) : EReal))
              (𝓝[>] 0) (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal))) ∧
          (0 < M.P.toMeasure Eplus →
            Tendsto (fun r : ℝ ↦ ENNReal.log (S 4 r / S 2 r ^ 2) * (((Real.log r⁻¹)⁻¹ : ℝ) : EReal))
              (𝓝[>] 0) (𝓝 ((ξe 4 - 2 * γ : ℝ) : EReal)))) := by
  intro Sph
  obtain ⟨c₁, γ₁, hc₁, hγ₁, hγ₁', HU⟩ := forcedScalar_upper_rates d hd cstar hcstar κ hκ
  obtain ⟨c₂, _, hc₂, -, HE⟩ := forcedScalar_exponents d hd cstar hcstar κ hκ
  obtain ⟨c₃, C, hc₃, hC, HR⟩ := forcedScalar_rates d hd cstar hcstar κ hκ
  obtain ⟨γ₄, hγ₄, -, HO⟩ := forcedScalar_objects d hd cstar hcstar.1
  obtain ⟨γ₅, hγ₅, -, HP⟩ := ae_integral_dissipationMeasure_pos d hd cstar hcstar.1
  have hcrg : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hcflat : 0 < min (min c₁ c₂) c₃ := lt_min hcrg hc₃
  obtain ⟨γ₂, γ₂', hγ₂', hγ₂, -, HE⟩ := HE _ ⟨hcrg, min_le_right _ _⟩
  obtain ⟨γ₃, γ₃', hγ₃', hγ₃, -, HR⟩ := HR _ ⟨hcflat, min_le_right _ _⟩
  have hγ₂0 := hγ₂'.trans_le hγ₂
  have hγ₃0 := hγ₃'.trans_le hγ₃
  generalize hcrg' : min c₁ c₂ = crg at *
  generalize hcflat' : min crg c₃ = cflat at *
  have hcc : cflat ≤ crg := hcflat' ▸ min_le_left _ _
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))), min (min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅)))) γ₃',
    crg, cflat, C,
    (min_le_left _ _).trans hγ₁', by
      positivity, min_le_left _ _, hcrg, hcflat, hcc, hC, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅⟩ := hle
  intro h pstar pflat
  obtain ⟨hpf, HR⟩ := HR γ hγ hle₃
  have hX : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) := pos_of_mul_pos_right (two_pos.trans hpf) hcflat.le
  have hpp : pflat ≤ pstar := mul_le_mul_of_nonneg_right hcc hX.le
  refine ⟨hpf.le.trans hpp, hpf, fun M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hiff, -⟩ := (HE γ hγ.1 hle₂).2 M hM hrot
  refine ⟨ξe, fun p hp ↦ hiff p (hp.elim id fun h ↦ ⟨h.1, h.2.trans hpp⟩), ?_⟩
  have hξ : ∀ p ∈ Set.Icc 2 pstar, IsInviscidExponent M p (ξe p) := fun p hp ↦ (hiff p hp _).2 rfl
  obtain ⟨hnum, HR⟩ := (HR M hM hrot).2 ξe fun p hp ↦ hξ p ⟨hp.1, hp.2.trans hpp⟩
  intro lam hlam f hfc hf0 hf
  refine ⟨(HO γ hγ hle₄ M hM lam hlam f hfc hf0 hf).1, fun θ u g μθ hθ hfin hlim χ hχ hχc h0 ↦ ?_⟩
  obtain ⟨G, hG, hGu⟩ := exists_viscousResolvent_classes hf (hθ.mono fun ω ⟨hω, h⟩ ↦ ⟨hω, h.2.2⟩)
  have hlimG χ hχ hχc := (tendstoInMeasure_dissipation_iff (hGu.mono fun ω h ν ↦ (h ν).2) χ _).1
    (hlim χ hχ hχc)
  obtain ⟨hmeas, hb, hc, hflat⟩ := HR lam hlam f hfc hf0 hf θ μθ G
    (hθ.mono fun ω ⟨_, h⟩ ↦ ⟨h.1, hfin ω, h.2.1⟩) hG hlimG χ hχ hχc h0
  have ha := (HU γ hγ hle₁ M hM hrot pstar
    (mul_le_mul_of_nonneg_right (hcrg' ▸ min_le_left _ _) hX.le) ξe hξ lam hlam f hfc hf0 hf θ
    (hθ.mono fun ω ⟨_, h⟩ ↦ ⟨h.1, h.2.1⟩)).2.1
  intro Eplus X Xaxis S rate
  refine ⟨⟨hmeas.1, fun p hp r _ ↦ hmeas.2 p (zero_le_two.trans hp.1) r⟩,
    ha.mono fun ω h ↦ h χ hχ.continuous hχc h0, hb, hc, fun ⟨x₀, hx₀, hf'⟩ ↦ ?_, fun hfl ↦ ?_⟩
  · have hpos : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ Eplus := by
      filter_upwards [HP γ hγ hle₅ M.P (ivbridge_shellLaw M hM hcstar.1) lam hlam f hfc
        hf0 hf G μθ hG
        (.of_forall hfin) hlimG] with ω h
      exact h χ hχ hχc h0 x₀ hx₀ hf'
    exact (measure_congr (eventuallyEqSet_univ.2 hpos)).trans measure_univ
  · have hfl' : γ ≤ γ₃' := hfl.trans (min_le_right _ _)
    obtain ⟨h4, h5, h6⟩ := hnum hfl'
    obtain ⟨h7, h8⟩ := hflat hfl'
    exact ⟨h4, h5, h6, h7.mono fun ω h hω ↦ (h hω).2, fun h ↦ (h8 h).2⟩

end ScalarMultifractal.Forced
