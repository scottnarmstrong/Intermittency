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
import ScalarMultifractal.Forced.Increments.Main
import ScalarMultifractal.Forced.LowerLimit.Main
import ScalarMultifractal.Forced.Rates.Event
import ScalarMultifractal.Forced.Rates.Slope
import ScalarMultifractal.Forced.UpperRate.Increments
import ScalarMultifractal.Forced.UpperRate.Main

/-!
# The rates of the increments of the forced scalar on the event of positive dissipation

The rates used for Theorem 3.21(b), (c), (d) of *The multifractal structure*
(`sections/02-results.tex:274-286`; proofs in `sections/14-forced.tex:163-171`, printed Section 13),
for every family `θ` of continuous versions of the inviscid resolvent of `f` for the reversed shells
and every family `μ_θ` of finite measures which is the limit in probability of the viscous
dissipations. With `X_p(r) = ∫ χ(x) ⨍ |θ(x + rv) - θ(x)|^p dσ(v) dx`, the slope `log X_p(r) / log r`
is taken in the extended reals. The normalization `∫ χ = 1` of the source is not needed.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The end point `c (γh)^{-1/2}` of the range of the orders is monotone in `c`. -/
private theorem range_mono {κ γ c c' : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (h : c ≤ c') :
    c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ≤ c' * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
  have h0 : (0 : ℤ) ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg hκ (abs_nonneg _))
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (mul_nonneg hγ (by exact_mod_cast h0)) _)

/-- **The rates used for Theorem 3.21(b)** (`sections/02-results.tex:278`,
`sections/14-forced.tex:163-165`). There is `c_♭ > 0`, depending only on `d`, `c_*`, `κ`, such that
for every `c ≤ c_♭`, `P = c (γh)^{-1/2}` and `γ ≤ γ₀(c)`: almost surely, for every continuous
`χ ≥ 0` with compact support and `∫ χ dμ_θ > 0` and all real `p ∈ [2, P]` at once,
`log X_p(r) / log r → p - ξ_p` as `r ↓ 0`, for the average over the sphere and for the average over
the axes. -/
theorem forcedScalar_ae_increment_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ ξe : ℝ → ℝ,
      (∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
        IsInviscidExponent M p (ξe p)) →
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
      ∀ᵐ ω ∂M.P.toMeasure, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        0 < ∫ x, χ x ∂μθ ω → ∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
        Tendsto (fun r ↦ ENNReal.log (∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
            (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p)
              ∂sphereProb d) *
            (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal)) ∧
        Tendsto (fun r ↦
          ENNReal.log (∫⁻ x, ENNReal.ofReal (χ x) * ((d : ℝ≥0∞)⁻¹ * ∑ a : Fin d, ENNReal.ofReal
            (|θ ω (x + r • (Pi.single a 1 : Vec d)) - θ ω x| ^ p))) *
            (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal)) := by
  obtain ⟨c₁, hc₁, HL⟩ := forcedScalar_lower_rate d hd cstar hcstar κ hκ
  obtain ⟨c₂, γ₂, hc₂, hγ₂, -, HU⟩ := forcedScalar_upper_rates d hd cstar hcstar κ hκ
  obtain ⟨c₃, _, hc₃, -, HE⟩ := forcedScalar_exponents d hd cstar hcstar κ hκ
  refine ⟨min c₁ (min c₂ c₃), by positivity, fun c ⟨hc, hcle⟩ ↦ ?_⟩
  simp only [le_min_iff] at hcle
  obtain ⟨γ₁, hγ₁, hγ₁', HL⟩ := HL c ⟨hc, hcle.1⟩
  obtain ⟨γ₃, _, hγ₃, hγ₃', -, HE⟩ := HE c ⟨hc, hcle.2.2⟩
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ (hγ₃.trans_le hγ₃')),
    (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hle M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim
  simp only [le_min_iff] at hle
  obtain ⟨ξ, hiff, -, -, hb, -⟩ := (HE γ hγ.1 hle.2.2).2 M hM hrot
  obtain ⟨hcell, hsup, -⟩ :=
    HU γ hγ hle.2.1 M hM hrot _ (range_mono (by linarith only [hκ.1]) hγ.1.le hcle.2.1) ξe hξe
    lam hlam f hfc hf0 hf θ (hθ.mono fun ω h ↦ ⟨h.1, h.2.2⟩)
  have hlow : ∀ᵐ ω ∂M.P.toMeasure, ∀ (i : ℕ) (m : ℤ), _ := ae_all_iff.2 fun i ↦ ae_all_iff.2 fun m ↦
    HL γ hγ hle.1 M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim (denseSeq (Vec d) i) m
  filter_upwards [hcell, hsup, hlow, hθ] with ω h1 h2 h3 h4 χ hχ hχc h0 hpos p hp
  obtain ⟨i, m, hsub, hm⟩ := exists_cube_measure_pos hχ hpos
  have hbp : 0 < ξe p ∧ ξe p < p / 2 := (hiff p hp _).1 (hξe p hp) ▸ hb p hp
  have hlo := eventually_rpow_le_window_increment hd h4.1 hχ hp.1 hbp.1 hbp.2 (h1 p hp) _ m hsub
    (lower_rate_cells_of_printed (h3 i m hm p hp))
  have hup := fun (ε : ℝ) (hε : 0 < ε) ↦ eventually_le_rpow_of_le_liminf (h2 χ hχ hχc h0 p hp) hε
  have hav (r : ℝ) := lintegral_increment_average_le_iSup (by omega) h4.1 hχ r
    (by linarith only [hp.1] : 0 ≤ p)
  constructor <;> refine tendsto_log_slope_iff.2 fun ε hε ↦ ?_
  · filter_upwards [hlo ε hε, hup ε hε] with r hr hr'
    exact ⟨hr.1, (hav r).1.trans hr'⟩
  · filter_upwards [hlo ε hε, hup ε hε] with r hr hr'
    exact ⟨hr.2, (hav r).2.trans hr'⟩

/-- **The rates used for Theorem 3.21(c)** (`sections/02-results.tex:279`,
`sections/14-forced.tex:168`). In the setting of `forcedScalar_ae_increment_rates`, if
`ℙ[∫ χ dμ_θ > 0] > 0`, then `log 𝔼[X_p(r)] / log r → p - ξ_p` as `r ↓ 0`, for every `p ∈ [2, P]`. -/
theorem forcedScalar_mean_increment_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ ξe : ℝ → ℝ,
      (∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
        IsInviscidExponent M p (ξe p)) →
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
      ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
        0 < M.P.toMeasure {ω | 0 < ∫ x, χ x ∂μθ ω} →
        ∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
        Tendsto (fun r ↦ ENNReal.log (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
            (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p) ∂sphereProb d)
              ∂M.P.toMeasure) *
            (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ((p - ξe p : ℝ) : EReal)) := by
  obtain ⟨c₁, hc₁, HB⟩ := forcedScalar_ae_increment_rates d hd cstar hcstar κ hκ
  obtain ⟨c₂, γ₂, hc₂, hγ₂, -, HU⟩ := forcedScalar_upper_rates d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, -, HM⟩ := forcedScalar_increments_aemeasurable d hd cstar hcstar.1
  refine ⟨min c₁ c₂, by positivity, fun c ⟨hc, hcle⟩ ↦ ?_⟩
  obtain ⟨hcle₁, hcle₂⟩ := le_min_iff.1 hcle
  obtain ⟨γ₁, hγ₁, hγ₁', HB⟩ := HB c ⟨hc, hcle₁⟩
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hle M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim χ hχ hχc h0 hE p hp
  simp only [le_min_iff] at hle
  have hθ' := hθ.mono fun ω h ↦ And.intro h.1 h.2.2
  have hp0 : 0 ≤ p := by linarith only [hp.1]
  have hup :=
    (HU γ hγ hle.2.1 M hM hrot _ (range_mono (by linarith only [hκ.1]) hγ.1.le hcle₂) ξe hξe
    lam hlam f hfc hf0 hf θ hθ').2.2 χ hχ hχc h0 p hp
  have hb := HB γ hγ hle.1 M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim
  refine tendsto_log_slope_iff.2 fun ε hε ↦ ?_
  have hlo := eventually_rpow_le_lintegral
    (fun r ↦ (HM γ hγ hle.2.2 M hM lam hlam f hfc hf0 hf θ hθ' χ hχ hχc h0 p hp0 r).2.2.1) hE (b :=
      p - ξe p + ε / 2)
    (hb.mono fun ω hω hωE ↦
      (tendsto_log_slope_iff.1 (hω χ hχ hχc h0 hωE p hp).1 (ε / 2) (half_pos hε)).mono
      fun r hr ↦ hr.1) (half_pos hε)
  filter_upwards [hlo, hup ε hε] with r h1 h2
  rw [add_assoc, add_halves] at h1
  exact ⟨h1, (lintegral_mono_ae (hθ.mono fun ω hω ↦
    (lintegral_increment_average_le_iSup (by omega) hω.1 hχ r hp0).1)).trans h2⟩

end ScalarMultifractal.Forced
