module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Inviscid.Bridge.Diffusivity
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Measure.Exists
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Spectrum.Good
import ScalarMultifractal.Forced.Spectrum.Limit
import SpontaneousStochasticity.Shell.Actions

/-!
# The dissipation measure of the small cells (proof of Proposition 13.6)

Source: `sections/14-forced.tex:191-197, 209-211`. Let `U = x + □_{m'}`. Almost surely, for every
`ε > 0` and all large `N`, every cell `Q` of scale `n = m' - N` of `U` satisfies, with `Q⁺` the cube
of scale `n + 3` with the centre of `Q`, `μ_θ(Q̄) ≤ |Q| 3^{(ε-γ)N} (M(Q⁺; θ)² + 3^{-2(1-γ)N})` and
`3^{-γN} |(∇θ)_Q|² ≤ 3^{εN} (μ_θ(Q̄)/|Q| + 3^{-(2-γ)N})`. The printed proof has these bounds in
expectation, with the moments of the errors; here the errors of all cells are at most a power of `N`
by Borel–Cantelli.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The load at the scale `r = m' - N + s`. -/
private theorem load_sq {γ : ℝ} (hγ : 0 ≤ γ) (B : ℝ) (m' s : ℤ) (N : ℕ) :
    (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * ((m' - N + s : ℤ) : ℝ)) * B) ^ 2 =
      γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + s)) * (3 : ℝ) ^ (-(2 * (1 - γ) * N)) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hγ, ← Real.rpow_mul_natCast (by norm_num),
    mul_assoc (γ * B ^ 2),
    ← Real.rpow_add (by norm_num)]
  push_cast
  ring_nf

/-- The constants of the upper bound. -/
private theorem upper_numbers {C Z γ B ε o : ℝ} (hC : 0 < C) (hZ : 0 ≤ Z) (hγ : 0 < γ)
    (m' : ℤ) (N : ℕ)
    (hA : 3 ^ d * (C * Z ^ 7 * ((Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m' + 3)))) *
      (1 + γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (3 : ℤ)))) ≤ (3 : ℝ) ^ (ε * N)) :
    3 ^ d * (C * Z ^ 7 * ((Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * ((m' - N + 3 : ℤ) : ℝ))) * (o ^ 2 +
        (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * ((m' - N + 3 : ℤ) : ℝ)) * B) ^ 2)) ≤
      (3 : ℝ) ^ ((ε - γ) * N) * (o ^ 2 + (3 : ℝ) ^ (-(2 * (1 - γ) * N))) := by
  rw [load_sq hγ.le]
  set D := γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (3 : ℤ)))
  set y := (3 : ℝ) ^ (-(2 * (1 - γ) * N))
  have hD : 0 ≤ D := by positivity
  have hy : 0 ≤ y := by positivity
  have h1 : (3 : ℝ) ^ (γ * ((m' - N + 3 : ℤ) : ℝ)) = (3 : ℝ) ^ (γ * (m' + 3)) *
    (3 : ℝ) ^ (-(γ * N)) := by
    rw [← Real.rpow_add (by norm_num)]
    push_cast
    ring_nf
  have h2 : (3 : ℝ) ^ ((ε - γ) * N) = (3 : ℝ) ^ (ε * N) * (3 : ℝ) ^ (-(γ * N)) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  have h3 : o ^ 2 + D * y ≤ (1 + D) * (o ^ 2 + y) := by
    have : 0 ≤ D * o ^ 2 := by positivity
    linarith only [this, hy]
  rw [h1, h2]
  calc _ ≤ 3 ^ d *
         (C * Z ^ 7 * ((Real.sqrt γ)⁻¹ * ((3 : ℝ) ^ (γ * (m' + 3)) * (3 : ℝ) ^ (-(γ * N)))) *
        ((1 + D) * (o ^ 2 + y))) := by gcongr
    _ = 3 ^ d * (C * Z ^ 7 * ((Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m' + 3)))) * (1 + D) *
        ((3 : ℝ) ^ (-(γ * N)) * (o ^ 2 + y)) := by ring
    _ ≤ (3 : ℝ) ^ (ε * N) * ((3 : ℝ) ^ (-(γ * N)) * (o ^ 2 + y)) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring

/-- The constants of the lower bound. -/
private theorem lower_numbers {C Z γ B ε a I : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hI : 0 ≤ I)
    (m' : ℤ) (N : ℕ)
    (hA : C * Z ^ 4 * (Real.sqrt γ * (3 : ℝ) ^ (-(γ * m')) +
      γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (0 : ℤ)))) ≤ (3 : ℝ) ^ (ε * N))
    (h : a ≤ C * Z ^ 4 * (Real.sqrt γ * (3 : ℝ) ^ (-(γ * ((m' - N : ℤ) : ℝ))) * I +
      (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * ((m' - N : ℤ) : ℝ)) * B) ^ 2)) :
    (3 : ℝ) ^ (-(γ * N)) * a ≤ (3 : ℝ) ^ (ε * N) * (I + (3 : ℝ) ^ (-((2 - γ) * N))) := by
  have hl := load_sq hγ.le B m' 0 N
  rw [add_zero] at hl
  rw [hl] at h
  set D := γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (0 : ℤ)))
  set E := Real.sqrt γ * (3 : ℝ) ^ (-(γ * m')) with hE
  set y := (3 : ℝ) ^ (-((2 - γ) * N))
  have hD : 0 ≤ D := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hy : 0 ≤ y := by positivity
  have h1 : (3 : ℝ) ^ (-(γ * N)) * (3 : ℝ) ^ (-(γ * ((m' - N : ℤ) : ℝ))) =
    (3 : ℝ) ^ (-(γ * m')) := by
    rw [← Real.rpow_add (by norm_num)]
    push_cast
    ring_nf
  have h2 : (3 : ℝ) ^ (-(γ * N)) * (3 : ℝ) ^ (-(2 * (1 - γ) * N)) = y := by
    rw [← Real.rpow_add (by norm_num)]
    exact congrArg _ (by ring)
  have h3 : 0 ≤ D * I := by positivity
  have h4 : 0 ≤ E * y := by positivity
  calc _ ≤ (3 : ℝ) ^ (-(γ * N)) * _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * Z ^ 4 * (Real.sqrt γ * ((3 : ℝ) ^ (-(γ * N)) * (3 : ℝ) ^ (-(γ * ((m' - N : ℤ) : ℝ)))) *
      I +
        D * ((3 : ℝ) ^ (-(γ * N)) * (3 : ℝ) ^ (-(2 * (1 - γ) * N)))) := by ring
    _ = C * Z ^ 4 * (E * I + D * y) := by rw [h1, h2]
    _ ≤ C * Z ^ 4 * ((E + D) * (I + y)) := mul_le_mul_of_nonneg_left (by linarith only [h3, h4])
      (by positivity)
    _ = C * Z ^ 4 * (E + D) * (I + y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

/-- **The cells of a cube at zero viscosity.** -/
theorem ae_eventually_cell_bounds (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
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
    ∀ (x : Vec d) (m' : ℤ), ∀ᵐ ω ∂M.P.toMeasure, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ cellIndex d (m' - N) m',
      (μθ ω).real (closure (cube (x + latticePt (m' - N) z) (m' - N))) ≤
        (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal * ((3 : ℝ) ^ ((ε - γ) * N) *
          (cubeOscillation (cube (x + latticePt (m' - N) z) (m' - N + 3)) (m' - N + 3) (θ ω) ^ 2 +
            (3 : ℝ) ^ (-(2 * (1 - γ) * N)))) ∧
      (3 : ℝ) ^ (-(γ * N)) * vecNormSq (cubeFaceGrad (x + latticePt (m' - N) z) (m' - N) (θ ω)) ≤
        (3 : ℝ) ^ (ε * N) * ((volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
          (μθ ω).real (closure (cube (x + latticePt (m' - N) z) (m' - N))) +
            (3 : ℝ) ^ (-((2 - γ) * N))) := by
  obtain ⟨C, γ₁, hC, hγ₁, HL⟩ := limit_cell_bounds d hd hcstar
  obtain ⟨γ₂, C₂, hγ₂, hC₂, HG⟩ := ae_eventually_cubeError_le d hd hcstar
  obtain ⟨γ₃, hγ₃, hγ₃', HS⟩ := exists_seq_ae_tendsto_dissipation d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, -, HU⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar
  refine ⟨min γ₃ (min γ₁ (min γ₂ γ₄)), lt_min hγ₃ (lt_min hγ₁ (lt_min hγ₂ hγ₄)),
    (min_le_left _ _).trans hγ₃', ?_⟩
  intro γ hγ hle M hM hrot lam hlam f hfc hf0 hf θ μθ g hθ hg hlim x m'
  simp only [le_min_iff] at hle
  have hP := ivbridge_shellLaw M hM hcstar
  have hneg := (Shell.measurePreserving_negate hP).quasiMeasurePreserving
  obtain ⟨ν, -, hν0, HS⟩ := HS γ hγ hle.1 M.P hP lam hlam f hfc hf0 hf
  have HS := HS g μθ hg (hθ.mono fun ω h ↦ h.2.1) hlim
  have hν' : Tendsto (fun j ↦ (ν j : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hν0, .of_forall fun j ↦ (ν j).2⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := tendsto_comap_iff.2 hν'
  let f2 := MemLp.toLp f (hf.restrict (Set.univ : Set (Vec d)))
  obtain ⟨B, hB0, hf2⟩ := exists_ae_abs_toLp_le hfc hf0 (hf.restrict Set.univ)
  replace hf2 := (ae_restrict_iff' .univ).1 hf2
  filter_upwards [hθ, hg, HS, hneg.ae (HU γ hγ hle.2.2.2 M.P hP),
    hneg.ae (HG γ M hM hrot hle.2.2.1 ν x m' 3),
    hneg.ae (HG γ M hM hrot hle.2.2.1 ν x m' 0)] with ω ⟨hθc, hfin, hθe⟩ ⟨hω, hgω⟩ hdis ⟨_,
      hres⟩ hG₃ hG₀ ε hε
  obtain ⟨θ₀, v, hθ₀, hθ₀e, -, hv, hvθ, -⟩ := hres lam hlam f hfc hf0 hf
  have hθθ : θ ω = θ₀ := Continuous.ae_eq_iff_eq volume hθc hθ₀ |>.1 (hθe.trans hθ₀e.symm)
  have hvθ' : TendstoLocallyUniformly (fun j ↦ v (ν j)) θ₀ atTop := fun s hs y ↦ by
    obtain ⟨t, ht, h⟩ := hvθ s hs y
    exact ⟨t, ht, hν'.eventually h⟩
  have HL := HL M hM hle.2.1 hγ hω hlam hB0 f2 (hf2.mono fun _ h ↦ h trivial) ν hν
    (fun j ↦ g (ν j) ω) (fun j ↦ hgω (ν j)) (fun j ↦ v (ν j)) θ₀
    (fun j ↦ (hv (ν j)).1) (fun j ↦ (hv (ν j)).2.2 _ (hgω (ν j))) hθ₀ hvθ' (μθ ω) hdis
  rw [hθθ]
  have e₁ : ∀ᶠ N : ℕ in atTop, 3 ^ d * (C * (C₂ * ((N : ℝ) + 1) ^ 6) ^ 7 *
    ((Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m' + 3)))) *
      (1 + γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (3 : ℤ)))) ≤ (3 : ℝ) ^ (ε * N) := by
    filter_upwards
      [eventually_mul_pow_le_rpow (3 ^ d *
      (C * C₂ ^ 7 * ((Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m' + 3)))) *
      (1 + γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (3 : ℤ))))) 42 hε] with N hN
    refine le_of_eq_of_le ?_ hN
    ring
  have e₂ : ∀ᶠ N : ℕ in atTop, C * (C₂ * ((N : ℝ) + 1) ^ 6) ^ 4 *
    (Real.sqrt γ * (3 : ℝ) ^ (-(γ * m')) +
      γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (0 : ℤ)))) ≤ (3 : ℝ) ^ (ε * N) := by
    filter_upwards [eventually_mul_pow_le_rpow (C * C₂ ^ 4 * (Real.sqrt γ * (3 : ℝ) ^ (-(γ * m')) +
      γ * B ^ 2 * (3 : ℝ) ^ (2 * (1 - γ) * (m' + (0 : ℤ))))) 24 hε] with N hN
    refine le_of_eq_of_le ?_ hN
    ring
  filter_upwards [hG₃, hG₀, e₁, e₂] with N h₃ h₀ e₁ e₂ z hz
  have hZ : 0 ≤ C₂ * ((N : ℝ) + 1) ^ 6 := by positivity
  set c := x + latticePt (m' - N) z
  have hvol : (volume (cube c (m' - N + 1))).toReal =
    3 ^ d * (volume (cube c (m' - N))).toReal := by
    rw [TwoLevel.chain_volume_cube, TwoLevel.chain_volume_cube, zpow_add_one₀ (by norm_num),
      mul_pow, mul_comm]
  constructor
  · refine ((HL c (m' - N) _ hZ).1 (h₃ z hz)).trans ?_
    rw [hvol, mul_comm (3 ^ d : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (upper_numbers hC hZ hγ.1 m' N e₁) ENNReal.toReal_nonneg
  · have h := h₀ z hz
    simp only [add_zero] at h
    exact lower_numbers hC hγ.1 (by positivity) m' N e₂ ((HL c (m' - N) _ hZ).2 h)

end ScalarMultifractal.Forced
