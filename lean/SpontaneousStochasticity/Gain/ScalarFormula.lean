module

public import SpontaneousStochasticity.Interfaces.Gain
public import SpontaneousStochasticity.Gain.StationaryEquation
public import SpontaneousStochasticity.Gain.SpectralBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! # The exact scalar formula for stationary comparison gradients -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Ring Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- The stationary correction is the forward comparison resolvent applied to the
projected forcing, with the negative sign of the projected weak equation. -/
theorem comparison_stationary_resolvent (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (e : Vec d) (F : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let T := comparisonCompression M
    let b := comparisonForcing M e
    Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F ↔
      F = ((-comparisonResolvent T (s / σ) b : comparisonPot P) : ComparisonL2 P) := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T := comparisonCompression M
  let b := comparisonForcing M e
  let L : comparisonPot P →L[ℝ] comparisonPot P := (s / σ) • 1 + T
  have hT : star T = -T := comparisonCompression_skew hB hρ hbound
    (comparison_matrix_skew hskew)
  have hL : IsUnit L := comparison_skew_shift_isUnit T hT (div_pos hs hσ)
  have hnorm (U : comparisonPot P) :
      s • U + σ • T U = -(σ • b) ↔ L U = -b := by
    have hc : σ • L U = s • U + σ • T U := by
      change σ • ((s / σ) • U + T U) = _
      rw [smul_add, smul_smul, mul_div_cancel₀ s hσ.ne']
    rw [← hc, ← smul_neg, smul_right_inj hσ.ne']
  have hu (U : comparisonPot P) : L U = -b ↔ U = -L⁻¹ʳ b := by
    constructor
    · intro h
      have hh := congrArg (fun x => L⁻¹ʳ x) h
      change (L⁻¹ʳ * L) U = L⁻¹ʳ (-b) at hh
      rw [map_neg, Ring.inverse_mul_cancel _ hL, one_apply_eq_self] at hh
      exact hh
    · rintro rfl
      rw [map_neg]
      change -((L * L⁻¹ʳ) b) = -b
      rw [Ring.mul_inverse_cancel _ hL, one_apply_eq_self]
  dsimp only
  have heq := comparison_stationary_equation hP hB hρ hbound s σ e F
  dsimp only at heq
  rw [heq]
  change (∃ U : comparisonPot P, (U : ComparisonL2 P) = F ∧ _) ↔ _
  constructor
  · rintro ⟨U, rfl, hU⟩
    exact congrArg Subtype.val ((hu U).mp ((hnorm U).mp hU))
  · intro h
    exact ⟨-L⁻¹ʳ b, h.symm, (hnorm _).mpr ((hu _).mpr rfl)⟩

private theorem comparison_loading_ae (F : ComparisonL2 P) (e : Vec d) :
    ((comparisonLoading P e + F : ComparisonL2 P) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + F ω := by
  filter_upwards [Lp.coeFn_add (comparisonLoading P e) F,
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)] with ω h₁ h₂
  simpa only [Pi.add_apply, h₂, Function.const_apply] using h₁

theorem comparison_loading_inner (e : Vec d) (F₁ F₂ : ComparisonL2 P) :
    ⟪comparisonLoading P e + F₁, comparisonLoading P e + F₂⟫_ℝ =
      ∫ ω, ⟪HilbertVec.ofVec e + F₁ ω, HilbertVec.ofVec e + F₂ ω⟫_ℝ ∂P.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [comparison_loading_ae F₁ e, comparison_loading_ae F₂ e] with ω h₁ h₂
  change ⟪(comparisonLoading P e + F₁ : ComparisonL2 P) ω,
    (comparisonLoading P e + F₂ : ComparisonL2 P) ω⟫_ℝ = _
  rw [h₁, h₂]

theorem comparison_const_inner (hP : ShellLaw d gamma cstar P) (e : Vec d)
    (U : comparisonPot P) :
    ⟪comparisonLoading P e, (U : ComparisonL2 P)⟫_ℝ = 0 := by
  rw [← (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right U,
    comparison_projection_const hP, inner_zero_left]

theorem comparison_const_inner_self (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1) :
    ⟪comparisonLoading P e, comparisonLoading P e⟫_ℝ = 1 := by
  rw [L2.inner_def]
  calc
    _ = ∫ _ : ShellSequence d, (1 : ℝ) ∂P.toMeasure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)]
        with ω hω
      change ⟪comparisonLoading P e ω, comparisonLoading P e ω⟫_ℝ = 1
      rw [hω, Function.const_apply, real_inner_self_eq_norm_sq, he, one_pow]
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

theorem comparison_meanFlux_scalar_inner
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (s σ : ℝ) (e : Vec d) (F : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let G := comparisonLoading P e + F
    Interfaces.Gain.clippedEffectiveDiffusivity P σ B e s F =
      ⟪comparisonLoading P e, s • G + σ • M G⟫_ℝ := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let G := comparisonLoading P e + F
  let J := s • G + σ • M G
  have hJ := comparison_flux_ae hB hρ hbound s σ e F
  change ⟪HilbertVec.ofVec e, ∫ ω, Grad.shellSkewFlux s (fun ω x => σ • B ω x)
    (fun ω => HilbertVec.ofVec e + F ω) ω ∂P.toMeasure⟫_ℝ = ⟪comparisonLoading P e, J⟫_ℝ
  rw [← integral_congr_ae hJ, ← integral_inner ((Lp.memLp J).integrable (by norm_num)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)] with ω hω
  change ⟪HilbertVec.ofVec e, J ω⟫_ℝ = ⟪comparisonLoading P e ω, J ω⟫_ℝ
  rw [hω, Function.const_apply]

/-- The normalized effective scalar is the viscosity plus the resolvent form
of the projected forcing, as in sections/04-fixed-cutoff.tex:817. -/
theorem comparison_scalar_formula (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (F : ComparisonL2 P)
    (hF : Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let T := comparisonCompression M
    let b := comparisonForcing M e
    Interfaces.Gain.clippedEffectiveDiffusivity P σ B e s F =
      s + σ * ⟪b, comparisonResolvent T (s / σ) b⟫_ℝ := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T := comparisonCompression M
  let b := comparisonForcing M e
  let c := comparisonLoading P e
  let U := comparisonResolvent T (s / σ) b
  have hskewL2 (x y : ComparisonL2 P) : ⟪x, M y⟫_ℝ = -⟪M x, y⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [comparisonBoundedMultiplier_ae hB hρ hbound x,
      comparisonBoundedMultiplier_ae hB hρ hbound y] with ω hx hy
    change ⟪x ω, M y ω⟫_ℝ = -⟪M x ω, y ω⟫_ℝ
    rw [hx, hy, comparison_matrix_skew hskew, neg_neg]
  have hdiag : ⟪c, M c⟫_ℝ = 0 := by
    have h := hskewL2 c c
    rw [real_inner_comm c (M c)] at h
    linarith only [h]
  have hh := (comparison_stationary_resolvent hP hB hρ hbound hskew hs hσ e F).mp hF
  dsimp only
  have hflux := comparison_meanFlux_scalar_inner hB hρ hbound s σ e F
  dsimp only at hflux
  rw [hflux, hh]
  change ⟪c, s • (c + (-U : comparisonPot P).val) + σ • M (c + (-U : comparisonPot P).val)⟫_ℝ
    = s + σ * ⟪b, U⟫_ℝ
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, map_add,
    inner_add_right, inner_add_right, hdiag, zero_add, comparison_const_inner hP,
    comparison_const_inner_self e he, add_zero, mul_one, hskewL2, Submodule.coe_neg,
    inner_neg_right, neg_neg, ← (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_right]
  rfl

end SpontaneousStochasticity.Gain
