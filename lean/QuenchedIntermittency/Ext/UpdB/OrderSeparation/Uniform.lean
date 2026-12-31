module

public import Mathlib.Analysis.Convex.Function
public import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Inputs
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.Window.Objects
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Law
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Profile
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Rates
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Threshold
import QuenchedIntermittency.Ext.UpdB.Strain.Profile

/-! # Part (b) of Theorem 3.19 with a threshold uniform over the laws of one profile

`sections/12-order.tex:533-554` (Steps 9b-9d of the proof of Theorem 3.19), from the statements of
Step 6 and Step 8(b).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The critical coefficient depends on the law only through the profile. -/
theorem criticalCoeff_congr [NeZero d] {cstar : ℝ} {ρ ρ' : ProbabilityMeasure (ShellField d)}
    {hρ : IsModelZeroShellLaw cstar ρ} {hρ' : IsModelZeroShellLaw cstar ρ'}
    (h : strainProfile cstar ρ hρ = strainProfile cstar ρ' hρ') :
    criticalCoeff cstar ρ hρ = criticalCoeff cstar ρ' hρ' := by
  unfold criticalCoeff
  rw [h]

/-- The local moments of Step 8 over the cell `A_* = □_{-2}` are the spatial averages. -/
theorem spatialAvg_eq_unit_cell [NeZero d] (p : ℝ) (k : ℕ) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    (cellAvg {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt (-2) (0 : Fin d → ℤ)) (-2)}
      fun y ↦ Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
        (-((k : ℤ) + 2)) ω) ξ) ^ p) =
      inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω := by
  have h : {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈
      cube (latticePt (-2) (0 : Fin d → ℤ)) (-2)} = cellIndex d (-((k : ℤ) + 2)) (0 - 2) := by
    rw [TwoLevel.latticePt_zero, AnomalousScaling.cube_zero_eq]
    rfl
  rw [h]
  rfl

/-- Theorem 3.19(b) in the uniform form of Step 9 (`12-order.tex:519`, `12-order.tex:554`): for a
profile function `Υ` and `ε ∈ (0, 1/2)` one threshold `γ_ε` serves every law of the shell with
`strainProfile = Υ`. The conclusion is that of the theorem. The hypotheses are the statements of
Steps 6 and 8(b). -/
theorem order_of_separation_uniform_of_steps (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlow : LowerProfileInput d hd cstar hcstar)
    (hcrit : BelowCriticalInput d hd cstar hcstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Υ : ℝ → ℝ) (ε : ℝ), 0 < ε → ε < 1 / 2 → ∃ γε : ℝ, 0 < γε ∧
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
      have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
      strainProfile cstar ρ hρ₀ = Υ → ∀ Λc : ℝ, criticalCoeff cstar ρ hρ₀ = (Λc : EReal) →
      ∀ γ : ℝ, 0 < γ → γ ≤ γε →
      let pm : ℝ := (1 - ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      let pp : ℝ := (1 + ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      2 < pm ∧ pm < pp ∧ pp < γ ^ (-(3 / 4 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf : ℝ → ℝ, ConvexOn ℝ (Set.Icc 2 (γ ^ (-(3 / 4 : ℝ)))) ξf ∧
        (∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ))), ∀ x : ℝ,
          IsInviscidExponent M p x ↔ x = ξf p) ∧
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        (0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) ∨ HasPropertyAN M ∨
          ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let Qp : ℝ → EReal := fun p ↦ upperLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Qm : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Am : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))
        (∀ p : ℝ, 2 ≤ p → p ≤ pm → Qm p = ((ξf p : ℝ) : EReal) ∧ Qp p = ((ξf p : ℝ) : EReal)) ∧
        (∀ p : ℝ, pp < p → Qp p < Am p) ∧
        sInf {r : ℝ | 2 ≤ r ∧ Qp r < Am r} ∈ Set.Icc pm pp := by
  have : NeZero d := ⟨by omega⟩
  intro Υ ε hε hε₁
  by_cases hex : ∃ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ),
      strainProfile cstar ρ hρ = Υ
  swap
  · exact ⟨1, one_pos, fun ρ hρ hΥ ↦ (hex ⟨ρ, _, hΥ⟩).elim⟩
  obtain ⟨ρ₁, hρ₁, hΥ₁⟩ := hex
  obtain ⟨Λ, -, hΛ, -, hΛ₀, -, -, -, hD, -⟩ := strainProfile_critical_terminal cstar ρ₁ hρ₁
  obtain ⟨-, -, -, hsm, -, -⟩ := strainProfile_analytic_properties cstar ρ₁ hρ₁
  rw [hΥ₁] at hD hsm
  have hεΛ : 0 < ε * Λ := mul_pos hε hΛ₀
  have hm₀ : 0 < (1 - ε) * Λ := mul_pos (by linarith only [hε₁]) hΛ₀
  have hmΛ : (1 - ε) * Λ < Λ := by linarith only [hεΛ]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1 + ε / 2) * Λ := ⟨_, rfl⟩
  have hΛb : Λ < b := by linarith only [hb, hεΛ]
  have hbp : b < (1 + ε) * Λ := by linarith only [hb, hεΛ]
  obtain ⟨a, η, ha, hab, hη, hη₁, hsec⟩ := exists_secant_parameters (hΛ₀.trans hΛb)
    ((hsm.differentiable (by simp)) b) (hD b hΛb)
  obtain ⟨γ₁, hγ₁, H₁⟩ :=
    exponent_profile_bounds_of_lower_profile d hd cstar hcstar hlow a b ha hab η hη hη₁
  obtain ⟨γ₂, hγ₂, H₂⟩ := hcrit Υ ((1 - ε) * Λ) hm₀
  obtain ⟨γ₃, hγ₃, H₃⟩ := orderSep_exponents d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := orderSep_active_energy_pos d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, H₅⟩ := orderSep_lowerLogRate_structureFn_ge d hd cstar hcstar
  obtain ⟨γ₆, hγ₆, H₆⟩ := exists_order_range_threshold hm₀ ((1 + ε) * Λ)
  refine ⟨min (min γ₁ γ₂) (min (min γ₃ γ₄) (min γ₅ γ₆)), by positivity, ?_⟩
  intro ρ hρ hρ₀ hΥ Λc hΛc γ hγ hle pm pp
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅, hle₆⟩ := hle
  obtain rfl : Λc = Λ := EReal.coe_injective
    (hΛc.symm.trans ((criticalCoeff_congr (hΥ.trans hΥ₁.symm)).trans hΛ))
  have hc : 0 < γ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hγ _
  obtain ⟨hpm, hpp⟩ := H₆ γ hγ hle₆
  have hmp : pm < pp := mul_lt_mul_of_pos_right (hmΛ.trans (hΛb.trans hbp)) hc
  refine ⟨hpm, hmp, hpp, fun M hM hrot hzero ↦ ?_⟩
  obtain ⟨hint, ξf, hcv, hξ, -, hμex, hup⟩ := H₃ γ hγ hle₃ M hM hrot
  refine ⟨hint, ξf, hcv, hξ, hμex, fun μ hμ ↦ ?_⟩
  -- the secant between the orders `aγ^{-1/2}` and `bγ^{-1/2}`
  obtain ⟨hmem, H₁⟩ := H₁ γ hγ hle₁
  have ham := hmem a ⟨le_rfl, hab.le⟩
  have hbm := hmem b ⟨hab.le, le_rfl⟩
  have H₁ := H₁ ρ hρ₀ M hM hrot hzero
  rw [hΥ] at H₁
  have hxa := (hξ _ ham _).2 rfl
  have hxb := (hξ _ hbm _).2 rfl
  have hcod := hsec _ _ ((H₁ b ⟨hab.le, le_rfl⟩).2 _ hxb).1 ((H₁ a ⟨le_rfl, hab.le⟩).2 _ hxa).2
  rw [← secant_codimension_scaled hab hc] at hcod
  have hbpp : b * γ ^ (-(1 / 2 : ℝ)) < pp := mul_lt_mul_of_pos_right hbp hc
  -- the events
  obtain ⟨-, H₂⟩ := H₂ ρ hρ hΥ (hΛc ▸ EReal.coe_lt_coe_iff.2 hmΛ) γ hγ hle₂
  obtain ⟨-, ξg, _, hξg, -, -, H₂⟩ := H₂ M hM hrot hzero
  filter_upwards [hup, (H₂ μ hμ).2, H₄ γ hγ hle₄ M hM hrot μ hμ] with ω hω₁ hω₂ hω₃ ξ hξ₁ hactive e' he' Qp Qm Am
  have hpos := hω₃ ξ hξ₁ hactive
  have hzero' : latticePt (-2) (0 : Fin d → ℤ) = (0 : Vec d) := TwoLevel.latticePt_zero _
  have hlim := (hω₂ (-2) 0 (by rw [hzero']) ξ hξ₁ (by rwa [hzero'])).1
  simp only [spatialAvg_eq_unit_cell] at hlim
  have hbelow (p : ℝ) (hp : 2 ≤ p) (hpm' : p ≤ pm) :
      Qm p = ((ξf p : ℝ) : EReal) ∧ Qp p = ((ξf p : ℝ) : EReal) ∧ Am p = ((ξf p : ℝ) : EReal) := by
    have hx := (hξ p ⟨hp, hpm'.trans (hmp.trans hpp).le⟩ _).2 rfl
    have h := hlim p ⟨hp, hpm'⟩
    rw [← (hξg p ⟨hp, hpm'⟩ _).1 hx] at h
    exact ⟨h.liminf_eq, h.limsup_eq, (hx e' he').liminf_eq⟩
  have habove (p : ℝ) (hp : pp < p) : Qp p < Am p :=
    (upperLogRate_spatial_lt_line ξ hξ₁ ω (two_pos.trans_le hbm.1) (hbpp.trans hp)
      (hω₁ _ hbm ξ hξ₁) hcod).trans_le
      (H₅ γ hγ hle₅ M hM hrot e' he' _ _ p _ _ (two_pos.trans_le ham.1)
        (mul_lt_mul_of_pos_right hab hc) (hbpp.trans hp) hxa hxb)
  exact ⟨fun p hp hp' ↦ ⟨(hbelow p hp hp').1, (hbelow p hp hp').2.1⟩, habove,
    sInf_strict_order_mem hpm.le hmp.le
      (fun p hp hp' ↦ (hbelow p hp hp').2.1.trans (hbelow p hp hp').2.2.symm) habove⟩

end QuenchedIntermittency
