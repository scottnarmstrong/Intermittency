module

public import QuenchedIntermittency.Ext.UpdB.OrderLimits.Main
public import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Inputs
import IntermittentField.Exponents.Second.Step
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Main

/-! # Quenched and annealed exponents coincide at the orders of Step 8

Section 11, Step 8 (`sections/12-order.tex:428-517`): the window bound of Step 8.4 is supplied to the two
theorems of Step 8.5. At small orders the result has no further hypothesis. Below the critical coefficient it
follows from the lower profile of Step 6. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

/-- The window bound of Step 8.4 at the small orders, for one unit vector at each order. -/
private theorem window_small_orders (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ Λ : ℝ, 0 < Λ →
      Λ < min (d / (2 * Creg)) (Real.sqrt (d / (2 * Creg * Real.log 3))) →
      ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ γw : ℝ, 0 < γw ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γw →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
        haveI : NeZero d := ⟨by omega⟩
        ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 ∧ ∃ kin : ℤ, ∀ N : ℕ, kin + 2 ≤ N →
          ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
          ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
            M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
              hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, hCreg, H⟩ := order_window_lower_small_orders d hd cstar hcstar (κ := 3 / 4) (by norm_num)
  refine ⟨Creg, hCreg, fun Λ hΛ hlt ↦ ?_⟩
  obtain ⟨C₅, -, cw, hcw, γw, hγw, H⟩ := H Λ hΛ hlt
  refine ⟨cw, hcw, γw, hγw, fun γ hγ hle M hM hR p hp ↦
    ⟨Pi.single 0 1, extwo_vecNorm_single 0,
      max (2 * blockLength (3 / 4) γ) ⌈OrderLocalWindow.windowDepthConst d C₅ * p⌉ + 2, fun N _ ↦ ?_⟩⟩
  obtain ⟨ν₂, hν₂, H⟩ := H γ hγ hle M hM hR p hp _ (extwo_vecNorm_single 0) N
  exact ⟨ν₂, hν₂, fun ν hν hle' l hnl hl hl0 ↦ H ν hν hle' l hnl (by omega) hl0⟩

/-- Step 8(a) of the proof of Theorem 3.19 (`12-order.tex:428–432`, e.ord7.coincide): quenched equals annealed
at small orders, for every law. `C_reg` first; for `0 < Λ < min(d/(2C_reg), (d/(2C_reg log
3))^{1/2})` a threshold `γ_low`; for `γ ≤ γ_low` and every law, with `p_max = Λγ^{−1/2} ≥ 2`: function
witnesses `ξf`, `μf` for the exponents `ξ_p` (`p ∈ [2, p_max]`) and `μ_q` (`q ∈ [1, p_max/2]`), fixed before
the sample; an energy measure exists; and almost surely, for every cell `U = latticePt m' z + □_{m'} ⊆ A_*`,
every unit `ξ` with `μ_ξ(U) > 0` and all such `p`, `q`, the local moments `⨍_{Q ∈ 𝒞_{−N}(U)} |𝔹_Qξ|^p` and
`⨍_{Q ∈ 𝒞_{−N}(U)} (ξ·|Q|⁻¹M_γ(Q)ξ)^q` have logarithmic rates `ξ_p`, `μ_q` (real limits). -/
theorem spatialAvg_coincide_small_orders (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ Λ : ℝ, 0 < Λ →
      Λ < min (d / (2 * Creg)) (Real.sqrt (d / (2 * Creg * Real.log 3))) →
    ∃ γlow : ℝ, 0 < γlow ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γlow →
      2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let pmax : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf μf : ℝ → ℝ,
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξf p) ∧
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ x : ℝ, IsDissipationExponent M q x ↔ x = μf q) ∧
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ (N : ℤ), 2 ≤ N →
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          ∫ ξ, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
            (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
              μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
              (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d) M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
        cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
        let I : ℕ → Set (Fin d → ℤ) := fun k ↦
          {y | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
        let Q : ℕ → (Fin d → ℤ) → Set (Vec d) := fun k y ↦
          cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2))
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
          (∀ p ∈ Set.Icc (2 : ℝ) pmax,
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
                  (-((k : ℤ) + 2)) ω) ξ) ^ p)) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (ξf p : EReal))) ∧
          ∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2),
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                vecDot ξ (matVecMul (((volume (Q k y)).toReal)⁻¹ • μ ω (Q k y)) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (μf q : EReal)) :=
  spatialAvg_coincide_small_orders_of_window d hd cstar hcstar (window_small_orders d hd cstar hcstar)

/-- Step 8(b) from the lower profile of Step 6: the hypothesis and the conclusion are the statements of
`structureFn_lower_profile` and `spatialAvg_coincide_below_critical`. -/
theorem belowCriticalInput_of_lower_profile (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlow : LowerProfileInput d hd cstar hcstar) :
    BelowCriticalInput d hd cstar hcstar := by
  have : NeZero d := ⟨by omega⟩
  refine spatialAvg_coincide_below_critical_of_window d hd cstar hcstar
    (window_small_orders d hd cstar hcstar) fun Υ Λ₀ Λ hΛ₀ hΛ ↦ ?_
  obtain ⟨C₅, -, cw, hcw, γw, hγw, H⟩ := order_window_lower_below_critical d hd cstar hcstar (κ := 3 / 4)
    (by norm_num) (fun Λ₀ Λ₁ h₀ h₁ ε hε hε' ↦ by
      obtain ⟨cm, hcm, hcm₁, γlo, hγlo, -, -, H⟩ := hlow Λ₀ Λ₁ h₀ h₁ ε hε hε'
      exact ⟨cm, hcm, hcm₁, γlo, hγlo, fun γ hγ hle M hM hRot t ht ↦
        ((H γ hγ hle M hM hRot).2 t ht).1⟩) Υ hΛ₀ hΛ.le
  refine ⟨cw, hcw, γw, hγw, fun ρ hρ hprof hcrit γ hγ hle M hM hR hMρ p hp _ ↦
    ⟨Pi.single 0 1, extwo_vecNorm_single 0,
      max (2 * blockLength (3 / 4) γ) ⌈OrderLocalWindow.windowDepthConst d C₅ * p⌉ + 2, fun N _ ↦ ?_⟩⟩
  subst hMρ
  obtain ⟨ν₂, hν₂, H⟩ := H γ hγ hle M hM hR hprof hcrit p hp _ (extwo_vecNorm_single 0) N
  exact ⟨ν₂, hν₂, fun ν hν hle' l hnl hl hl0 ↦ H ν hν hle' l hnl (by omega) hl0⟩

end

end QuenchedIntermittency
