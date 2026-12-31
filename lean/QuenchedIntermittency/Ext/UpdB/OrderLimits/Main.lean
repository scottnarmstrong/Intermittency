module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.sphereProb
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
public import QuenchedIntermittency.Frozen.Defs.criticalCoeff
public import QuenchedIntermittency.Frozen.Defs.strainProfile
public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Order.isModelZeroShellLaw_of_isShellLaw
import AnomalousScaling.Model.Core.Facts
import QuenchedIntermittency.Ext.UpdB.OrderLimits.Coincide
import QuenchedIntermittency.Ext.UpdB.OrderLimits.LowerRate
import QuenchedIntermittency.Ext.UpdB.OrderLimits.Viscous

/-! # Quenched and annealed exponents at the orders of Step 8, from the window bound

§11, Step 8. The two theorems of Step 8 are proved here from the window bound of Step 8.4 alone,
which is an explicit hypothesis: at each order of the range, for `N ≥ k_in + 2` and a viscosity
small depending on `N`, the far-cell moment of a cube of scale `l + 2 ≤ 0` with `l ≥ -N + k_in` is
at least `cwin ^ p` times the structure function, for all unit slopes, with probability at least
`1 - 1/500`. The scale inequality of Step 8.1 is not a hypothesis, since it holds at every order
`p ≤ Λ γ ^ (-1/2)` with a rate which costs only a power of `N` at the depth `k_N`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

/-- For small `γ` the largest order `Λ γ ^ (-1/2)` is at least two. -/
private theorem order_two_le_wide {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) := by
  refine ⟨(Λ / 2) ^ (2 : ℝ), by positivity, fun γ hγ hle ↦ ?_⟩
  have h := Real.rpow_le_rpow_of_nonpos hγ hle (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * -(1 / 2) = -1 by norm_num,
    Real.rpow_neg_one] at h
  have h' := mul_le_mul_of_nonneg_left h hΛ.le
  have h₂ : Λ * (Λ / 2)⁻¹ = 2 := by field_simp
  linarith only [h', h₂]

/-- The conclusion of Step 8 for the laws which satisfy the window bound. At each order of the range
the bound holds with one of two window constants, which are chosen before the threshold for `γ`. -/
theorem order_coincide_of_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {cw₁ cw₂ : ℝ} (hcw₁ : cw₁ ∈ Set.Ioc 0 1)
    (hcw₂ : cw₂ ∈ Set.Ioc 0 1) {Λ : ℝ} (hΛ : 0 < Λ) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))), ∃ cw : ℝ, (cw = cw₁ ∨ cw = cw₂) ∧
        ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 ∧ ∃ kin : ℤ, ∀ N : ℕ, kin + 2 ≤ N →
          ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
          ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
            M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
              hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500)) →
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
              atTop (𝓝 (μf q : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := order_lower_rate_of_window d hd cstar hcstar hcw₁ hΛ
  obtain ⟨γ₂, hγ₂, H₂⟩ := order_lower_rate_of_window d hd cstar hcstar hcw₂ hΛ
  obtain ⟨γ₃, hγ₃, H₃⟩ := order_coincide_of_lower_rates d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := order_wide_lt_extended hΛ
  obtain ⟨γ₅, hγ₅, H₅⟩ := order_two_le_wide hΛ
  refine ⟨min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hle
  refine ⟨H₅ γ hγ h₅, fun M hM hrot hwin ↦ H₃ γ hγ h₃ M hM hrot _ (H₄ γ hγ h₄) ?_⟩
  intro μ hμ p hp x hx
  obtain ⟨cw, rfl | rfl, hw⟩ := hwin p hp
  · exact H₁ γ hγ h₁ M hM hrot μ hμ p hp x hx hw
  · exact H₂ γ hγ h₂ M hM hrot μ hμ p hp x hx hw

/-- Step 8(a) of the proof of Theorem 3.19 from the window bound `hwin` of Step 8.4 at the small
orders. The conclusion is that of the statement `spatialAvg_coincide_small_orders`. -/
theorem spatialAvg_coincide_small_orders_of_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hwin : ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ Λ : ℝ, 0 < Λ →
      Λ < min (d / (2 * Creg)) (Real.sqrt (d / (2 * Creg * Real.log 3))) →
      ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ γw : ℝ, 0 < γw ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γw →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
        haveI : NeZero d := ⟨by omega⟩
        ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 ∧ ∃ kin : ℤ, ∀ N : ℕ, kin + 2 ≤ N →
          ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
          ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
            M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
              hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500)) :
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
              atTop (𝓝 (μf q : EReal)) := by
  obtain ⟨Creg, hCreg, H⟩ := hwin
  refine ⟨Creg, hCreg, fun Λ hΛ hlt ↦ ?_⟩
  obtain ⟨cw, hcw, γw, hγw, H⟩ := H Λ hΛ hlt
  obtain ⟨γ₀, hγ₀, H₀⟩ := order_coincide_of_window d hd cstar hcstar hcw hcw hΛ
  refine ⟨min γw γ₀, lt_min hγw hγ₀, fun γ hγ hle ↦ ?_⟩
  obtain ⟨h₂, H₀⟩ := H₀ γ hγ (hle.trans (min_le_right ..))
  exact ⟨h₂, fun M hM hrot ↦ H₀ M hM hrot fun p hp ↦
    ⟨cw, .inl rfl, H γ hγ (hle.trans (min_le_left ..)) M hM hrot p hp⟩⟩

/-- Step 8(b) of the proof of Theorem 3.19 from the window bounds of Step 8.4: `hsmall` at the small
orders, for every law, and `hcrit` at the orders between `Λ₀ γ ^ (-1/2)` and `Λ γ ^ (-1/2)`, with
constants chosen before the law of the shell. The conclusion is that of the statement
`spatialAvg_coincide_below_critical`. -/
theorem spatialAvg_coincide_below_critical_of_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hsmall : ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ Λ : ℝ, 0 < Λ →
      Λ < min (d / (2 * Creg)) (Real.sqrt (d / (2 * Creg * Real.log 3))) →
      ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ γw : ℝ, 0 < γw ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γw →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
        haveI : NeZero d := ⟨by omega⟩
        ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 ∧ ∃ kin : ℤ, ∀ N : ℕ, kin + 2 ≤ N →
          ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
          ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
            M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
              hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500))
    (hcrit : ∀ (Υ : ℝ → ℝ) (Λ₀ Λ : ℝ), 0 < Λ₀ → Λ₀ < Λ →
      ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ γw : ℝ, 0 < γw ∧
      haveI : NeZero d := ⟨by omega⟩
      ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
        have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
        strainProfile cstar ρ hρ₀ = Υ → (Λ : EReal) < criticalCoeff cstar ρ hρ₀ →
      ∀ γ : ℝ, 0 < γ → γ ≤ γw →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      ∀ p ∈ Set.Icc (Λ₀ * γ ^ (-(1 / 2 : ℝ))) (Λ * γ ^ (-(1 / 2 : ℝ))), 2 ≤ p →
        ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 ∧ ∃ kin : ℤ, ∀ N : ℕ, kin + 2 ≤ N →
          ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
          ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
            M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
              hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Υ : ℝ → ℝ) (Λ : ℝ), 0 < Λ →
    ∃ γcr : ℝ, 0 < γcr ∧
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
      have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
      strainProfile cstar ρ hρ₀ = Υ → (Λ : EReal) < criticalCoeff cstar ρ hρ₀ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γcr →
      2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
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
              atTop (𝓝 (μf q : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, hCreg, HA⟩ := hsmall
  intro Υ Λ hΛ
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hCreg
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  obtain ⟨Λ₀, hΛ₀, hlt⟩ := exists_between
    (show 0 < min (d / (2 * Creg)) (Real.sqrt (d / (2 * Creg * Real.log 3))) by positivity)
  obtain ⟨cw₁, hcw₁, γ₁, hγ₁, HA⟩ := HA Λ₀ hΛ₀ hlt
  have hB : ∃ cw₂ ∈ Set.Ioc (0 : ℝ) 1, ∃ γ₂ : ℝ, 0 < γ₂ ∧
      ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
        have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
        strainProfile cstar ρ hρ₀ = Υ → (Λ : EReal) < criticalCoeff cstar ρ hρ₀ →
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      ∀ p, Λ₀ * γ ^ (-(1 / 2 : ℝ)) < p → p ≤ Λ * γ ^ (-(1 / 2 : ℝ)) → 2 ≤ p →
        ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 ∧ ∃ kin : ℤ, ∀ N : ℕ, kin + 2 ≤ N →
          ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
          ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
            M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw₂ l
              hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500) := by
    rcases lt_or_ge Λ₀ Λ with h | h
    · obtain ⟨cw₂, hcw₂, γ₂, hγ₂, H⟩ := hcrit Υ Λ₀ Λ hΛ₀ h
      exact ⟨cw₂, hcw₂, γ₂, hγ₂, fun ρ hρ hΥ hc γ hγ hle M hM hrot hMρ p hp hp' ↦
        H ρ hρ hΥ hc γ hγ hle M hM hrot hMρ p ⟨hp.le, hp'⟩⟩
    · refine ⟨1, by norm_num, 1, one_pos, fun ρ hρ _ _ γ hγ _ M _ _ _ p hp hp' ↦ ?_⟩
      exact absurd (hp.trans_le hp') (not_lt.2 (by gcongr))
  obtain ⟨cw₂, hcw₂, γ₂, hγ₂, HB⟩ := hB
  obtain ⟨γ₀, hγ₀, H₀⟩ := order_coincide_of_window d hd cstar hcstar hcw₁ hcw₂ hΛ
  refine ⟨min γ₀ (min γ₁ γ₂), lt_min hγ₀ (lt_min hγ₁ hγ₂), fun ρ hρ hΥ hc γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h₂, H₀⟩ := H₀ γ hγ hle.1
  refine ⟨h₂, fun M hM hrot hMρ ↦ H₀ M hM hrot fun p hp ↦ ?_⟩
  rcases le_or_gt p (Λ₀ * γ ^ (-(1 / 2 : ℝ))) with h | h
  · exact ⟨cw₁, .inl rfl, HA γ hγ hle.2.1 M hM hrot p ⟨hp.1, h⟩⟩
  · exact ⟨cw₂, .inr rfl, HB ρ hρ hΥ hc γ hγ hle.2.2 M hM hrot hMρ p h hp.2 hp.1⟩

end

end QuenchedIntermittency
