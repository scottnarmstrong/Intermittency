module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Exponents.Second.Pass2.Integrate
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Second.Pass2.Two
import IntermittentField.Exponents.Second.Pass2.UpperBound

/-!
# (11.22), before averaging over the directions (08:241-244, `(e.ex.two)`, second inequality)

For `N ≥ 2`, `1 ≤ q ≤ p*/2` and **every** unit `ξ`,
`3^{γqN} 𝔼 ⨍_{Q ∈ 𝒞_{-N}(A_*)} (ξ·𝕐_Q ξ)^q ≤ C_{p,γ} (N+3)^{24q} 𝒮⁰_{2q}(N)`
(`exenergy_two_dir`). It is the pointwise cell bound with the oscillation sum and the limit `ν ↓ 0`
(`extwo_core_upper_dir`); `extwo_two` integrates the same bound over `ξ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- **(11.22), upper inequality, one direction.** -/
theorem exenergy_two_dir (d : ℕ)
    (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ crg₀ : ℝ, 0 < crg₀ ∧ ∀ crg : ℝ, 0 < crg → crg ≤ crg₀ →
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧ ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        extwoAvgY M μ N q ξ < ⊤ ∧
        ENNReal.ofReal ((3 : ℝ) ^ (γ * q * N)) * extwoAvgY M μ N q ξ ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q)) *
            inviscidStructureFn M e' (2 * q) N hN := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γu, hγu, HUp⟩ := extwo_core_upper_dir d hd cstar hcstar
  obtain ⟨crg₀, hcrg₀, HI⟩ := extwo_two_inputs d hd cstar hcstar κ hκ
  refine ⟨crg₀, hcrg₀, fun crg hcrg hle ↦ ?_⟩
  obtain ⟨γI, hγI, HI'⟩ := HI crg hcrg hle
  refine ⟨min γu γI, lt_min hγu hγI, fun γ hγ hγle ↦ ?_⟩
  simp only [le_min_iff] at hγle
  obtain ⟨hγ1, hγ2⟩ := hγle
  obtain ⟨hp4, HIq⟩ := HI' γ hγ hγ2
  refine ⟨hp4, fun q hq hqp ↦ ?_⟩
  obtain ⟨Cos, hCos, HIM⟩ := HIq q hq hqp
  obtain ⟨C, hC, HU⟩ := HUp γ hγ hγ1 q hq Cos hCos
  refine ⟨C, hC, fun M hM hrot μ hμ e' he ξ hξ N hN ↦ ?_⟩
  obtain ⟨hS, hosc⟩ := HIM M hM hrot
  have h := HU M hM hrot hS hosc μ hμ e' he ξ hξ N hN
  refine ⟨h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hS e' he N hN).2), ?_⟩
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_left_comm, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  simp

end IntermittentField
