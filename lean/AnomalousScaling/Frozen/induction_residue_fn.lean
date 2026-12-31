module

import AnomalousScaling.Provider.induction_residue_fn
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.residueScale_step

/-!
# Lemma 14.13

AZ, `sections/14-increments.tex:105-107`: Lemma 4.2 (`induction_residue`) with `𝒮_p` replaced, in
(i), (iii), the conditions `𝓗_K` and the conclusion, by any function `𝒟` from the integers `l ≥ L₀`
to `[0, ∞]`.

* `𝒟` is a function on `{l : ℤ // n + 2 ≤ l}` (the printed domain). Its scales `m_a` are
  `residueScale`; `residueScale_ge_base` and `residueScale_step` type them.
* The condition `𝓗^𝒟_K(b)` (`14-increments.tex:124`, Definition 3.3(b) with `𝒟` for `𝒮_p`)
  is written inline (`H`), with the four clauses of `AlmostMonotone` in the same order; there is no
  new carrier. For `𝒟 = 𝒮_p` it is `AlmostMonotone` by unfolding.
* Law-free form: the law enters Lemma 4.2 only through `ν = M.nu` and `γ = M.gamma`, so the
  statement quantifies over `ν > 0` and uses one block length `h = blockLength κ γ` for the residue
  and the clock. `induction_residue` is its instance `ν = M.nu`, `𝒟 = 𝒮_p`, after `M.gamma = γ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

/-- AZ Lemma 14.13 (Lemma 4.2 for other functions): Lemma 4.2 holds with `𝒮_p` replaced, in
(i), (iii), the conditions `𝓗_K` and the conclusion, by any function `𝒟` from the integers
`l ≥ L₀` to `[0, ∞]`. -/
theorem induction_residue_fn (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (j J₀ : ℕ) (hj : 4 ≤ j) (hJ₀ : j + 2 ≤ J₀) :
    ∀ C : ℝ, 1 ≤ C → ∃ C' : ℝ,
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ ν : ℝ, 0 < ν →
    ∀ (n : ℤ) (D : {l : ℤ // n + 2 ≤ l} → ℝ≥0∞),
    ∀ p : ℝ, 2 ≤ p → ∀ res : Fin (blockLength κ γ).toNat,
      γ * blockLength κ γ ^ 9 ≤ 1 → C' * p ^ 2 * γ * blockLength κ γ ≤ 1 →
      C' * (1 + molecularRatio ν γ cstar (n + 2)) ≤ blockLength κ γ →
    -- `x a = 𝒟(m_a)`, `a ≥ 0`, and `𝓗^𝒟_K(b)`
    let x := fun a : ℕ ↦
      D ⟨residueScale n (blockLength κ γ) res a, residueScale_ge_base n _ res a⟩
    let H := fun (K : ℝ) (b : ℕ) ↦ ∀ a a' : ℕ, a ≤ a' → a' ≤ b →
      0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal K * x a' ∧
        D ⟨n + 2, le_rfl⟩ ≤ ENNReal.ofReal K * x a'
    -- (i) the conclusion of Proposition 3.9 for `𝒟`
    (∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      0 < D ⟨n + 2 + g, by omega⟩ ∧ D ⟨n + 2 + g, by omega⟩ < ⊤ ∧
      |Real.log ((D ⟨n + 2 + g, by omega⟩).toReal / (D ⟨n + 2, le_rfl⟩).toReal) -
        growthExponent d p * tau ν γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ) →
    -- (ii)
    ∀ β μ : ℕ → ℝ, (∀ a, |β a| ≤ C * Real.sqrt γ) →
      (∀ b, J₀ ≤ b → |μ b| ≤ C * γ * blockLength κ γ ^ 4) →
      (∀ b, J₀ ≤ b → |(1 + β (b - 1 - j)) * μ b - β b + β (b - 1)| ≤ C * γ) →
    -- (iii) the recurrence for `𝒟` at the steps `b ≥ J₀` at which `𝓗^𝒟_2(b − 1)` holds
      (∀ (b : ℕ) (hb : J₀ ≤ b), H 2 (b - 1) →
        let hs := residueScale_step (n := n) res (j := j) (b := b) (by omega)
        x b < ⊤ ∧
        |(x b).toReal -
            Real.exp (growthExponent d p * tau ν γ cstar
              (residueScale n (blockLength κ γ) res (b - 1)) (blockLength κ γ).toNat) *
              (D ⟨residueScale n (blockLength κ γ) res (b - 1), hs.1.trans hs.2.1⟩).toReal -
            p * μ b * (D ⟨residueScale n (blockLength κ γ) res (b - 1 - j), hs.1⟩).toReal| ≤
          C * p ^ 2 * γ *
            (D ⟨residueScale n (blockLength κ γ) res (b - 1), hs.1.trans hs.2.1⟩).toReal) →
      (∀ b : ℕ, H (3 / 2) b) ∧
      ∀ b : ℕ, J₀ ≤ b →
        |Real.log ((x b).toReal /
            (D ⟨residueScale n (blockLength κ γ) res (J₀ - 1),
              by have h0 := residueScale_ge_base n (blockLength κ γ) res (J₀ - 1)
                 rwa [Nat.cast_sub (by omega : 1 ≤ J₀), Nat.cast_one] at h0⟩).toReal) -
          growthExponent d p * ∑ a ∈ Finset.Icc J₀ b, tau ν γ cstar
            (residueScale n (blockLength κ γ) res (a - 1)) (blockLength κ γ).toNat| ≤
          C' * p * Real.sqrt γ + C' * (b - J₀ + 1) * p ^ 2 * γ :=
  by exact AnomalousScaling.Provider.induction_residue_fn d hd cstar hcstar κ hκ j J₀ hj hJ₀

end

end AnomalousScaling
