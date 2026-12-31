module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.chainOscillation
public import LagrangianIntermittency.Cubes.Oscillation.Terms
import IntermittentField.Frozen.chainOscillation_le
import LagrangianIntermittency.Cubes.Oscillation.Majorant

/-! # The backward chain as a weighted sum (Proposition 4.3, `e.cubes.chain`)

*The intermittent field*'s Lemma 4.5 (`(4.13)`) with the weights of the proof of Proposition 4.3. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace LagrangianIntermittency

open IntermittentField

/-- The majorant of the oscillation `M_j(Q)`: with `Hb = k_b + 2`, `J = m - k_b - 3`, `α = log 2/Hb`,
`M_j ≤ ∑_{j ≤ i ≤ J+1} e^{-α(i-j)} e^{α(Hb+1)} A_i F_i`. -/
theorem liosc_chain (d : ℕ) (hd : 2 ≤ d) :
    ∃ (kb : ℕ) (Kb ε : ℝ), 4 ≤ kb ∧ 1 ≤ Kb ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
    ∃ γσ : ℝ, 0 < γσ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γσ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ n m : ℤ, n + kb + 6 ≤ m →
    ∀ y ∈ cellIndex d n (m - 2), ∀ ω : ℤ → ShellField d, ∀ j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 →
    ∀ β δ Top : ℝ, β = 4 * Real.log (4 * Kb) → δ = Real.log 2 / ((kb + 2 : ℕ) : ℝ) / β →
      Top = Real.sqrt d * (3 : ℝ) ^ (kb + 2) * Kb →
      chainOscillation M m ξ n y j ω ≤
        ∑ i ∈ Finset.Icc j (m - kb - 3 + 1),
          (Real.exp (-(Real.log 2 / ((kb + 2 : ℕ) : ℝ)) * ((i - j : ℤ) : ℝ)) *
            Real.exp (Real.log 2 / ((kb + 2 : ℕ) : ℝ) * (((kb + 2 : ℕ) : ℝ) + 1))) *
          (liosc_A M ε β δ (kb + 2) n m (m - kb - 3) j i y ω *
            liosc_F M ξ n m (m - kb - 3) Top i y ω) := by
  obtain ⟨kb, Kb, ε, hkb, hKb, hε, hε1, hchain⟩ := IntermittentField.chainOscillation_le d hd
  refine ⟨kb, Kb, ε, hkb, hKb, hε, hε1, fun cstar hcstar κ hκ ↦ ?_⟩
  obtain ⟨γσ, hγσ, hchain⟩ := hchain cstar hcstar κ hκ
  refine ⟨γσ, hγσ, fun γ hγ hγσ' M hM hRot ξ hξ n m hnm y hy ω j hj1 hj2 β δ Top hβ hδ hTop ↦ ?_⟩
  have := neZero_of_model M
  have hc' := hchain γ hγ hγσ' M hM hRot ξ hξ n m hnm y hy ω j hj1 hj2
  have hHb : 0 < kb + 2 := by omega
  have hβpos : 0 < β := by
    rw [hβ]
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hδle : 4 * Real.log (4 * Kb) * δ ≤ Real.log 2 / ((kb + 2 : ℕ) : ℝ) := by
    rw [← hβ, hδ]
    exact le_of_eq (by field_simp)
  have hmaj := liosc_majorant (Hb := kb + 2) hHb (Kb := Kb) (δ := δ) hKb
    hδle j (m - kb - 3) hj2
    (fun i ↦ ((Finset.Icc j (i + ((kb + 2 : ℕ) : ℤ))).filter fun l ↦
      ε < cubeError M m (latticePt n y) l (1 / 32) ω).card)
    (g := fun i ↦ Book.Ch02.vecNorm (cubeAverage M.nu_pos m 0 ω
      (cube (latticePt n (SecondOrder.soCentre n (i - 1) y)) (i - 3)) ξ))
    (fun i ↦ Book.Ch02.vecNorm_nonneg _) (Top := Top) (by rw [hTop]; positivity)
  refine hc'.trans ((le_of_eq ?_).trans (hmaj.trans (le_of_eq ?_)))
  · subst hTop
    congr 1
    exact mul_assoc _ _ _
  · subst hβ
    rfl

end LagrangianIntermittency
