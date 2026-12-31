module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import QuenchedIntermittency.Ext.Good.Interior
import QuenchedIntermittency.Ext.Good.ScaleComparison
import QuenchedIntermittency.Ext.Window.Growth
import QuenchedIntermittency.Lower.Bad.BottomMoment
import QuenchedIntermittency.Lower.Bad.BottomOne

/-! # The lower bound in the interior below the order two

*The multifractal structure*, Lemma 6.6(b), `sections/06-pressure.tex:146-161`: Theorem 3.1 of *Quenched
intermittency* at the orders `1 ≤ p < 2`. The window inputs are Proposition 6.3 (the first bottom test), Proposition
5.4(a) (the second one) and Lemma 5.5.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- **Windows below the order two** (*The multifractal structure*, (e.pr.window)). The constants `C₆`, `c₀`, `Cα`,
`C₁`, `C`, `k₀`, `Δ` depend only on the data `d`, `c*`, `κ`; `c` and `γstar` depend also on `C_mol`, and none depends
on the order `p`. The event `G` is chosen before `η` and the slope `ξ`. The condition on `η` is (3.2) of *Quenched
intermittency*. -/
theorem qgood_lower_bound_interior_lt_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (C₆ c₀ Cα C₁ C : ℝ) (k₀ Δ : ℕ), 10 ≤ C₆ ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 1 ≤ C ∧
      1 ≤ k₀ ∧ 1 ≤ Δ ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ c γstar : ℝ, 0 < c ∧ 0 < γstar ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p → p < 2 →
      let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
      ∀ (m : ℤ) (hmn : n + 2 ≤ m) (m' : ℤ) (y : Fin d → ℤ),
      let U := cube (latticePt m' y) m'
      U ⊆ cube (0 : Vec d) (m - 2) →
      ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
      ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * (k : ℝ)))) ∧
        ∀ η > (0 : ℝ),
          C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
          ENNReal.ofReal (c * η * (((k : ℝ) + 3) ^ 6)⁻¹ *
            (3 : ℝ) ^ (-(C * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
            ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ U} fun z ↦
              vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₆, cflat, hC₆, hcw, hcw₁, hcf, -, H₁⟩ := qilowB_bottom_one_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨Cδ, K₂, hCδ, hK₂, H₂⟩ := qilowB_bottom_moment_lt_two d hd hcstar hκ
  obtain ⟨Cexp, Cs, hCexp, hCs, H₃⟩ := qgood_scale_comparison_lt_two d hd hcstar hκ
  obtain ⟨c₀, Cα, C₁, C, k₀, Δ, hc₀, hc₀₁, hCα, hC₁, hC, hk₀, hΔ, H⟩ :=
    qgood_lower_bound_interior_of_subquadratic_window_tests_of_one_le d hd hcstar hκ hC₆ ⟨hcw, hcw₁⟩ hCδ hK₂ hCexp hCs
  refine ⟨C₆, c₀, Cα, C₁, C, k₀, Δ, hC₆, hc₀, hc₀₁, hCα, hC₁, hC, hk₀, hΔ, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, -, H₁⟩ := H₁ Cmol hCmol
  obtain ⟨γ₂, hγ₂, H₂⟩ := H₂ Cmol hCmol
  obtain ⟨γ₃, hγ₃, H₃⟩ := H₃ Cmol hCmol
  obtain ⟨c, γ₄, hc, hγ₄, H⟩ := H Cmol hCmol
  obtain ⟨γ₅, hγ₅, H₅⟩ := qwindow_order_le_two hκ.1 hcf
  obtain ⟨γ₆, hγ₆, -, H₆⟩ := Range.exists_block_length_threshold hκ.1 1 one_pos 0 one_pos
  refine ⟨c, min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ γ₆)))), hc,
    lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃.1 (lt_min hγ₄ (lt_min hγ₅.1 hγ₆)))), ?_⟩
  intro γ hγ hle h M hM hrot e' he p hp hp₂ kin n hmol m hmn m' y U hU k hk hkmax
  simp only [le_min_iff] at hle
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hle
  have hhcast : (h.toNat : ℤ) = h :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hh : 1 ≤ h := by
    rw [← hhcast]
    exact_mod_cast (H₆ γ hγ h₆ _ hhcast).1
  have hkin : h < kin := by
    have := mul_le_mul_of_nonneg_right (le_max_left 2 ⌈C₆ * p / (h : ℝ)⌉) (zero_le_one.trans hh)
    dsimp only [kin]
    omega
  exact H γ ⟨hγ, h₄⟩ M hM hrot e' he p hp hp₂ n hmol
    (fun l hl hnl zQ uJ ↦ (H₁ γ hγ h₁ M hM hrot p hp (H₅ γ hγ h₅ p hp₂.le) n hmol e' he l hl hnl zQ uJ).trans_eq
      (by rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]))
    (fun l hnl zQ uJ ↦ H₂ hγ h₂ hp hp₂ M hM hrot n hmol e' he l hnl zQ uJ) m hmn
    (fun l hl hnl hlm ↦ H₃ γ hγ h₃ p hp hp₂ M hM hrot n hmol e' he hmn hnl hlm hl hkin)
    m' y hU k hk hkmax

end QuenchedIntermittency
