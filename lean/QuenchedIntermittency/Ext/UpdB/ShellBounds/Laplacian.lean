module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.Upd.Bounded.ExpTail
import QuenchedIntermittency.Ext.UpdB.ShellBounds.AnnularRates
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianTails

/-! # Structure function rates of bounded Laplacian shells

Step A6 of `sections/13-bshells.tex` (lines 114–122): Theorem 3.22(a). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- Theorem 3.22(a) (`01-statements.tex:408–411`). There is `C` (depending only on `d, c*`) such that for
`M₂ > 0` and `Λ ≥ 1` there is `γ₀ > 0` with `Λγ₀^{−1/2} ≥ 2` such that for `γ ≤ γ₀`, `p = Λγ^{−1/2}` and every
law with bounded Laplacian shells with constant `M₂`: the cell moments are integrable, and `A^+(p) ≤ C(1+M₂)Λ`
at the model's viscosity for every `n` and at `ν = 0`. -/
theorem laplacian_shells_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ M2 : ℝ, 0 < M2 → ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsLaplacianShell (ω 0) M2) →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (p : ℝ), 2 ≤ p → ∀ (m n : ℤ) (hmn : n + 2 ≤ m) (e' : Vec d),
        Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) ≤
          ((C * (1 + M2) * Λ : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M2) * Λ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hrate⟩ := shell_rates_of_annular_tail d hd cstar hcstar
  obtain ⟨CA, cA, hCA, hcA, -, L₀, hL₀, htail⟩ := laplacian_cell_annulus_tail d hd cstar hcstar
  obtain ⟨C, hC, hrate⟩ := hrate CA CA hCA (by linarith)
  refine ⟨C, hC, fun M2 hM2 Λ hΛ ↦ ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * (A * Λ) / cA) (show (1 : ℝ) < 3 by norm_num)
  let L := max L₀ n
  have hL : 4 * (A * Λ) ≤ cA * (3 : ℝ) ^ (d * L) := by
    refine (div_le_iff₀' hcA).1 (hn.le.trans (pow_le_pow_right₀ (by norm_num) ?_))
    exact (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨g, hg, htail⟩ := htail M2 hM2 L (le_max_left _ _)
  let η := cA * (((L : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ (-(4 * (L : ℝ))))
  have hL₁ : (0 : ℝ) < L := Nat.cast_pos.2 (hL₀.trans (le_max_left _ _))
  have hη : 0 < η := by positivity
  let δ := η / (4 * (A * Λ))
  have hδ : 0 < δ := by positivity
  obtain ⟨γ₀, hγ₀, hp, hrate⟩ := hrate (1 / 2) (by norm_num) (by norm_num) M2 hM2 Λ hΛ 1 le_rfl
    (fun j ↦ IsLaplacianShell j M2) (fun _ hj ↦ hj.1) (min g (δ ^ 2)) (by positivity) (by
      intro γ hγ hle M hM hrot hlap i K hK hK'
      obtain ⟨-, -, htail⟩ := htail γ hγ (hle.trans (min_le_left _ _)) M hM hrot hlap
      rw [mul_one] at hK
      have hK₁ : 1 ≤ K := (one_le_mul_of_one_le_of_one_le hCA (by linarith)).trans hK
      have hγp := Real.rpow_nonneg hγ.le (-(1 / 2 : ℝ))
      refine (le_add_self.trans (htail 0 0 i K hK (by linarith))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [show 2 * (A * Λ * K) / (1 / 2) = 4 * (A * Λ) * K by ring]
      refine two_exp_neg_le (by linarith) ?_ ?_
      · calc
          _ ≤ cA * (3 : ℝ) ^ (d * L) * K := by gcongr
          _ ≤ cA * (3 : ℝ) ^ (d * L) * (K * K) := by
            gcongr
            exact le_mul_of_one_le_left (by linarith) hK₁
          _ = _ := by ring
      · refine linear_rate_le_div (by positivity) hγ (by linarith) ?_
        exact (le_div_iff₀' (by positivity)).1
          ((Real.sqrt_le_left hδ.le).2 (hle.trans (min_le_right _ _))))
  exact ⟨γ₀, hγ₀, hp, by simpa only [mul_one] using hrate⟩

end QuenchedIntermittency
