module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.Step.Mono
import IntermittentField.Ext.Scale.Jensen
import IntermittentField.Ext.Scale.Limit
import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix
import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Variance.Main.Cells

/-!
# (e.ex.face), the lower bounds `𝒮^ν_p(m; n), 𝒮⁰_p(N) ≥ (3/4)^p` for every `p ≥ 1` ((11.4))

The matrix of `□_{m-2}` is the average of the matrices of its cells of scale `n` and has mean `(1 + β_m) I` with
`1 + β_m ≥ 3/4` (AZ Proposition 3.8, `integral_cubeMatrix_eq_meanFactor`), so Jensen's inequality (`p ≥ 1`) bounds the
structure function below by `(1 + β_m)^p`. The case `ν = 0` follows from the limit `scale_limit`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- Jensen: `𝒮_p(m; n) ≥ (1 + β_m)^p` for every `p ≥ 1`, if `1 + β_m ≥ 0`. -/
theorem scale_structureFn_ge_meanFactor (M : ABKModel d) {e' : Vec d} (he : vecNorm e' = 1) {p : ℝ}
    (hp : 1 ≤ p) {m n : ℤ} (hl : n + 2 ≤ m) (hb : 0 ≤ meanFactor M m) :
    ENNReal.ofReal (meanFactor M m ^ p) ≤ structureFn M e' p m n hl := by
  have := neZero_of_model M
  obtain ⟨hInt, hchar⟩ := integral_cubeMatrix_eq_meanFactor M m
  refine (scale_mean_le_lintegral he hp hb hInt ((hchar _).2 rfl)).trans
    (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
  have hfin := (finite_cellIndex d n (m - 2)).to_subtype
  have := Fintype.ofFinite (cellIndex d n (m - 2))
  have hne : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, crvar2_zero_mem n (m - 2)⟩⟩
  have hB := Fresh.innerMatrix_eq_cell_sum M.nu_pos hl ω
  rw [cubeMatrix_eq_innerMatrix M.nu_pos m 0 ω]
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact exconv_jensen_cells (fun y : cellIndex d n (m - 2) ↦
    cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) ω) _ (fun i j ↦ by
      simpa only [Nat.card_eq_fintype_card] using hB i j) e' hp

/-- **(e.ex.face), lower bounds, `p ≥ 1`.** `𝒮^ν_p(m; n) ≥ (3/4)^p` for every `ν > 0`, and `𝒮⁰_p(N) ≥ (3/4)^p`. -/
theorem scale_face (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p →
        (∀ (m n : ℤ) (hl : n + 2 ≤ m), ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ structureFn M e' p m n hl) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N), ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ inviscidStructureFn M e' p N hN := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨-, γ₀, C, hγ₀, hγ₀1, -, H⟩ := inner_smallest_scale d hd cstar hcstar
  obtain ⟨γL, hγL, HL⟩ := scale_limit d hd cstar hcstar
  have hlow : ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m), ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ structureFn M e' p m n hl :=
    fun γ hγ hle M hM hrot e' he p hp m n hl ↦ by
      obtain ⟨-, H'⟩ := H γ hγ hle M hM hrot
      obtain ⟨h0, h2, -⟩ := (H' (m - 2) e' e' he he).1 m (by omega) 2 le_rfl
      have hm : meanFactor M m = 1 + betaAt M m := rfl
      have h34 : (3 / 4 : ℝ) ≤ meanFactor M m := by
        rw [hm]
        refine le_of_sq_le_sq ?_ h0.le
        simpa only [Real.rpow_two] using h2
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) h34 (by linarith))).trans
        (scale_structureFn_ge_meanFactor M he hp hl (hm ▸ h0.le))
  refine ⟨min γ₀ γL, lt_min hγ₀ hγL, fun γ hγ hle M hM hrot e' he p hp ↦ ⟨fun m n hl ↦
    hlow γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he p hp m n hl, fun N hN ↦ ?_⟩⟩
  have := ivlim_neBot
  refine ge_of_tendsto (HL γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he p (by linarith) N hN)
    (Eventually.of_forall fun ν ↦ ?_)
  exact hlow γ hγ (hle.trans (min_le_left _ _)) { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he p hp
    0 (-N) (by omega)

end IntermittentField
