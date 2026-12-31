module

public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.annulusError
import QuenchedIntermittency.Ext.Upd.Bounded.CellMoment
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Variance.Main.Large
import IntermittentField.Variance.Main.Middle
import IntermittentField.Zero.Corollaries.Average

/-! # The structure function of bounded shells

The bound (e.b.main) of `sections/10-bounded.tex:155-160`: average the cell moments and pass from
the column `𝔹 e₁` to the rows `𝔹ᵗ e'` by the signed permutations. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The order `p = Λ γ^{-1/2}` is at least `2` for `Λ ≥ 1` and `γ ≤ 1/4`. -/
theorem two_le_boundedShell_order {Λ γ : ℝ} (hΛ : 1 ≤ Λ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 4) :
    2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) := by
  have hg : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hg₂ : Real.sqrt γ ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).2 (hγ₁.trans_eq (by norm_num))
  have h2 : 2 ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, le_inv_comm₀ (by norm_num) hg]
    linarith
  exact h2.trans (le_mul_of_one_le_left (by linarith) hΛ)

/-- (e.spatial.directions): the rows `𝔹ᵗ e'` are controlled by the column `𝔹 e`. -/
private theorem structureFn_le_columnMoment {d : ℕ} (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hrot : IsRotationInvariant M) {n m : ℤ} (hl : n + 2 ≤ m) {p : ℝ} (hp : 2 ≤ p) {e' e : Vec d}
    (he' : Book.Ch02.vecNorm e' = 1) (he : Book.Ch02.vecNorm e = 1) :
    haveI := neZero_of_model M
    structureFn M e' p m n hl ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) *
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ Book.Ch02.vecNorm (matVecMul
        (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) e) ^ p) ∂M.P.toMeasure := by
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hcol := (columns_signedPerm_moment_bounds hd hcstar M hM hrot hl hp e he).1
  rw [neg_div, Real.rpow_neg hd₀.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hd₀ _),
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hd₀ _)).ne'
      ENNReal.ofReal_ne_top] at hcol
  exact (columns_signedPerm_moment_bounds hd hcstar M hM hrot hl hp e' he').2.2.2.trans hcol

private theorem cellMatrix_eq_cubeMatrix_zero {d : ℕ} [NeZero d] (M : ABKModel d) {n m : ℤ}
    (hl : n + 2 ≤ m) (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
    cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω =
      cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω := by
  have h := cubeMatrix_eq_cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω
  rw [TwoLevel.latticePt_zero] at h
  exact h.symm

/-- A common bound for the column moments of the cells bounds the averaged column moment. -/
private theorem columnMoment_le_of_cells {d : ℕ} [NeZero d] (M : ABKModel d) {n m : ℤ}
    (hl : n + 2 ≤ m) (p : ℝ) (e : Vec d) {K : ℝ≥0∞}
    (hK : ∀ y ∈ cellIndex d n (m - 2), ∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (matVecMul
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) e) ^ p) ∂M.P.toMeasure ≤ K) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ Book.Ch02.vecNorm (matVecMul
      (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) e) ^ p) ∂M.P.toMeasure ≤ K := by
  have hpow : Measurable fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B e) ^ p := by
    have h : Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B e) := by
      unfold Book.Ch02.vecNorm matVecMul
      fun_prop
    exact h.measurable.pow_const p
  simp only [cellMatrix_eq_cubeMatrix_zero M hl]
  refine crvar2_lintegral_avg_le (finite_cellIndex d n (m - 2)) (zcor_cellIndex_nonempty (by omega))
    (F := fun y ω ↦ Book.Ch02.vecNorm (matVecMul
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) e) ^ p) (fun y ↦ ?_)
    (fun _ _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _) fun y ↦ hK y y.2
  have hs := crvar2_cell_subset_zero hl y.2
  exact hpow.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M m 0 hs.1 hs.2)

/-- The structure function of a law whose interior factors are at most `exp(D (1+M₀) Λ L)`:
`𝒮_p(m;n) ≤ C' exp(C (1+M₀) Λ L (m-n))` for `p = Λ γ^{-1/2}` and `m ≥ n + 4`, with constants as in
`cell_moment_le_of_interior`. -/
theorem structureFn_le_of_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
      ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∀ L : ℝ, 1 ≤ L → ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ C' : ℝ, 0 < C' ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
        (∀ i : ℤ, ∫⁻ ω, ENNReal.ofReal (Real.exp (A * Λ * γ ^ (-(1 / 2 : ℝ)) *
          min (annulusError M i 0 ω).toReal (Real.sqrt (annulusError M i 0 ω).toReal)))
            ∂M.P.toMeasure ≤
            ENNReal.ofReal (Real.exp (D * ((1 + M0) * Λ * L)))) →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (n m : ℤ) (hnm : n + 4 ≤ m),
        structureFn M e' (Λ * γ ^ (-(1 / 2 : ℝ))) m n (by omega) ≤
          ENNReal.ofReal (C' * Real.exp (C * (1 + M0) * Λ * L * ((m - n : ℤ) : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hcell⟩ := cell_moment_le_of_interior d hd cstar hcstar
  refine ⟨A, hA, fun D hD ↦ ?_⟩
  obtain ⟨C, hC, hcell⟩ := hcell D hD
  refine ⟨C, hC, fun M0 hM0 Λ hΛ L hL ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hcell⟩ := hcell M0 hM0 Λ hΛ L hL
  refine ⟨min γ₁ (1 / 4), by positivity, min_le_right _ _, fun γ hγ hle ↦ ?_⟩
  obtain ⟨C', hC', hcell⟩ := hcell γ hγ (hle.trans (min_le_left _ _))
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hp := two_le_boundedShell_order hΛ hγ (hle.trans (min_le_right _ _))
  refine ⟨(d : ℝ) ^ (Λ * γ ^ (-(1 / 2 : ℝ)) / 2) * C', by positivity,
    fun M hM hrot hbd hint e' he n m hnm ↦ ?_⟩
  have hl : n + 2 ≤ m := by omega
  refine (structureFn_le_columnMoment hd hcstar M hM hrot hl hp he
    (bkrem_vecNorm_single ⟨0, by omega⟩)).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hd₀.le _)]
  exact mul_le_mul' le_rfl (columnMoment_le_of_cells M hl _ _ (hcell M hM hrot hbd hint n m hnm))

/-- **(e.b.main)**: `𝒮_p(m;n) ≤ C' exp(C (1+M₀) Λ log(2+Λ) (m-n))` for `p = Λ γ^{-1/2}` and
`m ≥ n + 4`, uniformly over the models, in particular over the viscosity. -/
theorem bounded_shell_structureFn_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ C' : ℝ, 0 < C' ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (n m : ℤ) (hnm : n + 4 ≤ m),
        structureFn M e' (Λ * γ ^ (-(1 / 2 : ℝ))) m n (by omega) ≤
          ENNReal.ofReal (C' * Real.exp
            (C * (1 + M0) * Λ * Real.log (2 + Λ) * ((m - n : ℤ) : ℝ))) := by
  obtain ⟨A, hA, h⟩ := structureFn_le_of_interior d hd cstar hcstar
  obtain ⟨C, hC, h⟩ := exists_bound_of_interior d hd cstar hcstar hA (P := fun C M0 Λ L γ C' M ↦
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (n m : ℤ) (hnm : n + 4 ≤ m),
      structureFn M e' (Λ * γ ^ (-(1 / 2 : ℝ))) m n (by omega) ≤
        ENNReal.ofReal (C' * Real.exp (C * (1 + M0) * Λ * L * ((m - n : ℤ) : ℝ))))
    fun D hD ↦ (h D hD).imp fun _ hC ↦ ⟨hC.1, fun M0 hM0 Λ hΛ L hL ↦
      (hC.2 M0 hM0 Λ hΛ L hL).imp fun _ hg ↦ ⟨hg.1, hg.2.2⟩⟩
  refine ⟨C, hC, fun M0 hM0 Λ hΛ ↦ ?_⟩
  obtain ⟨g, hg, h⟩ := h M0 hM0 Λ hΛ
  exact ⟨min g (1 / 4), by positivity, min_le_right _ _,
    fun γ hγ hle ↦ h γ hγ (hle.trans (min_le_left _ _))⟩

end QuenchedIntermittency
