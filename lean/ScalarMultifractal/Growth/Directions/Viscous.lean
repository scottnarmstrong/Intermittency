module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.structureFn
public import MatrixChaos.Frozen.Defs.frobNorm
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Bound
import ScalarMultifractal.SignedPerm.Average

/-!
# Row, column and Frobenius moments at positive viscosity

At positive viscosity the averages of `|𝔹ᵗ e'|^s`, `|𝔹 e'|^s` and `|𝔹|_F^s` over the cells are
measurable, the last has a finite mean, and the three means are comparable with the constant
`min (1/d) (d^(-P/2))` for every order `1 ≤ s ≤ P` (Lemma 6.4(b)).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Growth

/-- The two factors of the comparison of a directional moment of order `s ≤ P` with the Frobenius
moment, `1/d` for `s ≤ 2` and `d^(-s/2)` for `2 ≤ s`, are at least `min (1/d) (d^(-P/2))`. -/
private theorem min_inv_rpow_le {d : ℕ} (hd : 2 ≤ d) {s P : ℝ} (hs : s ≤ P) :
    min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2)) ≤ (d : ℝ)⁻¹ ∧
      min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2)) ≤ (d : ℝ) ^ (-s / 2) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  exact ⟨(min_le_left _ _).trans (one_div _).le,
    (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))⟩

/-- **Comparison of the directional and Frobenius moments at positive viscosity.** For every model,
every order `1 ≤ s ≤ P`, every unit vector `e'` and all scales `n + 2 ≤ m`, the averages over the
cells of `|𝔹ᵗ e'|^s`, `|𝔹 e'|^s` and `|𝔹|_F^s` are a.e. measurable, the mean `F` of the last is
finite, and the means of the first two lie between `min (1/d) (d^(-P/2)) * F` and `F`. -/
theorem structureFn_directions (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let c : ℝ := min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2))
    ∀ γ : ℝ, ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → s ≤ P → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        let rowI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ s)
        let colI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (spatialAvg M s m n hl e' ω)
        let frobI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            frobNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ^ s)
        let Row : ℝ≥0∞ := structureFn M e' s m n hl
        let Col : ℝ≥0∞ := ∫⁻ ω, colI ω ∂M.P.toMeasure
        let F : ℝ≥0∞ := ∫⁻ ω, frobI ω ∂M.P.toMeasure
        AEMeasurable rowI M.P.toMeasure ∧ AEMeasurable colI M.P.toMeasure ∧
        AEMeasurable frobI M.P.toMeasure ∧ F < ⊤ ∧
        ENNReal.ofReal c * F ≤ Row ∧ Row ≤ F ∧ ENNReal.ofReal c * F ≤ Col ∧ Col ≤ F := by
  have : NeZero d := ⟨by omega⟩
  intro c γ M hM hrot s hs hsP e' he m n hl rowI colI frobI Row Col F
  have hs0 : 0 ≤ s := by linarith
  have hcol : colI = fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      Book.Ch02.vecNorm (matVecMul
        (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) e') ^ s) := by
    funext ω
    simp only [colI, spatialAvg]
    congr 2
    funext y
    rw [← cubeMatrix_eq_cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) ω,
      TwoLevel.latticePt_zero]
  have hrowm : AEMeasurable rowI M.P.toMeasure := (exconv_measurable_cellAvg M hl
    ((gndesc_continuous_vecNorm_transpose e').measurable.pow_const s)).aemeasurable
  have hcolf : Measurable fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B e') ^ s := by
    have h : Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B e') := by
      unfold Book.Ch02.vecNorm matVecMul
      fun_prop
    exact h.measurable.pow_const s
  have hcolm : AEMeasurable colI M.P.toMeasure := by
    rw [hcol]
    exact (exconv_measurable_cellAvg M hl hcolf).aemeasurable
  have hfrobm : AEMeasurable frobI M.P.toMeasure := (exconv_measurable_cellAvg M hl
    (exconv_continuous_frobNorm_rpow hs0).measurable).aemeasurable
  have hF : F < ⊤ := by
    obtain ⟨C, hC, HC⟩ := exconv_face_le d
    calc F ≤ ∫⁻ _, ENNReal.ofReal ((C * (3 : ℝ) ^ (m - n)) ^ s) ∂M.P.toMeasure :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
            (ivcells_cellAvg_le (by positivity) fun y ↦
              Real.rpow_le_rpow (Real.sqrt_nonneg _) (HC M.nu_pos hl (by simp) ω).2 hs0)
      _ < ⊤ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
  have key : ENNReal.ofReal c * F ≤ Col ∧ Col ≤ F ∧ ENNReal.ofReal c * F ≤ Row ∧ Row ≤ F := by
    simp only [Col, hcol]
    rcases le_total s 2 with h2 | h2
    · have h := columns_signedPerm_moment_bounds_le_two hd hcstar M hM hrot hl hs h2 e' he
      simp only [SignedPerm.matrixFrobeniusNorm_eq_frobNorm] at h
      have hc := ENNReal.ofReal_le_ofReal (min_inv_rpow_le hd hsP).1
      exact ⟨(mul_le_mul_left hc _).trans h.1, h.2.1, (mul_le_mul_left hc _).trans h.2.2.1,
        h.2.2.2⟩
    · have h := columns_signedPerm_moment_bounds hd hcstar M hM hrot hl h2 e' he
      simp only [SignedPerm.matrixFrobeniusNorm_eq_frobNorm] at h
      have hc := ENNReal.ofReal_le_ofReal (min_inv_rpow_le hd hsP).2
      exact ⟨(mul_le_mul_left hc _).trans h.1, h.2.1, (mul_le_mul_left hc _).trans h.2.2.1,
        h.2.2.2⟩
  exact ⟨hrowm, hcolm, hfrobm, hF, key.2.2.1, key.2.2.2, key.1, key.2.1⟩

end ScalarMultifractal.Growth
