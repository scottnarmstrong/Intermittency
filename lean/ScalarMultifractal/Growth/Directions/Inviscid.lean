module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import MatrixChaos.Frozen.Defs.frobNorm
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Moment
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Ext.Scale.FaceZero
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Variance.Main.Cells
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Growth.Directions.Viscous
import ScalarMultifractal.SignedPerm.Average

/-!
# Row, column and Frobenius moments at zero viscosity

The moments of the column vectors and of the Frobenius norm of the cell matrices converge as the
viscosity tends to zero, so the comparisons at positive viscosity pass to the inviscid cell matrices
(Lemma 6.4(b)).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Growth

variable {d : ℕ}

private theorem frobNorm_le_mul_operatorNorm (B : Mat d) :
    frobNorm B ≤ d * Book.Ch02.matrixOperatorNorm B := by
  rw [← SignedPerm.matrixFrobeniusNorm_eq_frobNorm]
  exact Book.Ch02.matrixFrobeniusNorm_le_dim_mul_matrixOperatorNorm B

private theorem vecNorm_mulVec_le_frobNorm (B : Mat d) {e : Vec d} (he : Book.Ch02.vecNorm e = 1) :
    Book.Ch02.vecNorm (matVecMul B e) ≤ frobNorm B := by
  have h := Book.Ch02.vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm B e
  rw [he, mul_one] at h
  rw [← SignedPerm.matrixFrobeniusNorm_eq_frobNorm]
  exact h.trans (Book.Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm B)

private theorem continuous_vecNorm_mulVec (e : Vec d) :
    Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B e) := by
  unfold Book.Ch02.vecNorm matVecMul
  fun_prop

private theorem abs_vecNorm_mulVec_sub_le (A B : Mat d) {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) :
    |Book.Ch02.vecNorm (matVecMul A e) - Book.Ch02.vecNorm (matVecMul B e)| ≤
      frobNorm (A - B) := by
  have h : matVecMul A e - matVecMul B e = matVecMul (A - B) e := by
    ext i
    simp [matVecMul, sub_mul, Finset.sum_sub_distrib]
  refine le_trans ?_ (vecNorm_mulVec_le_frobNorm (A - B) he)
  rw [← h]
  simpa [Book.Ch02.vecNorm] using abs_norm_sub_norm_le
    (WithLp.toLp 2 (matVecMul A e) : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (matVecMul B e))

private theorem continuous_frobNorm : Continuous fun B : Mat d ↦ frobNorm B := by
  simpa only [Real.rpow_one] using exconv_continuous_frobNorm_rpow (d := d) zero_le_one

private theorem abs_frobNorm_sub_le (A B : Mat d) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  have h1 := frobNorm_add_le (A - B) B
  have h2 := frobNorm_add_le ((-1 : ℝ) • (A - B)) A
  rw [frobNorm_smul_eq, abs_neg, abs_one, one_mul, neg_one_smul, neg_sub, sub_add_cancel] at h2
  rw [sub_add_cancel] at h1
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Moments of a function `f` of one cell matrix, with `0 ≤ f ≤ |·|_F` and `f` Lipschitz for the
Frobenius norm, converge as the viscosity tends to zero, to a finite limit. -/
private theorem exists_tendsto_cell_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ f : Mat d → ℝ, Continuous f → (∀ B, 0 ≤ f B) → (∀ B, f B ≤ frobNorm B) →
        (∀ A B, |f A - f B| ≤ frobNorm (A - B)) →
      ∀ s : ℝ, 1 ≤ s → ∀ N : ℤ, 2 ≤ N → ∀ y ∈ cellIndex d (-N) (-2),
        AEMeasurable (fun ω ↦ f (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (f (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ s)
          ∂M.P.toMeasure < ⊤ ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
          (f (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) ^ s) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, ENNReal.ofReal
            (f (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ s) ∂M.P.toMeasure)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨C, hC, γ2, h2, H2⟩ := scale_face_zero_le d hd cstar hcstar
  obtain ⟨γ3, h3, H3⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min h1 (lt_min h2 h3), ?_⟩
  intro γ hγ hle M hM hrot f hf hf0 hfF hfL s hs N hN y hy
  have hs0 : 0 < s := by linarith
  have hsub := ivcells_cell_subset (by omega : -N ≤ -2) hy
  have hm := H3 γ hγ (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM hrot
    (-N) y hsub f hf
  have hfin : ∫⁻ ω, ENNReal.ofReal (f (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ s)
      ∂M.P.toMeasure < ⊤ := by
    have hb := H2 γ hγ (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hrot
      (by omega : -N + 2 ≤ 0) hy
    refine (lintegral_mono_ae (hb.mono fun ω h ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (hf0 _) ((hfF _).trans h.2) hs0.le))).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  refine ⟨hm, hfin, exconv_tendsto_lintegral_rpow hs (fun ν ↦
    hf.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix
      { M with nu := ν.1, nu_pos := ν.2 } 0 0 (measurableSet_cube _ _) hsub)) hm
    (fun _ _ ↦ hf0 _) (fun _ ↦ hf0 _) hfin ?_⟩
  have hL := (H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot 0 (-N) y hsub).2 s hs0
  have hL' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((d : ℝ) ^ s)) hL
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hL'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL' (fun _ ↦ zero_le)
    fun ν ↦ ?_
  simp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (Nat.cast_nonneg d)
    (Book.Ch02.matrixOperatorNorm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
    ((hfL _ _).trans (frobNorm_le_mul_operatorNorm _)) hs0.le)

/-- The averages over the cells converge as well: the mean of the average is the average of the
means of the finitely many cells. -/
private theorem exists_tendsto_cellAvg_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ f : Mat d → ℝ, Continuous f → (∀ B, 0 ≤ f B) → (∀ B, f B ≤ frobNorm B) →
        (∀ A B, |f A - f B| ≤ frobNorm (A - B)) →
      ∀ s : ℝ, 1 ≤ s → ∀ (N : ℤ) (hN : 2 ≤ N),
        let I : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
          (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            f (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ s)
        AEMeasurable I M.P.toMeasure ∧ ∫⁻ ω, I ω ∂M.P.toMeasure < ⊤ ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
          (cellAvg (cellIndex d (-N) (0 - 2)) fun y ↦ f (cellMatrix ν.2
            (by omega : -N + 2 ≤ 0) (z := 0) (z' := y) (by simp) ω) ^ s) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, I ω ∂M.P.toMeasure)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ0, h0, H⟩ := exists_tendsto_cell_moment d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot f hf hf0 hfF hfL s hs N hN ↦ ?_⟩
  intro I
  have hs0 : 0 < s := by linarith
  have hS : (cellIndex d (-N) (-2)).Finite := finite_cellIndex d (-N) (-2)
  have hcell := H γ hγ hle M hM hrot f hf hf0 hfF hfL s hs N hN
  have hfs : Continuous fun B ↦ f B ^ s := hf.rpow_const fun _ ↦ Or.inr hs0.le
  have hm0 : ∀ y : cellIndex d (-N) (-2), AEMeasurable (fun ω ↦
      f (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ^ s) M.P.toMeasure :=
    fun y ↦ (hcell y.1 y.2).1.pow_const s
  have hmν : ∀ (ν : {v : ℝ // 0 < v}) (y : cellIndex d (-N) (-2)), AEMeasurable (fun ω ↦
      f (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y.1) (-N)) ω) ^ s) M.P.toMeasure := fun ν y ↦
    hfs.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix
      { M with nu := ν.1, nu_pos := ν.2 } 0 0 (measurableSet_cube _ _)
      (ivcells_cell_subset (by omega : -N ≤ -2) y.2))
  have hI : ∫⁻ ω, I ω ∂M.P.toMeasure = (Nat.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
      ∑ᶠ y : cellIndex d (-N) (-2), ∫⁻ ω, ENNReal.ofReal
        (f (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ^ s) ∂M.P.toMeasure :=
    gndesc_lintegral_cellAvg hS _ hm0 fun _ _ ↦ Real.rpow_nonneg (hf0 _) _
  have hIν : ∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal
      (cellAvg (cellIndex d (-N) (0 - 2)) fun y ↦ f (cellMatrix ν.2
        (by omega : -N + 2 ≤ 0) (z := 0) (z' := y) (by simp) ω) ^ s) ∂M.P.toMeasure =
      (Nat.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
        ∑ᶠ y : cellIndex d (-N) (-2), ∫⁻ ω, ENNReal.ofReal
          (f (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y.1) (-N)) ω) ^ s) ∂M.P.toMeasure :=
    fun ν ↦ by
      rw [← gndesc_lintegral_cellAvg hS _ (hmν ν) fun _ _ ↦ Real.rpow_nonneg (hf0 _) _]
      refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal
        (ivcells_cellAvg_congr (by norm_num) fun y ↦ ?_)
      rw [← cubeMatrix_eq_cellMatrix ν.2 (by omega : -N + 2 ≤ 0) (z := 0) (z' := y.1) (by simp) ω,
        TwoLevel.latticePt_zero]
  have hne : Nonempty (cellIndex d (-N) (-2)) := ⟨⟨0, crvar2_zero_mem (-N) (-2)⟩⟩
  have := hS.to_subtype
  have := Fintype.ofFinite (cellIndex d (-N) (-2))
  have hcard : (Nat.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    exact ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  refine ⟨(gndesc_aemeasurable_cellAvg hS hm0).ennreal_ofReal, ?_, ?_⟩
  · rw [hI, finsum_eq_sum_of_fintype]
    exact ENNReal.mul_lt_top hcard.lt_top (ENNReal.sum_lt_top.2 fun y _ ↦ (hcell y.1 y.2).2.1)
  · simp only [hI, hIν, finsum_eq_sum_of_fintype]
    exact ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun y _ ↦ (hcell y.1 y.2).2.2)
      (Or.inr hcard)

/-- **Comparison of the directional and Frobenius moments at zero viscosity.** There is a threshold
`γ0 > 0` such that for every `γ ≤ γ0`, every model, every order `1 ≤ s ≤ P`, every unit vector `e'`
and every depth `N ≥ 2`, the averages over the cells of `|𝔹ᵗ e'|^s`, `|𝔹 e'|^s` and `|𝔹|_F^s` are
a.e. measurable, the mean `F` of the last is finite, and the means of the first two lie between
`min (1/d) (d^(-P/2)) * F` and `F`. -/
theorem exists_inviscidStructureFn_directions (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let c : ℝ := min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2))
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → s ≤ P → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (N : ℤ) (hN : 2 ≤ N),
        let rowI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ s)
        let colI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (inviscidSpatialAvg s 0 (-N) (by omega) e' ω)
        let frobI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ s)
        let Row : ℝ≥0∞ := inviscidStructureFn M e' s N hN
        let Col : ℝ≥0∞ := ∫⁻ ω, colI ω ∂M.P.toMeasure
        let F : ℝ≥0∞ := ∫⁻ ω, frobI ω ∂M.P.toMeasure
        AEMeasurable rowI M.P.toMeasure ∧ AEMeasurable colI M.P.toMeasure ∧
        AEMeasurable frobI M.P.toMeasure ∧ F < ⊤ ∧
        ENNReal.ofReal c * F ≤ Row ∧ Row ≤ F ∧ ENNReal.ofReal c * F ≤ Col ∧ Col ≤ F := by
  have : NeZero d := ⟨by omega⟩
  intro c
  obtain ⟨γ1, h1, H1⟩ := exists_tendsto_cellAvg_moment d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := exjoin_structure_limit d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot s hs hsP e' he N hN ↦ ?_⟩
  intro rowI colI frobI Row Col F
  have := ivlim_neBot
  have hle1 := hle.trans (min_le_left _ _)
  obtain ⟨hrowm, -, -⟩ := H1 γ hγ hle1 M hM hrot
    (fun B ↦ Book.Ch02.vecNorm (matVecMul (matTranspose B) e'))
    (gndesc_continuous_vecNorm_transpose e') (fun _ ↦ Book.Ch02.vecNorm_nonneg _)
    (fun B ↦ exconv_vecNorm_transpose_le_frobNorm B he) (fun A B ↦ by
      rw [← SignedPerm.matrixFrobeniusNorm_eq_frobNorm]
      exact (exconv_abs_vecNorm_sub_le A B he).trans
        (Book.Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm _)) s hs N hN
  obtain ⟨hcolm, -, hcolt⟩ := H1 γ hγ hle1 M hM hrot
    (fun B ↦ Book.Ch02.vecNorm (matVecMul B e'))
    (continuous_vecNorm_mulVec e') (fun _ ↦ Book.Ch02.vecNorm_nonneg _)
    (fun B ↦ vecNorm_mulVec_le_frobNorm B he)
    (fun A B ↦ abs_vecNorm_mulVec_sub_le A B he) s hs N hN
  obtain ⟨hfrobm, hF, hfrobt⟩ := H1 γ hγ hle1 M hM hrot
    (fun B ↦ frobNorm B) continuous_frobNorm (fun B ↦ frobNorm_nonneg B) (fun _ ↦ le_rfl)
    (fun A B ↦ abs_frobNorm_sub_le A B) s hs N hN
  have hrowt := H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he s (by linarith) 0 (-N)
    (by omega)
  have hcongr : ∀ (a : ℤ) (h : a = N) (ha : 2 ≤ a),
      inviscidStructureFn M e' s a ha = inviscidStructureFn M e' s N hN := by
    rintro a rfl _
    rfl
  rw [hcongr _ (by ring)] at hrowt
  have hvis := fun ν : {v : ℝ // 0 < v} ↦ structureFn_directions d hd cstar hcstar P γ
    { M with nu := ν.1, nu_pos := ν.2 } hM hrot s hs hsP e' he 0 (-N) (by omega)
  have hcolν : ∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal (spatialAvg
      { M with nu := ν.1, nu_pos := ν.2 } s 0 (-N) (by omega) e' ω) ∂M.P.toMeasure =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (0 - 2)) fun y ↦
        Book.Ch02.vecNorm (matVecMul (cellMatrix ν.2 (by omega : -N + 2 ≤ 0) (z := 0) (z' := y)
          (by simp) ω) e') ^ s) ∂M.P.toMeasure := fun ν ↦ by
    refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_
    unfold spatialAvg
    refine ivcells_cellAvg_congr rfl fun y ↦ ?_
    rw [← cubeMatrix_eq_cellMatrix ν.2 (by omega : -N + 2 ≤ 0) (z := 0) (z' := y.1) (by simp) ω,
      TwoLevel.latticePt_zero]
  have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) hfrobt
    (Or.inr ENNReal.ofReal_ne_top)
  refine ⟨hrowm, hcolm, hfrobm, hF, ?_, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto' hc hrowt fun ν ↦ (hvis ν).2.2.2.2.1
  · exact le_of_tendsto_of_tendsto' hrowt hfrobt fun ν ↦ (hvis ν).2.2.2.2.2.1
  · exact le_of_tendsto_of_tendsto' hc hcolt fun ν ↦ (hcolν ν) ▸ (hvis ν).2.2.2.2.2.2.1
  · exact le_of_tendsto_of_tendsto' hcolt hfrobt fun ν ↦ (hcolν ν) ▸ (hvis ν).2.2.2.2.2.2.2

end ScalarMultifractal.Growth
