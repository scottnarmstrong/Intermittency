module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Ext.IncRate.RowLimit
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Conventions.Frob.Jensen
import MatrixChaos.Common.Euler.MomentsQ.Increment
import IntermittentField.Exponents.Conventions.Frob.Zero
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-!
# (11.28): the directional moments of the cell matrices at `ν = 0` (08:326-329)

For unit vectors `e'`, `e`, `v`, `p ≥ 2` and `N ≥ 2`, both `E ⨍_Q |𝔹_Qᵗ v|^p` and `E ⨍_Q |𝔹_Q e|^p` lie in
`[d^{-p/2} 𝒮⁰_p(N), d^{p/2} 𝒮⁰_p(N)]`, with `𝒮⁰_p(N) = inviscidStructureFn M e' p N`. At `ν > 0` this is
`columns_signedPerm_moment_bounds`; the row moments converge as `ν ↓ 0` by `incrate_tendsto_rows`, the column
moments by `exconv_limit`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

private theorem incrate_le_of_mul_le {a b c C : ℝ≥0∞} (hC : C * c = 1) (h : c * a ≤ b) : a ≤ C * b := by
  calc a = C * (c * a) := by rw [← mul_assoc, hC, one_mul]
    _ ≤ C * b := by gcongr

private theorem incrate_vecNorm_le_frobNorm {d : ℕ} (B : Mat d) {e : Vec d} (he : vecNorm e = 1) :
    vecNorm (matVecMul B e) ≤ MatrixChaos.frobNorm B := by
  have h := exconv_vecNorm_transpose_le_frobNorm (matTranspose B) he
  have hT : matTranspose (matTranspose B) = B := Matrix.transpose_transpose B
  rw [hT] at h
  refine h.trans_eq ((sq_eq_sq₀ (MatrixChaos.frobNorm_nonneg _) (MatrixChaos.frobNorm_nonneg _)).1 ?_)
  rw [MatrixChaos.frobNorm_sq_eq_sum_entries, MatrixChaos.frobNorm_sq_eq_sum_entries, Finset.sum_comm]
  rfl

/-- (11.28) for the cells of scale `n` in `□_m` (see `incrate_vectors` for `m = 0`). -/
private theorem incrate_vectors_aux (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' e v : Vec d, vecNorm e' = 1 → vecNorm e = 1 → vecNorm v = 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        (ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e' p (m - n) (by omega) ≤
            ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix m (latticePt n y) n ω)) v) ^ p) ∂M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix m (latticePt n y) n ω)) v) ^ p) ∂M.P.toMeasure ≤
            ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p (m - n) (by omega)) ∧
        (ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e' p (m - n) (by omega) ≤
            ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ vecNorm (matVecMul
              (inviscidCellMatrix m (latticePt n y) n ω) e) ^ p) ∂M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ vecNorm (matVecMul
              (inviscidCellMatrix m (latticePt n y) n ω) e) ^ p) ∂M.P.toMeasure ≤
            ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p (m - n) (by omega)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, Hc⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ2, h2, Hs⟩ := inviscidStructureFn_eq d hd cstar hcstar
  obtain ⟨γ3, h3, HL⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γ4, h4, Hm⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ5, h5, Hf⟩ := exconv_frob_zero d hd cstar hcstar
  refine ⟨min γ1 (min γ2 (min γ3 (min γ4 γ5))), lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5))),
    fun γ hγ hle M hM hrot e' e v he' he hv p hp m n hl ↦ ?_⟩
  have hle1 := hle.trans (min_le_left _ _)
  have hle2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle4 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hle5 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hp0 : 0 < p := by linarith
  set S := cellIndex d n (m - 2) with hS
  have := (finite_cellIndex d n (m - 2)).to_subtype
  have := Fintype.ofFinite S
  have : Nonempty S := ⟨⟨0, by simp [hS, cellIndex]; positivity⟩⟩
  have hz0 : latticePt n (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero n
  have hmem : ∀ y : S, (y : Fin d → ℤ) - 0 ∈ S := fun y ↦ by simp
  have hsub : ∀ y : S, cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 m := fun y ↦
    hz0 ▸ (gndesc_cell_subset (x := 0) hl (hmem y)).2
  -- the filter `ν ↓ 0` on the positive reals
  let F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
  have hF : F.NeBot := comap_neBot fun t ht ↦ by
    obtain ⟨u, hu, hut⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 ht
    exact ⟨⟨u / 2, by simpa using hu⟩, hut ⟨by simpa using hu, by simpa using half_lt_self hu⟩⟩
  let Mν : {v : ℝ // 0 < v} → ABKModel d := fun ν ↦ { M with nu := ν.1, nu_pos := ν.2 }
  set c : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) with hc
  set C : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) ^ (p / 2)) with hC
  have hcC : C * c = 1 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
    rw [hc, hC, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd0,
      show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  let X : {v : ℝ // 0 < v} → Vec d → ℝ≥0∞ := fun ν u ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦
    vecNorm (matVecMul (cellMatrix ν.2 hl (z := 0) (z' := y) (hmem y) ω) u) ^ p) ∂M.P.toMeasure
  let Y : {v : ℝ // 0 < v} → Vec d → ℝ≥0∞ := fun ν u ↦ structureFn (Mν ν) u p m n hl
  let Z : {v : ℝ // 0 < v} → ℝ≥0∞ := fun ν ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ matrixFrobeniusNorm
    (cellMatrix ν.2 hl (z := 0) (z' := y) (hmem y) ω) ^ p) ∂M.P.toMeasure
  have hb : ∀ ν (u : Vec d), vecNorm u = 1 →
      c * Z ν ≤ X ν u ∧ X ν u ≤ Z ν ∧ c * Z ν ≤ Y ν u ∧ Y ν u ≤ Z ν := fun ν u hu ↦
    columns_signedPerm_moment_bounds hd hcstar (Mν ν) hM hrot hl hp u hu
  have hsand : ∀ ν, (c * Y ν e' ≤ Y ν v ∧ Y ν v ≤ C * Y ν e') ∧
      (c * Y ν e' ≤ X ν e ∧ X ν e ≤ C * Y ν e') := fun ν ↦ by
    obtain ⟨-, -, a3, a4⟩ := hb ν e' he'
    obtain ⟨a1, a2, -, -⟩ := hb ν e he
    obtain ⟨-, -, c3, c4⟩ := hb ν v hv
    have h5 : c * Y ν e' ≤ c * Z ν := by gcongr
    exact ⟨⟨h5.trans c3, c4.trans (incrate_le_of_mul_le hcC a3)⟩,
      ⟨h5.trans a1, a2.trans (incrate_le_of_mul_le hcC a3)⟩⟩
  have hB : ∀ (ν : {v : ℝ // 0 < v}) (y : S) (ω : ℤ → ShellField d),
      cubeMatrix ν.2 m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω =
        cellMatrix ν.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω := fun ν y ω ↦
    hz0 ▸ cubeMatrix_eq_cellMatrix ν.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω
  have hLp : ∀ y : S, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm
      (cellMatrix ν.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω -
        inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω) ^ p) ∂M.P.toMeasure) F (𝓝 0) := fun y ↦ by
    simpa only [hB] using (Hc γ hγ hle1 M hM hrot m n y (hsub y)).2 p hp0
  have hfinR : ∫⁻ ω, ENNReal.ofReal ((∑ y : S, vecNorm (matVecMul
      (inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω) e) ^ p) / Nat.card S) ∂M.P.toMeasure < ⊤ := by
    have hF := (Hf γ hγ hle5 M hM hrot e' e' he' he' p hp m n hl).2
    have hisf := (Hs γ hγ hle2 M hM hrot e' he' p hp m n hl).2
    refine lt_of_le_of_lt (le_trans (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_) hF)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hisf)
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (vecNorm_nonneg _)
      (incrate_vecNorm_le_frobNorm _ he) hp0.le) (by positivity)
  have hrow : Tendsto (fun ν ↦ X ν e) F (𝓝 (∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ vecNorm
      (matVecMul (inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω) e) ^ p) ∂M.P.toMeasure)) := by
    have key := incrate_tendsto_rows (μ := M.P.toMeasure) (ι := S) (F := F) (by linarith : 1 ≤ p) he
      (fun ν y ω ↦ cellMatrix ν.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω)
      (fun y ω ↦ inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω)
      (fun ν y ↦ (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
        measurable_cellMatrix ν.2 hl _ i j).aemeasurable)
      (fun y ↦ Hm γ hγ hle4 M hM hrot m n y (hsub y)) hLp hfinR
    simpa only [X, cellAvg, finsum_eq_sum_of_fintype] using key
  have hY := fun u (hu : vecNorm u = 1) ↦ HL γ hγ hle3 M hM hrot u hu p hp m n hl
  have hcm := fun a ↦ ENNReal.Tendsto.const_mul (hY e' he') (Or.inr (ENNReal.ofReal_ne_top (r := a)))
  rw [(Hs γ hγ hle2 M hM hrot v hv p hp m n hl).1]
  exact ⟨⟨le_of_tendsto_of_tendsto' (hcm _) (hY v hv) fun ν ↦ (hsand ν).1.1,
    le_of_tendsto_of_tendsto' (hY v hv) (hcm _) fun ν ↦ (hsand ν).1.2⟩,
    le_of_tendsto_of_tendsto' (hcm _) hrow fun ν ↦ (hsand ν).2.1,
    le_of_tendsto_of_tendsto' hrow (hcm _) fun ν ↦ (hsand ν).2.2⟩

/-- (11.28) at `ν = 0` (08:326-329), for the cells of scale `-N` in `□_0`: for unit vectors `e'`, `e`, `v`,
`p ≥ 2` and `N ≥ 2`, `d^{-p/2} 𝒮⁰_p(N) ≤ E ⨍_Q |𝔹_Qᵗ v|^p ≤ d^{p/2} 𝒮⁰_p(N)` and the same for
`E ⨍_Q |𝔹_Q e|^p`. -/
theorem incrate_vectors (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' e v : Vec d, vecNorm e' = 1 → vecNorm e = 1 → vecNorm v = 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ (N : ℤ) (hN : 2 ≤ N),
        (ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e' p N hN ≤
            ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) v) ^ p) ∂M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) v) ^ p) ∂M.P.toMeasure ≤
            ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p N hN) ∧
        (ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e' p N hN ≤
            ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (matVecMul
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) e) ^ p) ∂M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (matVecMul
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) e) ^ p) ∂M.P.toMeasure ≤
            ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p N hN) := by
  obtain ⟨γA, hγA, H⟩ := incrate_vectors_aux d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' e v he' he hv p hp N hN ↦ ?_⟩
  have h := H γ hγ hle M hM hrot e' e v he' he hv p hp 0 (-N) (by omega)
  have e1 : (0 : ℤ) - -N = N := by ring
  simp only [e1] at h
  exact h

end IntermittentField
