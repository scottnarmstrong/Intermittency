module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Moment
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-!
# (e.ex.limit): the structure function at positive viscosity converges (08:20-22)

For fixed scales `n + 2 ≤ m` and as `ν ↓ 0`, `𝒮^ν_p(m; n) → 𝒮⁰_p(m - n)`: each of the finitely many cell matrices
converges almost surely (`tendsto_cubeMatrix_inviscidCellMatrix`), and the deterministic face bound
allows dominated convergence on the finite cell average.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `| |Aᵗe| - |Bᵗe| | ≤ ‖A - B‖` for a unit vector `e`. -/
theorem exconv_abs_vecNorm_sub_le (A B : Mat d) {e : Vec d} (he : vecNorm e = 1) :
    |vecNorm (matVecMul (matTranspose A) e) - vecNorm (matVecMul (matTranspose B) e)| ≤
      matrixOperatorNorm (A - B) := by
  have h1 : matVecMul (matTranspose A) e - matVecMul (matTranspose B) e =
      matVecMul (matTranspose (A - B)) e := by
    ext i
    simp [matVecMul, matTranspose, sub_mul, Finset.sum_sub_distrib]
  have h2 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (A - B)) e
  rw [he, mul_one, Proof.matrixOperatorNorm_matTranspose] at h2
  refine le_trans ?_ h2
  rw [← h1]
  simpa [vecNorm] using abs_norm_sub_norm_le (WithLp.toLp 2 (matVecMul (matTranspose A) e) :
    EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (matVecMul (matTranspose B) e))

/-- The `L^p` moments of `|(𝔹^{(m,ν)}_Q)ᵗ e'|` converge to those of the inviscid cell matrix, for
every cell `Q ⊆ □_m` whose limit moment is finite. -/
theorem exconv_tendsto_cell (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p → ∀ (m n : ℤ) (y : Fin d → ℤ),
        cube (latticePt n y) n ⊆ cube 0 m →
        AEMeasurable (fun ω ↦ vecNorm (matVecMul (matTranspose
          (inviscidCellMatrix m (latticePt n y) n ω)) e')) M.P.toMeasure ∧
        (∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (matTranspose
          (inviscidCellMatrix m (latticePt n y) n ω)) e') ^ p) ∂M.P.toMeasure < ⊤ →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (matTranspose
          (cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω)) e') ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix m (latticePt n y) n ω)) e') ^ p) ∂M.P.toMeasure))) := by
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp m n y hQ ↦ ?_⟩
  obtain ⟨hae, hLp⟩ := H γ hγ hle M hM hrot m n y hQ
  have hp0 : 0 < p := by linarith
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  have hmeas : ∀ ν : {v : ℝ // 0 < v}, AEMeasurable
      (fun ω ↦ vecNorm (matVecMul (matTranspose (cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω)) e'))
      M.P.toMeasure := fun ν ↦
    (gndesc_continuous_vecNorm_transpose e').measurable.comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } m 0
        (measurableSet_cube _ _) (by simpa using hQ))
  have hseq : Tendsto (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 1), by positivity⟩ : {v : ℝ // 0 < v})) atTop F :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  have hconv : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      vecNorm (matVecMul (matTranspose (cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω)) e')) F
      (𝓝 (vecNorm (matVecMul (matTranspose (inviscidCellMatrix m (latticePt n y) n ω)) e'))) :=
    hae.mono fun ω h ↦ ((gndesc_continuous_vecNorm_transpose e').tendsto _).comp h
  have hg : AEMeasurable (fun ω ↦ vecNorm (matVecMul (matTranspose
      (inviscidCellMatrix m (latticePt n y) n ω)) e')) M.P.toMeasure :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ hmeas _) (hconv.mono fun ω h ↦ h.comp hseq)
  refine ⟨hg, fun hfin ↦ exconv_tendsto_lintegral_rpow hp hmeas hg (fun _ _ ↦ vecNorm_nonneg _)
    (fun _ ↦ vecNorm_nonneg _) hfin ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLp p hp0)
      (fun _ ↦ zero_le) (fun ν ↦ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (abs_nonneg _) (exconv_abs_vecNorm_sub_le _ _ he) hp0.le

private theorem exconv_tendsto_inviscidCellAvg (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 0 < p → ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2))
            fun y ↦ vecNorm (matVecMul (matTranspose (inviscidCellMatrix m (latticePt n y) n ω)) e') ^ p)
            ∂M.P.toMeasure)) := by
  obtain ⟨C, hC, HC⟩ := exconv_face_le d
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp m n hl ↦ ?_⟩
  have := ivlim_neBot
  set S := cellIndex d n (m - 2) with hSd
  have hz0 : latticePt n (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero n
  have hmem : ∀ y : S, (y : Fin d → ℤ) - 0 ∈ cellIndex d n (m - 2) := fun y ↦ by simp
  have hsub : ∀ y : S, cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 m := fun y ↦ by
    simpa [hz0] using (gndesc_cell_subset (x := 0) hl (hmem y)).2
  have hB : ∀ (ν : {v : ℝ // 0 < v}) (y : S) (ω : ℤ → ShellField d),
      cellMatrix ν.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω =
        cubeMatrix ν.2 m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω := fun ν y ω ↦ by
    simpa [hz0] using (cubeMatrix_eq_cellMatrix ν.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω).symm
  have hfin := (finite_cellIndex d n (m - 2)).to_subtype
  have := Fintype.ofFinite S
  have hg : Continuous fun B : Mat d ↦ vecNorm (matVecMul (matTranspose B) e') ^ p :=
    (gndesc_continuous_vecNorm_transpose e').rpow_const fun _ ↦ Or.inr hp.le
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun _ ↦ ENNReal.ofReal ((C * (3 : ℝ) ^ (m - n)) ^ p))
    (Eventually.of_forall fun ν ↦ exconv_measurable_cellAvg { M with nu := ν.1, nu_pos := ν.2 } hl
      hg.measurable) (Eventually.of_forall fun ν ↦ Eventually.of_forall fun ω ↦
      ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity) fun y ↦ ?_)) ?_ ?_
  · exact Real.rpow_le_rpow (vecNorm_nonneg _) ((exconv_vecNorm_transpose_le_frobNorm _ he).trans
      (HC ν.2 hl (hmem y) ω).2) hp.le
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_ne_top
  · have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ y : S, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        cubeMatrix ν.2 m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω) (comap Subtype.val (𝓝[>] 0))
        (𝓝 (inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω)) :=
      ae_all_iff.2 fun y ↦ (H γ hγ hle M hM hrot m n y (hsub y)).1
    filter_upwards [hall] with ω hω
    simp only [hB]
    show Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ENNReal.ofReal (cellAvg S fun y : S ↦ vecNorm (matVecMul
      (matTranspose (cubeMatrix ν.2 m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω)) e') ^ p))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (ENNReal.ofReal (cellAvg S fun y : S ↦ vecNorm (matVecMul
      (matTranspose (inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω)) e') ^ p)))
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_finsetSum _ fun y _ ↦ (hg.tendsto _).comp (hω y)).div_const _)

/-- **(11.3) at the outer scale `0`.** For `p > 0` and `N ≥ 2`, `𝒮^ν_p(0; -N) → 𝒮⁰_p(N)` as `ν ↓ 0`. -/
theorem scale_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 0 < p → ∀ (N : ℤ) (hN : 2 ≤ N),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-N) (by omega))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (inviscidStructureFn M e' p N hN)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := exconv_tendsto_inviscidCellAvg d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp N hN ↦ ?_⟩
  have h := H γ hγ hle M hM hrot e' he p hp 0 (-N) (by omega)
  unfold inviscidStructureFn
  convert h using 2
  refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_
  exact ivcells_cellAvg_congr (congrArg (cellIndex d (-N)) (zero_sub 2).symm) (fun _ ↦ rfl)

/-- (e.ex.limit), first half: `𝒮^ν_p(m; n) → 𝒮⁰_p(m - n)` as `ν ↓ 0`, for fixed scales `n + 2 ≤ m`. -/
theorem exconv_limit_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p → ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (inviscidStructureFn M e' p (m - n) (by omega))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H⟩ := exconv_tendsto_inviscidCellAvg d hd cstar hcstar
  obtain ⟨γ2, h2, Hs⟩ := ivcells_structure_of_one_le d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot e' he p hp m n hl ↦ ?_⟩
  have h := H γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he p (by linarith) m n hl
  rwa [(Hs γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he p hp m n hl).1] at h

/-- (e.ex.limit), first half: `𝒮^ν_p(m; n) → 𝒮⁰_p(m - n)` as `ν ↓ 0`, for fixed scales `n + 2 ≤ m`. -/
theorem exconv_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (inviscidStructureFn M e' p (m - n) (by omega))) := by
  obtain ⟨γA, hγA, H⟩ := exconv_limit_of_one_le d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp ↦ H γ hγ hle M hM hrot e' he p (by linarith)⟩

end IntermittentField
