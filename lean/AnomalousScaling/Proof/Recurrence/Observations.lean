module

public import AnomalousScaling.Proof.Recurrence.Partition
public import AnomalousScaling.Proof.Recurrence.Sampling
public import AnomalousScaling.Frozen.Defs.obsChild
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.parentCell
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Frozen.haar_stationarity
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Cell observation laws in Proposition 4.1 -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

private theorem measurable_cellAvg_family {U : Type*} [MeasurableSpace U] {s : Set (Fin d → ℤ)}
    [Finite s] {F : U → s → ℝ} (hF : ∀ y, Measurable fun u ↦ F u y) :
    Measurable fun u ↦ cellAvg s (F u) := by
  classical
  let : Fintype s := Fintype.ofFinite s
  simpa only [cellAvg, finsum_eq_sum_of_fintype] using
    (Finset.univ.measurable_fun_sum fun y _ ↦ hF y).div_const (Nat.card s : ℝ)

/-- Translation of the whole family of cell matrices preserves the law of each cell average. -/
private theorem recurrence_cellAvg_map_translate (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {l : ℤ} (hl : n + 2 ≤ l) (z : Fin d → ℤ) {F : Mat d → ℝ} (hF : Measurable F) :
    let _ := neZero_of_model M
    let Q (z : Fin d → ℤ) (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) :=
      cellMatrix M.nu_pos hl (z := z) (z' := z + y.1) (by simpa only [add_sub_cancel_left] using y.2) ω
    let Q₀ (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) :=
      cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2) ω
    (∀ x, AEMeasurable (fun ω ↦ cellAvg _ (fun y ↦ F (Q x ω y))) M.P.toMeasure) ∧
    AEMeasurable (fun ω ↦ cellAvg _ (fun y ↦ F (Q₀ ω y))) M.P.toMeasure ∧
    Measure.map (fun ω ↦ cellAvg _ (fun y ↦ F (Q z ω y))) M.P.toMeasure =
      Measure.map (fun ω ↦ cellAvg _ (fun y ↦ F (Q₀ ω y))) M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  let Q (z : Fin d → ℤ) (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) :=
    cellMatrix M.nu_pos hl (z := z) (z' := z + y.1) (by simpa only [add_sub_cancel_left] using y.2) ω
  let Q₀ (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) :=
    cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2) ω
  let : Finite (cellIndex d n (l - 2)) := (finite_cellIndex d n (l - 2)).to_subtype
  let H (U : cellIndex d n (l - 2) → Mat d) := cellAvg _ (fun y ↦ F (U y))
  have hH : Measurable H := measurable_cellAvg_family (fun y ↦ hF.comp (measurable_pi_apply y))
  have hQ (x : Fin d → ℤ) : Measurable (Q x) := by
    refine Measurable.of_eval fun y ↦ Measurable.of_eval fun i ↦
      Measurable.of_eval fun j ↦ ?_
    exact measurable_cellMatrix M.nu_pos hl _ i j
  have hd : 2 ≤ d := M.shellPrefix.dimension
  have hh := (AnomalousScaling.haar_stationarity d hd cstar hcstar γ hγ M hM hR n e e' he he').2 l hl z
  have hQ₀ : Measurable Q₀ := by
    refine Measurable.of_eval fun y ↦ Measurable.of_eval fun i ↦
      Measurable.of_eval fun j ↦ ?_
    exact measurable_cellMatrix M.nu_pos hl _ i j
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (hH.comp (hQ x)).aemeasurable
  · exact (hH.comp hQ₀).aemeasurable
  · change Measure.map (H ∘ Q z) M.P.toMeasure = Measure.map (H ∘ Q₀) M.P.toMeasure
    rw [← Measure.map_map hH (hQ z), ← Measure.map_map hH hQ₀]
    exact congrArg (Measure.map H) hh.2

private theorem cellAvg_equiv {s t : Set (Fin d → ℤ)} [Finite s] [Finite t]
    (e : s ≃ t) (f : t → ℝ) :
    cellAvg s (f ∘ e) = cellAvg t f := by
  classical
  let : Fintype s := Fintype.ofFinite s
  let : Fintype t := Fintype.ofFinite t
  rw [cellAvg, cellAvg, Nat.card_congr e, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [Function.comp_apply, Equiv.sum_comp e]

/-- The grandchild average is a translate of the centred cell average. -/
theorem recurrence_grandCellAvg_map (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) {F : Mat d → ℝ}
    (hF : Measurable F) :
    let _ := neZero_of_model M
    let G (ω : ℤ → ShellField d) := cellAvg _ (fun y ↦ F (grandCell M hs (i := i) y ω))
    let G₀ (ω : ℤ → ShellField d) := cellAvg (cellIndex d n (L' - 2)) fun y ↦
      F (cellMatrix M.nu_pos hs.1 (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2) ω)
    AEMeasurable G M.P.toMeasure ∧ AEMeasurable G₀ M.P.toMeasure ∧
      Measure.map G M.P.toMeasure = Measure.map G₀ M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  let E := pairCellOffsetEquiv (n := n) (L' := L') i.1
  let : Finite (pairCells d n L' i.1) := finite_pairCells i.1
  let : Finite (cellIndex d n (L' - 2)) := (finite_cellIndex d n (L' - 2)).to_subtype
  have hh := recurrence_cellAvg_map_translate M hγ hcstar hM hR he he' hs.1 i.1.2 hF
  have heq (ω : ℤ → ShellField d) :
      cellAvg _ (fun y ↦ F (grandCell M hs (i := i) y ω)) =
        cellAvg (cellIndex d n (L' - 2)) (fun y ↦ F (cellMatrix M.nu_pos hs.1
          (z := i.1.2) (z' := i.1.2 + y.1) (by simpa only [add_sub_cancel_left] using y.2) ω)) := by
    let g (y : pairCells d n L' i.1) := F (grandCell M hs y ω)
    rw [← cellAvg_equiv E.symm g]
    rfl
  dsimp only
  simp_rw [heq]
  exact ⟨hh.1 _, hh.2⟩

/-- The parent moment equals the average over the cells of the pairs. -/
theorem recurrence_parent_moment_of_pos (M : ABKModel d) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    let _ := neZero_of_model M
    structureFunction M n e e' p m = ∫⁻ ω, ENNReal.ofReal
      (pairCellAvg fun _ y ↦ vecNorm (matVecMul (matTranspose (parentCell M hs y ω)) e') ^ p)
      ∂M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  have hm : n + 2 ≤ m := by omega
  have hh := AnomalousScaling.structureFunction_eq_cellAvg_of_pos M hR hm he he' hp
  refine hh.trans (lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_)
  let f (y : cellIndex d n (m - 2)) := vecNorm (matVecMul (matTranspose
    (cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2) ω)) e') ^ p
  change cellAvg _ f = _
  rw [← pairCellAvg_reindex hs f]
  apply congrArg (@pairCellAvg d n L' L m)
  funext i y
  have hval := pairCellEquiv_apply_val hs ⟨i, y⟩
  let yy : cellIndex d n (m - 2) := ⟨y.1, hval ▸ (pairCellEquiv hs ⟨i, y⟩).2⟩
  change f (pairCellEquiv hs ⟨i, y⟩) = f yy
  exact congrArg f (Subtype.ext hval)

theorem recurrence_parent_moment (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    let _ := neZero_of_model M
    structureFunction M n e e' p m = ∫⁻ ω, ENNReal.ofReal
      (pairCellAvg fun _ y ↦ vecNorm (matVecMul (matTranspose (parentCell M hs y ω)) e') ^ p)
      ∂M.P.toMeasure := by
  have := And.intro hγ (And.intro hcstar hM)
  exact recurrence_parent_moment_of_pos M hR he he' (zero_lt_two.trans_le hp) hs

/-- The arithmetic mean of integrable cell observations is integrable. -/
theorem recurrence_integrable_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set (Fin d → ℤ)} [Finite s] {f : Ω → s → ℝ}
    (hf : ∀ y, Integrable (fun ω ↦ f ω y) μ) :
    Integrable (fun ω ↦ cellAvg s (f ω)) μ := by
  classical
  let : Fintype s := Fintype.ofFinite s
  simpa only [cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv] using
    (integrable_finsetSum Finset.univ fun y _ ↦ hf y).mul_const (Nat.card s : ℝ)⁻¹

/-- Finite averaging commutes with the integral of the observations. -/
theorem recurrence_integral_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set (Fin d → ℤ)} [Finite s] {f : Ω → s → ℝ}
    (hf : ∀ y, Integrable (fun ω ↦ f ω y) μ) :
    (∫ ω, cellAvg s (f ω) ∂μ) = cellAvg s (fun y ↦ ∫ ω, f ω y ∂μ) := by
  classical
  let : Fintype s := Fintype.ofFinite s
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  rw [integral_div, integral_finsetSum]
  exact fun y _ ↦ hf y

/-- Finite mean of nonnegative observations gives integrability of each cell. -/
theorem recurrence_integrable_of_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set (Fin d → ℤ)} [Finite s] {f : Ω → s → ℝ}
    (hf : ∀ y, AEMeasurable (fun ω ↦ f ω y) μ) (hn : ∀ ω y, 0 ≤ f ω y)
    (havg : (∫⁻ ω, ENNReal.ofReal (cellAvg s (f ω)) ∂μ) < ⊤) (y : s) :
    Integrable (fun ω ↦ f ω y) μ := by
  classical
  let : Fintype s := Fintype.ofFinite s
  let I := (Fintype.card s : ℝ)
  let : Nonempty s := ⟨y⟩
  have hI : 0 < I := Nat.cast_pos.mpr Fintype.card_pos
  have hle (ω : Ω) : f ω y ≤ I * cellAvg s (f ω) := by
    rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    change f ω y ≤ I * ((∑ z, f ω z) / I)
    rw [mul_div_cancel₀ _ hI.ne']
    exact Finset.single_le_sum (f := f ω) (fun z _ ↦ hn ω z) (Finset.mem_univ _)
  have hm : AEMeasurable (fun ω ↦ cellAvg s (f ω)) μ := by
    simpa only [cellAvg, finsum_eq_sum_of_fintype] using
      (Finset.univ.aemeasurable_fun_sum fun z _ ↦ hf z).div_const (Nat.card s : ℝ)
  refine ⟨(hf y).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ hn ω y)).2 ?_⟩
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle ω)).trans_lt ?_
  simp_rw [ENNReal.ofReal_mul hI.le]
  rw [lintegral_const_mul'' _ hm.ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top havg

theorem continuous_recurrence_cell_power (x : Vec d) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun Q : Mat d ↦ vecNorm (matVecMul (matTranspose Q) x) ^ p) := by
  refine (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.comp ?_).rpow_const (fun _ ↦ Or.inr hp)
  show Continuous (fun Q : Mat d ↦ matVecMul (matTranspose Q) x)
  unfold matVecMul matTranspose
  fun_prop

/-- Each observation in a translated family has a finite moment if the structure function is
finite. The mean of their moments is the structure function of the centred cube. -/
private theorem recurrence_shiftedCell_moments (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) {l : ℤ} (hl : n + 2 ≤ l)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p l < ⊤)
    (z : Fin d → ℤ) :
    let _ := neZero_of_model M
    let f (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) := vecNorm
      (matVecMul (matTranspose (cellMatrix M.nu_pos hl (z := z) (z' := z + y.1)
        (by simpa only [add_sub_cancel_left] using y.2) ω)) e') ^ p
    (∀ y, Integrable (fun ω ↦ f ω y) M.P.toMeasure) ∧
      cellAvg _ (fun y ↦ ∫ ω, f ω y ∂M.P.toMeasure) = (structureFunction M n e e' p l).toReal := by
  let : NeZero d := neZero_of_model M
  let : Finite (cellIndex d n (l - 2)) := (finite_cellIndex d n (l - 2)).to_subtype
  let F (A : Mat d) := vecNorm (matVecMul (matTranspose A) e') ^ p
  let f (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) :=
    F (cellMatrix M.nu_pos hl (z := z) (z' := z + y.1)
      (by simpa only [add_sub_cancel_left] using y.2) ω)
  let f₀ (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) :=
    F (cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2) ω)
  have hF : Measurable F := (continuous_recurrence_cell_power e' hp.le).measurable
  have hh := recurrence_cellAvg_map_translate M hγ hcstar hM hR he he' hl z hF
  have hhmap : Measure.map (fun ω ↦ cellAvg _ (f ω)) M.P.toMeasure =
      Measure.map (fun ω ↦ cellAvg _ (f₀ ω)) M.P.toMeasure := hh.2.2
  have hm : (∫⁻ ω, ENNReal.ofReal (cellAvg _ (f ω)) ∂M.P.toMeasure) =
      structureFunction M n e e' p l := by
    have hhS := AnomalousScaling.structureFunction_eq_cellAvg_of_pos M hR hl he he' hp
    have hh₁ : AEMeasurable (fun ω ↦ cellAvg _ (f ω)) M.P.toMeasure := hh.1 z
    have hh₂ : AEMeasurable (fun ω ↦ cellAvg _ (f₀ ω)) M.P.toMeasure := hh.2.1
    rw [← lintegral_map' ENNReal.measurable_ofReal.aemeasurable hh₁,
      hhmap, lintegral_map' ENNReal.measurable_ofReal.aemeasurable hh₂]
    exact hhS.symm
  have hf (y : cellIndex d n (l - 2)) : AEMeasurable (fun ω ↦ f ω y) M.P.toMeasure := by
    apply Measurable.aemeasurable
    apply hF.comp
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact measurable_cellMatrix M.nu_pos hl _ i j
  have hf0 (ω) (y) : 0 ≤ f ω y := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hfint := recurrence_integrable_of_cellAvg hf hf0 (hm.trans_lt hS)
  refine ⟨hfint, ?_⟩
  have hnonneg : ∀ᵐ ω ∂M.P.toMeasure, 0 ≤ cellAvg _ (f ω) := by
    refine ae_of_all _ fun ω ↦ ?_
    exact div_nonneg (finsum_nonneg (hf0 ω)) (Nat.cast_nonneg _)
  rw [← recurrence_integral_cellAvg hfint, ← hm,
    integral_eq_lintegral_of_nonneg_ae hnonneg (recurrence_integrable_cellAvg hfint).1]

/-- The expected grandchild moment is independent of the pair. -/
theorem recurrence_grand_moments_of_pos (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L' < ⊤)
    (i : pairIndex d n L' L m) :
    let _ := neZero_of_model M
    (∀ y : pairCells d n L' i.1, Integrable (fun ω ↦ vecNorm (obsGrand M hs e' y ω) ^ p) M.P.toMeasure) ∧
    cellAvg _ (fun y : pairCells d n L' i.1 ↦ ∫ ω, vecNorm (obsGrand M hs e' y ω) ^ p ∂M.P.toMeasure) =
      (structureFunction M n e e' p L').toReal := by
  let : NeZero d := neZero_of_model M
  let E := pairCellOffsetEquiv (n := n) (L' := L') i.1
  let : Finite (pairCells d n L' i.1) := finite_pairCells i.1
  let : Finite (cellIndex d n (L' - 2)) := (finite_cellIndex d n (L' - 2)).to_subtype
  have hh := recurrence_shiftedCell_moments M hγ hcstar hM hR he he' hp hs.1 hS i.1.2
  let F (ω : ℤ → ShellField d) (y : pairCells d n L' i.1) := vecNorm (obsGrand M hs e' y ω) ^ p
  have hI (y : cellIndex d n (L' - 2)) : Integrable (fun ω ↦ F ω (E.symm y)) M.P.toMeasure :=
    hh.1 y
  refine ⟨fun y ↦ ?_, ?_⟩
  · have hy := hI (E y)
    rw [E.symm_apply_apply] at hy
    exact hy
  · change cellAvg _ (fun y ↦ ∫ ω, F ω y ∂M.P.toMeasure) = _
    rw [← cellAvg_equiv E.symm]
    exact hh.2

theorem recurrence_grand_moments (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L' < ⊤)
    (i : pairIndex d n L' L m) :
    let _ := neZero_of_model M
    (∀ y : pairCells d n L' i.1, Integrable (fun ω ↦ vecNorm (obsGrand M hs e' y ω) ^ p) M.P.toMeasure) ∧
    cellAvg _ (fun y : pairCells d n L' i.1 ↦ ∫ ω, vecNorm (obsGrand M hs e' y ω) ^ p ∂M.P.toMeasure) =
      (structureFunction M n e e' p L').toReal := by
  exact recurrence_grand_moments_of_pos M hγ hcstar hM hR he he' (zero_lt_two.trans_le hp) hs hS i

/-- Integrating the mean of the pair-cell observations commutes with the finite average. -/
theorem recurrence_integral_pairCellAvg_sections {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ}
    (hf : ∀ i y, Integrable (fun ω ↦ f ω i y) μ) :
    (∫ ω, pairCellAvg (f ω) ∂μ) = pairCellAvg (fun i y ↦ ∫ ω, f ω i y ∂μ) := by
  classical
  let : Fintype (pairIndex d n L' L m) := @Fintype.ofFinite _ (finite_pairIndex d n L' L m)
  simp_rw [pairCellAvg_eq_pairAvg, finsum_eq_sum_of_fintype]
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let : Finite (pairCells d n L' i.1) := finite_pairCells i.1
    exact recurrence_integral_cellAvg (hf i)
  · intro i _
    let : Finite (pairCells d n L' i.1) := finite_pairCells i.1
    exact recurrence_integrable_cellAvg (hf i)

theorem recurrence_zero_mem_cellIndex (d : ℕ) (n k : ℤ) :
    (0 : Fin d → ℤ) ∈ cellIndex d n k := by
  apply mem_openCubeSet_originCube_iff.mpr
  intro i
  have hp : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero, mul_zero]
  constructor <;> linarith

private theorem recurrence_cellAvg_const {s : Set (Fin d → ℤ)} [Finite s] [Nonempty s] (r : ℝ) :
    cellAvg s (fun _ ↦ r) = r := by
  classical
  let : Fintype s := Fintype.ofFinite s
  rw [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Child moments are integrable, and their average over the pairs is the child structure function. -/
theorem recurrence_child_moments_of_pos (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L < ⊤) :
    let _ := neZero_of_model M
    (∀ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1),
      Integrable (fun ω ↦ vecNorm (obsChild M hs e' y ω) ^ p) M.P.toMeasure) ∧
    pairCellAvg (fun i y ↦ ∫ ω, vecNorm (obsChild M hs e' (i := i) y ω) ^ p ∂M.P.toMeasure) =
      (structureFunction M n e e' p L).toReal := by
  let : NeZero d := neZero_of_model M
  have hL : n + 2 ≤ L := by omega
  let f (z : subcubeIndex d n (L - 2) (m - 2)) (y : cellIndex d n (L - 2)) (ω : ℤ → ShellField d) :=
    vecNorm (matVecMul (matTranspose (cellMatrix M.nu_pos hL (z := z.1) (z' := z.1 + y.1)
      (by simpa only [add_sub_cancel_left] using y.2) ω)) e') ^ p
  have hshift (z : subcubeIndex d n (L - 2) (m - 2)) :=
    recurrence_shiftedCell_moments M hγ hcstar hM hR he he' hp hL hS z.1
  have hrewrite (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
      f ⟨i.1.1, i.2.1⟩ ⟨y.1 - i.1.1, recurrence_childOffset_mem hs i y⟩ ω =
      vecNorm (obsChild M hs e' y ω) ^ p := by
    let obs (w : {w : Fin d → ℤ // w - i.1.1 ∈ cellIndex d n (L - 2)}) :=
      vecNorm (matVecMul (matTranspose (cellMatrix M.nu_pos hL w.2 ω)) e') ^ p
    let u : {w : Fin d → ℤ // w - i.1.1 ∈ cellIndex d n (L - 2)} :=
      ⟨i.1.1 + (y.1 - i.1.1), by
        simpa only [add_sub_cancel_left] using recurrence_childOffset_mem hs i y⟩
    let v : {w : Fin d → ℤ // w - i.1.1 ∈ cellIndex d n (L - 2)} :=
      ⟨y.1, recurrence_childOffset_mem hs i y⟩
    have h : u = v := Subtype.ext (add_sub_cancel _ _)
    change obs u = obs v
    exact congrArg obs h
  refine ⟨fun i y ↦ ?_, ?_⟩
  · have hh := (hshift ⟨i.1.1, i.2.1⟩).1 ⟨y.1 - i.1.1, recurrence_childOffset_mem hs i y⟩
    change Integrable (fun ω ↦ f _ _ ω) M.P.toMeasure at hh
    simpa only [hrewrite] using hh
  · simp_rw [← hrewrite]
    rw [recurrence_pairCellAvg_child hs (fun z y ↦ ∫ ω, f z y ω ∂M.P.toMeasure)]
    have heq : (fun z : subcubeIndex d n (L - 2) (m - 2) ↦
        cellAvg _ (fun y ↦ ∫ ω, f z y ω ∂M.P.toMeasure)) =
        fun _ ↦ (structureFunction M n e e' p L).toReal := by
      funext z
      exact (hshift z).2
    rw [heq]
    let : Finite (subcubeIndex d n (L - 2) (m - 2)) :=
      ((finite_cellIndex d n (m - 2)).subset fun _ hz ↦ hz.2).to_subtype
    let : Nonempty (subcubeIndex d n (L - 2) (m - 2)) :=
      ⟨⟨0, fun j ↦ dvd_zero _, recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
    exact recurrence_cellAvg_const _

theorem recurrence_child_moments (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L < ⊤) :
    let _ := neZero_of_model M
    (∀ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1),
      Integrable (fun ω ↦ vecNorm (obsChild M hs e' y ω) ^ p) M.P.toMeasure) ∧
    pairCellAvg (fun i y ↦ ∫ ω, vecNorm (obsChild M hs e' (i := i) y ω) ^ p ∂M.P.toMeasure) =
      (structureFunction M n e e' p L).toReal := by
  exact recurrence_child_moments_of_pos M hγ hcstar hM hR he he' (zero_lt_two.trans_le hp) hs hS

/-- A relative estimate on each cell passes to the uniform mean. -/
theorem recurrence_abs_pairCellAvg_sub_smul_le
    {f g : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ} {a ε : ℝ}
    (h : ∀ i y, |f i y - a * g i y| ≤ ε * g i y) :
    |pairCellAvg f - a * pairCellAvg g| ≤ ε * pairCellAvg g := by
  classical
  let ι := (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)
  simp only [pairCellAvg_eq_sum, ← mul_div_assoc, ← sub_div, abs_div,
    Nat.abs_cast, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun (z : ι) _ ↦ h z.1 z.2)) (Nat.cast_nonneg _)

end AnomalousScaling.Proof
