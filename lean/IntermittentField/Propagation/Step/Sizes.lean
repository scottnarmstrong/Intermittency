module

public import IntermittentField.Propagation.Step.Cells
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Pairs
public import IntermittentField.Block.Objects.Basic
import AnomalousScaling.Frozen.neZero_of_model
import IntermittentField.Block.Remainders.Main
import IntermittentField.Frozen.block_mean_startup
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Sig
public import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.OneBlock

/-! # (Lemma 7.2): sizes across one block

`04:33–70`, for one copy of the shells (the `N` copies are handled copy by copy: the bounds are for
`|𝐕|_F² = ∑_{j,ι}|V^ι_j|²`, and every copy has the law of the first). The objects: `pgstepTuple` (`𝐗`, `𝐔`,
`𝐙`), `pgstepRv`, `pgstepUSig`, `pgstepRd` and the average `pgstepAvg` (`⟨⟨·⟩⟩`).
* `pgstep_sizes`: `|δ| ≤ C√γ` and the bounds for `𝐗`, `𝐔`, `𝐑^d`, `𝐑^v`, `𝐔·Σ_i` of (e.prop.sizes).
* `pgstep_avg_eq_designAvg`: `⟨⟨g(𝐙)⟩⟩ = ⟨g⟩_m` (pointwise in the shells).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Proof
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d r : ℕ}

/-- `⟨⟨|𝐕|_F²⟩⟩` for a tuple of normalized cell matrices of a cube whose centre is a coordinate `c i` of the
pair: at most `K b⁻² d²` times `∑_j 𝒮_2(s;n_j)`, from the second moments of the cells. -/
theorem pgstep_size_aux (M : ABKModel d) (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K)
    {L' L m s : ℤ} (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (hsj : ∀ j, D.slot j + 2 ≤ s) (e' : Vec d) {b : ℝ} (hb : 3 / 4 ≤ b)
    (c : (Fin d → ℤ) × (Fin d → ℤ) → Fin d → ℤ)
    (hc : ∀ i j, c (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2) =
      dcScale (D.slot j) D.ambient (c i))
    (hcell : ∀ j (i : pairIndex d (D.slot j) L' L m) (y : pairCells d (D.slot j) L' i.1),
      cube (latticePt (D.slot j) y) (D.slot j) ⊆ cube (latticePt (D.slot j) (c i.1)) s)
    (hmom : ∀ j, haveI := neZero_of_model M
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m) fun i y ↦
        matInner (cubeMatrix M.nu_pos s (latticePt (D.slot j) (c i.1))
          (cube (latticePt (D.slot j) y) (D.slot j)) ω)
          (cubeMatrix M.nu_pos s (latticePt (D.slot j) (c i.1))
          (cube (latticePt (D.slot j) y) (D.slot j)) ω)) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((d : ℝ) ^ 2) * structureFn M e' 2 s (D.slot j) (hsj j)) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepTuple M D s (latticePt D.ambient (c i)) b x T ω j)
        (pgstepTuple M D s (latticePt D.ambient (c i)) b x T ω j)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (K * (b⁻¹ ^ 2 * (d : ℝ) ^ 2)) * ∑ j, structureFn M e' 2 s (D.slot j) (hsj j) := by
  have := neZero_of_model M
  have hb0 : 0 < b := by linarith
  have hint : ∀ ω, (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepTuple M D s (latticePt D.ambient (c i)) b x T ω j)
        (pgstepTuple M D s (latticePt D.ambient (c i)) b x T ω j)) =
      pgstepAvg D L' L m fun i x T ↦ ∑ j, b⁻¹ ^ 2 * (fun j i y ω ↦
        matInner (cubeMatrix M.nu_pos s (latticePt (D.slot j) (c i))
          (cube (latticePt (D.slot j) y) (D.slot j)) ω)
          (cubeMatrix M.nu_pos s (latticePt (D.slot j) (c i))
          (cube (latticePt (D.slot j) y) (D.slot j)) ω)) j
          (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2)
          (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)) ω := fun ω ↦ by
    unfold pgstepAvg
    congr 1
    funext i x
    congr 1
    funext T
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hc, pgstepTuple_apply, pgstep_matInner_smul]
  refine (lintegral_congr fun ω ↦ by rw [hint ω]).trans_le (pgstep_transfer_scaled M D hK hs ha
    (fun j i y ω ↦ matInner (cubeMatrix M.nu_pos s (latticePt (D.slot j) (c i))
          (cube (latticePt (D.slot j) y) (D.slot j)) ω)
          (cubeMatrix M.nu_pos s (latticePt (D.slot j) (c i))
          (cube (latticePt (D.slot j) y) (D.slot j)) ω))
    (fun j i y ω ↦ gndesc_matInner_self_nonneg _) (fun j i y ↦
      gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix M s _ (cube_isDomain _ _).1.measurableSet (hcell j i y))) hb0 hmom)

/-- **Lemma 7.2, `𝐗`** (`04:55`, `04:67`): `⟨⟨|𝐗|_F²⟩⟩ ≤ K b⁻² d² ∑_j M_L(n_j)`, for `b ≥ 3/4`. -/
theorem pgstep_size_X (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (D : Design d r)
    {K : ℝ} (hK : D.HasMarginalConstant K) {L' L m : ℤ}
    (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (e' : Vec d) (he' : vecNorm e' = 1) {b : ℝ} (hb : 3 / 4 ≤ b) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepTuple M D L (latticePt D.ambient i.1) b x T ω j)
        (pgstepTuple M D L (latticePt D.ambient i.1) b x T ω j)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (K * (b⁻¹ ^ 2 * (d : ℝ) ^ 2)) *
        ∑ j, structureFn M e' 2 L (D.slot j) (by have := hs j; omega) := by
  refine pgstep_size_aux M D hK hs ha (fun j ↦ by have := hs j; omega) e' hb Prod.fst (fun _ _ ↦ rfl)
    (fun j i y ↦ ?_) fun j ↦ pgstep_pair_second_child hd hcstar M hM hR (hs j) e' he'
  exact (gndesc_cube_subset_cell (by have := hs j; omega) (gndesc_pair_sub_mem (hs j) i y)).trans
    (gndesc_cube_mono (by have := hs j; omega))

/-- **Lemma 7.2, `𝐔`** (`04:56`): `⟨⟨|𝐔|_F²⟩⟩ ≤ K b⁻² d² ∑_j M_{L'}(n_j)`, for `b ≥ 3/4`. -/
theorem pgstep_size_U (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (D : Design d r)
    {K : ℝ} (hK : D.HasMarginalConstant K) {L' L m : ℤ}
    (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (e' : Vec d) (he' : vecNorm e' = 1) {b : ℝ} (hb : 3 / 4 ≤ b) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepTuple M D L' (latticePt D.ambient i.2) b x T ω j)
        (pgstepTuple M D L' (latticePt D.ambient i.2) b x T ω j)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (K * (b⁻¹ ^ 2 * (d : ℝ) ^ 2)) *
        ∑ j, structureFn M e' 2 L' (D.slot j) (hs j).1 := by
  refine pgstep_size_aux M D hK hs ha (fun j ↦ (hs j).1) e' hb Prod.snd (fun _ _ ↦ rfl)
    (fun j i y ↦ ?_) fun j ↦ pgstep_pair_second_grand hd hcstar M hM hR (hs j) e' he'
  exact (gndesc_cube_subset_cell (by have := hs j; omega) (show (y : Fin d → ℤ) - i.1.2 ∈
    cellIndex d (D.slot j) (L' - 2) from y.2)).trans (gndesc_cube_mono (by omega))

private theorem pgstep_delta_arith {bL bm t : ℝ} (hL : |bL - 1| ≤ t) (hm : |bm - 1| ≤ t) (ht : t ≤ 1 / 4) :
    3 / 4 ≤ bL ∧ |1 - bL / bm| ≤ 8 / 3 * t := by
  have hm1 := abs_le.1 hm
  have hL1 := abs_le.1 hL
  have hpos : 0 < bm := by linarith
  refine ⟨by linarith, ?_⟩
  rw [show 1 - bL / bm = (bm - bL) / bm by field_simp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos,
    abs_le]
  constructor <;> nlinarith [(abs_nonneg (bL - 1)).trans hL]

/-- **Lemma 7.2, `⟨⟨g(𝐙)⟩⟩ = ⟨g⟩_m`** (`04:35`, before the expectation): choosing a pair `i` and then the
tuple in `I'_i` is choosing the tuple by the design in `□_{m-2}` (`pairCellEquiv`), for every `g`. -/
theorem pgstep_avg_eq_designAvg (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (b : ℝ) (g : (Fin r → Mat d) → ℝ)
    (ω : ℤ → ShellField d) :
    pgstepAvg D L' L m (fun _ x T ↦ g (pgstepTuple M D m 0 b x T ω)) =
      cellAvg (cellIndex d D.ambient (m - 2)) fun x ↦
        ∑ T, (D.law T).toReal * g (pgstepTuple M D m 0 b x T ω) := by
  rw [← Proof.pairCellAvg_reindex hs (fun x : cellIndex d D.ambient (m - 2) ↦
    ∑ T, (D.law T).toReal * g (pgstepTuple M D m 0 b x T ω))]
  unfold pgstepAvg
  congr 1
  funext i x
  simp only [Proof.pairCellEquiv_apply_val]

/-- The remainder `𝐑^v = 𝐗·(Id + 𝐓_z) - 𝐔·P_i` (`04:41`). -/
@[expose] noncomputable def pgstepRv (M : ABKModel d) (D : Design d r) (m L L' : ℤ) (b : ℝ)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) : Fin r → Mat d :=
  fun j ↦ pgstepTuple M D L (latticePt D.ambient i.1) b x T ω j *
      (1 + bkobjT M m L (latticePt D.ambient i.1) ω) -
    pgstepTuple M D L' (latticePt D.ambient i.2) b x T ω j *
      bkobjP M m L L' (latticePt D.ambient i.1, latticePt D.ambient i.2) ω

/-- The tuple `𝐔·Σ_i` (`04:41`). -/
@[expose] noncomputable def pgstepUSig (M : ABKModel d) (D : Design d r) (m L L' : ℤ) (b : ℝ)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) : Fin r → Mat d :=
  fun j ↦ pgstepTuple M D L' (latticePt D.ambient i.2) b x T ω j *
    bkobjSig M m L L' (latticePt D.ambient i.1, latticePt D.ambient i.2) ω

/-- The remainder `𝐑^d = 𝐙·b_m/b_L - 𝐗·(Id + 𝐓_z) - 𝐔·Σ_i` (`04:41`), with `b = b_L` and `𝐙` normalized
by `b` here. -/
@[expose] noncomputable def pgstepRd (M : ABKModel d) (D : Design d r) (m L L' : ℤ) (b : ℝ)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) : Fin r → Mat d :=
  fun j ↦ pgstepTuple M D m 0 b x T ω j -
    pgstepTuple M D L (latticePt D.ambient i.1) b x T ω j *
      (1 + bkobjT M m L (latticePt D.ambient i.1) ω) - pgstepUSig M D m L L' b i x T ω j

/-- The cells of a pair `i = (z, z')` lie in `V_z`, `V'_i` and `□_m`. -/
theorem pgstep_pair_cell_sub {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube (latticePt n i.1.1) L ∧
    cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube (latticePt n i.1.2) L' ∧
    cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 m := by
  refine ⟨(gndesc_cube_subset_cell (by omega) (gndesc_pair_sub_mem hs i y)).trans
    (gndesc_cube_mono (by omega)), (gndesc_cube_subset_cell (by omega)
      (show (y : Fin d → ℤ) - i.1.2 ∈ cellIndex d n (L' - 2) from y.2)).trans
    (gndesc_cube_mono (by omega)), ?_⟩
  have := (gndesc_cell_subset (n := n) (s := m) (x := 0) (by omega)
    (by simpa using gndesc_pair_mem hs i y)).2
  rwa [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at this

/-- The integrand of Theorem 4.3(4.1) at the cell `y` of scale `n` of the pair `i`. -/
@[expose] noncomputable def pgstepRemV (M : ABKModel d) (m L L' n : ℤ) (i : (Fin d → ℤ) × (Fin d → ℤ))
    (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  matInner (cubeMatrix M.nu_pos L (latticePt n i.1) (cube (latticePt n y) n) ω *
        (1 + bkobjT M m L (latticePt n i.1) ω) -
      cubeMatrix M.nu_pos L' (latticePt n i.2) (cube (latticePt n y) n) ω *
        bkobjP M m L L' (latticePt n i.1, latticePt n i.2) ω)
    (cubeMatrix M.nu_pos L (latticePt n i.1) (cube (latticePt n y) n) ω *
        (1 + bkobjT M m L (latticePt n i.1) ω) -
      cubeMatrix M.nu_pos L' (latticePt n i.2) (cube (latticePt n y) n) ω *
        bkobjP M m L L' (latticePt n i.1, latticePt n i.2) ω) +
    matInner (cubeMatrix M.nu_pos L' (latticePt n i.2) (cube (latticePt n y) n) ω *
        bkobjSig M m L L' (latticePt n i.1, latticePt n i.2) ω)
      (cubeMatrix M.nu_pos L' (latticePt n i.2) (cube (latticePt n y) n) ω *
        bkobjSig M m L L' (latticePt n i.1, latticePt n i.2) ω)

/-- The integrand of Theorem 4.3(4.2) at the cell `y` of scale `n` of the pair `i`. -/
@[expose] noncomputable def pgstepRemD (M : ABKModel d) (m L L' n : ℤ) (i : (Fin d → ℤ) × (Fin d → ℤ))
    (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
      cubeMatrix M.nu_pos L (latticePt n i.1) (cube (latticePt n y) n) ω *
        (1 + bkobjT M m L (latticePt n i.1) ω) -
      cubeMatrix M.nu_pos L' (latticePt n i.2) (cube (latticePt n y) n) ω *
        bkobjSig M m L L' (latticePt n i.1, latticePt n i.2) ω)
    (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
      cubeMatrix M.nu_pos L (latticePt n i.1) (cube (latticePt n y) n) ω *
        (1 + bkobjT M m L (latticePt n i.1) ω) -
      cubeMatrix M.nu_pos L' (latticePt n i.2) (cube (latticePt n y) n) ω *
        bkobjSig M m L L' (latticePt n i.1, latticePt n i.2) ω)

/-- The tuple integrands are `b⁻²` times the cell integrands. -/
theorem pgstep_tuple_remV (M : ABKModel d) (D : Design d r) (m L L' : ℤ) (b : ℝ)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) (j : Fin r) :
    matInner (pgstepRv M D m L L' b i x T ω j) (pgstepRv M D m L L' b i x T ω j) +
      matInner (pgstepUSig M D m L L' b i x T ω j) (pgstepUSig M D m L L' b i x T ω j) =
    b⁻¹ ^ 2 * pgstepRemV M m L L' (D.slot j)
      (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2)
      (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)) ω := by
  have := neZero_of_model M
  simp only [pgstepRv, pgstepUSig, pgstepRemV, pgstepTuple_apply, latticePt_dcScale (D.slot_le j),
    smul_mul_assoc, ← smul_sub, pgstep_matInner_smul]
  ring

theorem pgstep_tuple_remD (M : ABKModel d) (D : Design d r) (m L L' : ℤ) (b : ℝ)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) (j : Fin r) :
    matInner (pgstepRd M D m L L' b i x T ω j) (pgstepRd M D m L L' b i x T ω j) =
    b⁻¹ ^ 2 * pgstepRemD M m L L' (D.slot j)
      (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2)
      (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)) ω := by
  have := neZero_of_model M
  simp only [pgstepRd, pgstepUSig, pgstepRemD, pgstepTuple_cell, latticePt_dcScale (D.slot_le j),
    smul_mul_assoc]
  rw [← smul_sub, ← smul_sub, pgstep_matInner_smul]

theorem pgstepRem_aemeasurable (M : ABKModel d) {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    AEMeasurable (pgstepRemV M m L L' n i.1 y) M.P.toMeasure ∧
      AEMeasurable (pgstepRemD M m L L' n i.1 y) M.P.toMeasure := by
  have := neZero_of_model M
  obtain ⟨s1, s2, s3⟩ := pgstep_pair_cell_sub hs i y
  have hm := (cube_isDomain (latticePt n (y : Fin d → ℤ)) n).1.measurableSet
  have cL := gndesc_aemeasurable_cubeMatrix M L _ hm s1
  have cL' := gndesc_aemeasurable_cubeMatrix M L' _ hm s2
  have cm := gndesc_aemeasurable_cubeMatrix M m _ hm s3
  have hT : AEMeasurable (fun ω ↦ (1 : Mat d) + bkobjT M m L (latticePt n i.1.1) ω)
      M.P.toMeasure := (gndesc_aemeasurable_add_sub (μ := M.P.toMeasure) (U := fun _ ↦ (1 : Mat d))
    aemeasurable_const (bkobj_measurable_T M m L (latticePt n i.1.1)).aemeasurable).1
  have hP : AEMeasurable (bkobjP M m L L' (latticePt n i.1.1, latticePt n i.1.2)) M.P.toMeasure :=
    (bkobj_measurable_P M m L L' (latticePt n i.1.1, latticePt n i.1.2)).aemeasurable
  have hS : AEMeasurable (bkobjSig M m L L' (latticePt n i.1.1, latticePt n i.1.2)) M.P.toMeasure :=
    (bkobj_measurable_Sig M m L L' (latticePt n i.1.1, latticePt n i.1.2)).aemeasurable
  have hA := gndesc_aemeasurable_mul cL hT
  have hB := gndesc_aemeasurable_mul cL' hP
  have hC := gndesc_aemeasurable_mul cL' hS
  have hAB := (gndesc_aemeasurable_add_sub hA hB).2
  have hD := (gndesc_aemeasurable_add_sub (gndesc_aemeasurable_add_sub cm hA).2 hC).2
  exact ⟨((gndesc_continuous_matInner_self.measurable.comp_aemeasurable hAB).add
    (gndesc_continuous_matInner_self.measurable.comp_aemeasurable hC)),
    gndesc_continuous_matInner_self.measurable.comp_aemeasurable hD⟩

private theorem pgstep_size_rem (M : ABKModel d) (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K)
    {L' L m : ℤ} (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (e' : Vec d) {b c₁ c₂ : ℝ} (hb : 0 < b)
    (h₁ : ∀ j, ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m)
      fun i y ↦ pgstepRemV M m L L' (D.slot j) i.1 y ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal c₁ * structureFn M e' 2 L' (D.slot j) (hs j).1)
    (h₂ : ∀ j, ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m)
      fun i y ↦ pgstepRemD M m L L' (D.slot j) i.1 y ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal c₂ * structureFn M e' 2 L' (D.slot j) (hs j).1) :
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      (matInner (pgstepRv M D m L L' b i x T ω j) (pgstepRv M D m L L' b i x T ω j) +
        matInner (pgstepUSig M D m L L' b i x T ω j) (pgstepUSig M D m L L' b i x T ω j)))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (K * (b⁻¹ ^ 2 * c₁)) * ∑ j, structureFn M e' 2 L' (D.slot j) (hs j).1 ∧
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepRd M D m L L' b i x T ω j) (pgstepRd M D m L L' b i x T ω j))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (K * (b⁻¹ ^ 2 * c₂)) * ∑ j, structureFn M e' 2 L' (D.slot j) (hs j).1 := by
  constructor
  · simp only [pgstep_tuple_remV]
    exact pgstep_transfer_scaled M D hK hs ha (fun j i y ω ↦ pgstepRemV M m L L' (D.slot j) i y ω)
      (fun j i y ω ↦ add_nonneg (gndesc_matInner_self_nonneg _) (gndesc_matInner_self_nonneg _)) (fun j i y ↦ (pgstepRem_aemeasurable M (hs j) i y).1)
      hb h₁
  · simp only [pgstep_tuple_remD]
    exact pgstep_transfer_scaled M D hK hs ha (fun j i y ω ↦ pgstepRemD M m L L' (D.slot j) i y ω)
      (fun j i y ω ↦ gndesc_matInner_self_nonneg _) (fun j i y ↦ (pgstepRem_aemeasurable M (hs j) i y).2)
      hb h₂

private theorem pgstep_const_le {K b c e s C₀ : ℝ} (hK : 0 ≤ K) (hb : 3 / 4 ≤ b) (hs : 0 ≤ s)
    (hc : c ≤ e * s) (he : 0 ≤ e) (hC : 16 / 9 * e ≤ C₀) : K * (b⁻¹ ^ 2 * c) ≤ C₀ * K * s := by
  have hb0 : 0 < b := by linarith
  have hbi : b⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hb0 (by norm_num)]; linarith
  have hbb : b⁻¹ ^ 2 ≤ 16 / 9 := by nlinarith [inv_nonneg.2 hb0.le]
  have h1 : b⁻¹ ^ 2 * c ≤ b⁻¹ ^ 2 * (e * s) := mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : b⁻¹ ^ 2 * (e * s) ≤ 16 / 9 * (e * s) := mul_le_mul_of_nonneg_right hbb (by positivity)
  have h3 : 16 / 9 * (e * s) ≤ C₀ * s := by nlinarith
  nlinarith

/-- **Lemma 7.2** (`04:49–60`) for one copy of the shells and a design with marginal constant `K`:
`|δ| ≤ C√γ` and the bounds (e.prop.sizes) for `𝐗`, `𝐔`, `𝐑^v`, `𝐔·Σ_i` and `𝐑^d`, all with `b = b_L`. -/
theorem pgstep_sizes (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      haveI := neZero_of_model M
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      |1 - meanFactor M L / meanFactor M m| ≤ C * Real.sqrt γ ∧
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m → ∀ hL : ∀ j, D.slot j + 2 ≤ L,
      ∀ hD : ∀ j, D.slot j + 2 ≤ L',
        ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
          matInner (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T ω j)
            (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T ω j))
          ∂M.P.toMeasure ≤ ENNReal.ofReal (C * K) * ∑ j, structureFn M e' 2 L (D.slot j) (hL j) ∧
        ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
          matInner (pgstepTuple M D L' (latticePt D.ambient i.2) (meanFactor M L) x T ω j)
            (pgstepTuple M D L' (latticePt D.ambient i.2) (meanFactor M L) x T ω j))
          ∂M.P.toMeasure ≤ ENNReal.ofReal (C * K) * ∑ j, structureFn M e' 2 L' (D.slot j) (hD j) ∧
        ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
          matInner (pgstepRd M D m L L' (meanFactor M L) i x T ω j)
            (pgstepRd M D m L L' (meanFactor M L) i x T ω j)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * K * γ ^ 2) * ∑ j, structureFn M e' 2 L' (D.slot j) (hD j) ∧
        ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
          (matInner (pgstepRv M D m L L' (meanFactor M L) i x T ω j)
              (pgstepRv M D m L L' (meanFactor M L) i x T ω j) +
            matInner (pgstepUSig M D m L L' (meanFactor M L) i x T ω j)
              (pgstepUSig M D m L L' (meanFactor M L) i x T ω j))) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * K * γ) * ∑ j, structureFn M e' 2 L' (D.slot j) (hD j) := by
  obtain ⟨Hs, hHs, J₁a, hrem⟩ := bkrem_remainders d hd cstar hcstar κ hκ
  obtain ⟨J₁b, hst⟩ := block_mean_startup d hd cstar hcstar κ hκ
  refine ⟨Hs, hHs, max J₁a J₁b, fun J j₀ j₁ hJ h1 h2 h3 ↦ ?_⟩
  obtain ⟨C₁, γ₁, hγ₁, hr⟩ := hrem J j₀ j₁ ((le_max_left _ _).trans hJ) h1 h2 h3
  obtain ⟨C₂, γ₂, hγ₂, hs'⟩ := hst J j₀ j₁ ((le_max_right _ _).trans hJ) h1 h2 h3
  refine ⟨8 / 3 * |C₂| + 16 / 9 * d ^ 2 + 16 / 9 * |C₁|, min γ₁ γ₂, lt_min hγ₁ hγ₂,
    fun R hR γ hγ hγle hH M hM hRot nflat hflat m hm ↦ ?_⟩
  have := neZero_of_model M
  intro h L L'
  have hγ2 : γ ≤ γ₂ := hγle.trans (min_le_right _ _)
  obtain ⟨-, hbL, hC2, -⟩ := hs' γ hγ hγ2 M hM hRot L 0 (L - 2) le_rfl
  obtain ⟨-, hbm, -, -⟩ := hs' γ hγ hγ2 M hM hRot m 0 (m - 2) le_rfl
  obtain ⟨hb34, hδ⟩ := pgstep_delta_arith hbL hbm hC2
  have hsq := Real.sqrt_nonneg γ
  refine ⟨hδ.trans ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self C₂, abs_nonneg C₁, sq_nonneg (d : ℝ)]) hsq
  intro e' he' r D K hK hnf hDm hL hD
  have hh1 : 1 ≤ blockLength κ γ := by
    have : 1 ≤ Hs * (1 + R) := by nlinarith
    exact_mod_cast this.trans hH
  have hjh : (0 : ℤ) ≤ j₀ * h := by positivity
  have hJh : (0 : ℤ) ≤ J * h := by positivity
  have hj₁ : (j₁ : ℤ) * h = j₀ * h + J * h + h := by rw [h3]; push_cast; ring
  have hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := fun j ↦ ⟨hD j, by omega, by omega⟩
  have ha : D.ambient + 2 ≤ L' := by omega
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hb0 : 0 < meanFactor M L := by linarith
  have hDm' : D.ambient + 2 + j₁ * blockLength κ γ ≤ m := hDm
  have hrj := fun j ↦ hr R hR γ hγ (hγle.trans (min_le_left _ _)) hH M hM hRot nflat hflat m hm e' he'
    (D.slot j) (hnf j) (by have := D.slot_le j; omega) (hD j)
  have h₂ : ∀ j, ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m)
      fun i y ↦ pgstepRemD M m L L' (D.slot j) i.1 y ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal (C₁ * γ ^ 2) * structureFn M e' 2 L' (D.slot j) (hs j).1 := fun j ↦ (hrj j).2
  obtain ⟨hRv, hRd⟩ := pgstep_size_rem M D hK hs ha e' hb0 (fun j ↦ (hrj j).1) h₂
  have hCd : 16 / 9 * (d : ℝ) ^ 2 ≤ 8 / 3 * |C₂| + 16 / 9 * d ^ 2 + 16 / 9 * |C₁| := by
    nlinarith [abs_nonneg C₂, abs_nonneg C₁]
  have hC1 : 16 / 9 * |C₁| ≤ 8 / 3 * |C₂| + 16 / 9 * d ^ 2 + 16 / 9 * |C₁| := by
    nlinarith [abs_nonneg C₂, sq_nonneg (d : ℝ)]
  have hX := pgstep_const_le (c := (d : ℝ) ^ 2) (e := (d : ℝ) ^ 2) hK0 hb34 zero_le_one
    (by simp) (sq_nonneg _) hCd
  rw [mul_one] at hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (pgstep_size_X hd hcstar M hM hRot D hK hs ha e' he' hb34).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hX) le_rfl)
  · exact (pgstep_size_U hd hcstar M hM hRot D hK hs ha e' he' hb34).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hX) le_rfl)
  · exact hRd.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (pgstep_const_le hK0 hb34 (sq_nonneg γ)
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg γ)) (abs_nonneg _) hC1)) le_rfl)
  · exact hRv.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (pgstep_const_le hK0 hb34 hγ.le
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) hγ.le) (abs_nonneg _) hC1)) le_rfl)

end IntermittentField
