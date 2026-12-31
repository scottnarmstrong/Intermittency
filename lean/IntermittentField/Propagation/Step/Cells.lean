module

public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.subcubeIndex
public import IntermittentField.Block.Decoupling.Marginal
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Stat
import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Block.Remainders.Main
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Frozen.neZero_of_model

/-! # (Lemma 7.1): designs in subcells, and the cell machinery of the sizes (Lemma 7.2)

`04:19–31`. A design in a cell `I` of scale `a` chooses the ambient cell `x` uniformly in `𝒞_{n_*}(I)` and the tuple
`Q⃗ ∼ π` independently of it.

* `pgstep_cells_tile`: the first assertion. For `n_* ≤ a' ≤ a`, the cells of `𝒞_{n_*}(I)` are the cells
  `c + o`, with `c` a corner of the cells `I' ∈ 𝒞_{a'}(I)` and `o ∈ 𝒞_{n_*}(I')`
  (`blockCellEquiv`): the cell `I'` is uniform and, given `I'`, the ambient cell is uniform in `I'`, so the
  tuple has the law `π_{I'}`.
* `pgstep_cells_marginal`: (e.prop.marginal), averaged over the pairs: for `φ ≥ 0` on the cells of
  scale `n_j`, `∫ φ(Q_j) dπ_{I'_i}` is at most `K` times the average of `φ` over `𝒞_{n_j}(I'_i)`
  (`dc_fiber_le`, `dc_marginal`).
* `pgstepTuple`, `pgstepAvg`: the tuples `(b⁻¹ 𝔹_{V,x+Q_j})_j` and `⟨⟨·⟩⟩` before the expectation (`04:35`).
* `pgstep_transfer`, `pgstep_transfer_scaled`: `⟨⟨∑_j F_j(Q_j)⟩⟩ ≤ K ∑_j (pair-cell averages at scale n_j)`.
* `pgstep_pair_second_child`, `pgstep_pair_second_grand`: `E ⨍_{i,y} |𝔹|_F² ≤ d² M(n)` for the cells of
  `V_z` and `V'_i` (stationarity, `gndesc_lintegral_cellAvg_descent`, Lemma 6.1(3)).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Proof
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d r : ℕ}

/-- **Lemma 7.1, first assertion** (`04:25`): an average over the cells of a cube is the average over its subcubes of
the averages over the cells of the subcube. -/
theorem pgstep_cells_tile {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) (F : cellIndex d n l → ℝ) :
    cellAvg (cellIndex d n l) F = cellAvg (subcubeIndex d n k l) fun c ↦
      cellAvg (cellIndex d n k) fun o ↦ F (blockCellEquiv hnk hkl (c, o)) := by
  classical
  have h1 : Finite (cellIndex d n k) := (finite_cellIndex d n k).to_subtype
  have h2 : Finite (subcubeIndex d n k l) :=
    ((finite_cellIndex d n l).subset fun z hz ↦ hz.2).to_subtype
  have h3 : Finite (cellIndex d n l) := (finite_cellIndex d n l).to_subtype
  have := Fintype.ofFinite (cellIndex d n k)
  have := Fintype.ofFinite (subcubeIndex d n k l)
  have := Fintype.ofFinite (cellIndex d n l)
  have hcard : Nat.card (cellIndex d n l) =
      Nat.card (subcubeIndex d n k l) * Nat.card (cellIndex d n k) := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr (blockCellEquiv hnk hkl)).symm
  have hsum : ∑ y, F y = ∑ c : subcubeIndex d n k l, ∑ o : cellIndex d n k,
      F (blockCellEquiv hnk hkl (c, o)) := by
    rw [← (blockCellEquiv hnk hkl).sum_comp, Fintype.sum_prod_type]
  simp only [cellAvg, finsum_eq_sum_of_fintype, hsum, hcard, Nat.cast_mul]
  rw [← Finset.sum_div, div_div, mul_comm]

/-- **(e.prop.marginal)** averaged over the pairs (`04:29`, `03:90`): for `φ_j ≥ 0` on the cells of scale
`n_j` of the pairs (the pair `i` at scale `n_*` is the pair `3^{n_*-n_j} i` at scale `n_j`), the average
over the pairs, the ambient cells `x` of `I'_i` and the tuples of `∑_j φ_j(Q_j)` is at most
`K ∑_j ⨍_{i,y} φ_j`. -/
theorem pgstep_cells_marginal (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K) {L' L m : ℤ}
    (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (φ : ∀ j, ∀ i : (Fin d → ℤ) × (Fin d → ℤ), pairCells d (D.slot j) L' i → ℝ)
    (hφ : ∀ j i y, 0 ≤ φ j i y) :
    pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) (fun i x ↦ ∑ T, (D.law T).toReal *
      ∑ j, φ j (dcScale (D.slot j) D.ambient i.1.1, dcScale (D.slot j) D.ambient i.1.2)
        (dcCellEquiv (D.slot_le j) ha i.1 (x, T j))) ≤
      K * ∑ j, pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m) (fun i y ↦ φ j i.1 y) := by
  classical
  have hfin (n : ℤ) : Fintype (pairIndex d n L' L m) :=
    @Fintype.ofFinite _ (finite_pairIndex d n L' L m)
  have hcard (j : Fin r) : Nat.card (pairIndex d (D.slot j) L' L m) =
      Nat.card (pairIndex d D.ambient L' L m) :=
    Nat.card_congr (dcPairEquiv (D.slot_le j) ha (hs j).2.1).symm
  have hpair (i : pairIndex d D.ambient L' L m) :
      cellAvg (pairCells d D.ambient L' i.1) (fun x ↦ ∑ T, (D.law T).toReal *
        ∑ j, φ j (dcScale (D.slot j) D.ambient i.1.1, dcScale (D.slot j) D.ambient i.1.2)
          (dcCellEquiv (D.slot_le j) ha i.1 (x, T j))) ≤
        K * ∑ j, cellAvg _ (φ j (dcScale (D.slot j) D.ambient i.1.1,
          dcScale (D.slot j) D.ambient i.1.2)) := by
    have := Fintype.ofFinite (pairCells d D.ambient L' i.1)
    have h1 (j : Fin r) := dc_marginal D hK j ha i.1
      (φ j (dcScale (D.slot j) D.ambient i.1.1, dcScale (D.slot j) D.ambient i.1.2)) (hφ j _)
    have h2 : (Fintype.card (pairCells d D.ambient L' i.1) : ℝ)⁻¹ * ∑ x, ∑ T, (D.law T).toReal *
        ∑ j, φ j (dcScale (D.slot j) D.ambient i.1.1, dcScale (D.slot j) D.ambient i.1.2)
          (dcCellEquiv (D.slot_le j) ha i.1 (x, T j)) =
        ∑ j, (Fintype.card (pairCells d D.ambient L' i.1) : ℝ)⁻¹ * ∑ x, ∑ T, (D.law T).toReal *
          φ j (dcScale (D.slot j) D.ambient i.1.1, dcScale (D.slot j) D.ambient i.1.2)
            (dcCellEquiv (D.slot_le j) ha i.1 (x, T j)) := by
      simp only [Finset.mul_sum]
      calc _ = ∑ x, ∑ j, ∑ T, (Fintype.card (pairCells d D.ambient L' i.1) : ℝ)⁻¹ *
              ((D.law T).toReal * φ j (dcScale (D.slot j) D.ambient i.1.1,
                dcScale (D.slot j) D.ambient i.1.2) (dcCellEquiv (D.slot_le j) ha i.1 (x, T j))) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    have h3 : cellAvg (pairCells d D.ambient L' i.1) (fun x ↦ ∑ T, (D.law T).toReal *
        ∑ j, φ j (dcScale (D.slot j) D.ambient i.1.1, dcScale (D.slot j) D.ambient i.1.2)
          (dcCellEquiv (D.slot_le j) ha i.1 (x, T j))) = (Fintype.card (pairCells d D.ambient L' i.1) : ℝ)⁻¹ *
          ∑ x, ∑ T, (D.law T).toReal * ∑ j, φ j (dcScale (D.slot j) D.ambient i.1.1,
            dcScale (D.slot j) D.ambient i.1.2) (dcCellEquiv (D.slot_le j) ha i.1 (x, T j)) := by
      simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, div_eq_inv_mul]
    rw [h3, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ h1 j
  have hR (j : Fin r) : pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m)
      (fun i y ↦ φ j i.1 y) = (∑ᶠ i : pairIndex d D.ambient L' L m,
        cellAvg _ (φ j (dcScale (D.slot j) D.ambient i.1.1, dcScale (D.slot j) D.ambient i.1.2))) /
        Nat.card (pairIndex d D.ambient L' L m) := by
    rw [pairCellAvg_eq_pairAvg, hcard j]
    congr 1
    have := hfin (D.slot j)
    have := hfin D.ambient
    simp only [finsum_eq_sum_of_fintype]
    exact ((dcPairEquiv (D.slot_le j) ha (hs j).2.1).sum_comp
      fun i' ↦ cellAvg (pairCells d (D.slot j) L' i'.1) (φ j i'.1)).symm
  have := hfin D.ambient
  calc _ = (∑ i : pairIndex d D.ambient L' L m, cellAvg (pairCells d D.ambient L' i.1) fun x ↦
        ∑ T, (D.law T).toReal * ∑ j, φ j (dcScale (D.slot j) D.ambient i.1.1,
          dcScale (D.slot j) D.ambient i.1.2) (dcCellEquiv (D.slot_le j) ha i.1 (x, T j))) /
        Nat.card (pairIndex d D.ambient L' L m) := by
        rw [pairCellAvg_eq_pairAvg]
        simp only [finsum_eq_sum_of_fintype]
    _ ≤ (∑ i : pairIndex d D.ambient L' L m, K * ∑ j, cellAvg _ (φ j (dcScale (D.slot j) D.ambient i.1.1,
          dcScale (D.slot j) D.ambient i.1.2))) / Nat.card (pairIndex d D.ambient L' L m) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hpair i) (Nat.cast_nonneg _)
    _ = _ := by
        rw [Finset.sum_congr rfl fun j _ ↦ hR j]
        simp only [finsum_eq_sum_of_fintype]
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]

/-- The tuple `(b⁻¹ 𝔹_{c+□_s, x+Q_j})_j` of the ambient cell `x` and the cells `T`. -/
@[expose] noncomputable def pgstepTuple (M : ABKModel d) (D : Design d r) (s : ℤ) (c : Vec d) (b : ℝ)
    (x : Fin d → ℤ) (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) :
    Fin r → Mat d :=
  haveI := neZero_of_model M
  fun j ↦ b⁻¹ • cubeMatrix M.nu_pos s c
  (cube (latticePt D.ambient x + latticePt (D.slot j) (T j : Fin d → ℤ)) (D.slot j)) ω

/-- `⟨⟨g⟩⟩` before the expectation (`04:35`): the average over the pairs `i`, the ambient cells `x` of `I'_i`
and the tuples `T`. -/
@[expose] noncomputable def pgstepAvg (D : Design d r) (L' L m : ℤ)
    (g : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) →
      ℝ) : ℝ :=
  pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) fun i x ↦
    ∑ T, (D.law T).toReal * g i.1 x T

/-- The cell `x + Q_j` is the cell `3^{n_*-n_j}x + c_j` of scale `n_j`. -/
theorem pgstepTuple_apply (M : ABKModel d) (D : Design d r) (s : ℤ) (z x : Fin d → ℤ) (b : ℝ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) (j : Fin r) :
    haveI := neZero_of_model M
    pgstepTuple M D s (latticePt D.ambient z) b x T ω j =
      b⁻¹ • cubeMatrix M.nu_pos s (latticePt (D.slot j) (dcScale (D.slot j) D.ambient z))
        (cube (latticePt (D.slot j) (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)))
          (D.slot j)) ω := by
  have := neZero_of_model M
  rw [pgstepTuple, latticePt_dcScale (D.slot_le j), latticePt_add, latticePt_dcScale (D.slot_le j)]

theorem pgstepTuple_cell (M : ABKModel d) (D : Design d r) (s : ℤ) (c : Vec d) (x : Fin d → ℤ) (b : ℝ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) (j : Fin r) :
    haveI := neZero_of_model M
    pgstepTuple M D s c b x T ω j = b⁻¹ • cubeMatrix M.nu_pos s c
      (cube (latticePt (D.slot j) (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)))
        (D.slot j)) ω := by
  have := neZero_of_model M
  rw [pgstepTuple, latticePt_add, latticePt_dcScale (D.slot_le j)]

/-- The marginal bound (`04:29`) for `⟨⟨·⟩⟩`: if the pair-cell averages of the nonnegative `F_j` at scale `n_j`
have expectations at most `B_j`, then `⟨⟨∑_j F_j(Q_j)⟩⟩ ≤ K ∑_j B_j`. -/
theorem pgstep_transfer (M : ABKModel d) (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K)
    {L' L m : ℤ} (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (F : Fin r → (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ)
    (hF0 : ∀ j i y ω, 0 ≤ F j i y ω)
    (hFm : ∀ j (i : pairIndex d (D.slot j) L' L m) (y : pairCells d (D.slot j) L' i.1),
      AEMeasurable (F j i.1 y) M.P.toMeasure) {B : Fin r → ℝ≥0∞}
    (hB : ∀ j, ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m)
      fun i y ↦ F j i.1 y ω) ∂M.P.toMeasure ≤ B j) :
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      F j (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2)
        (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)) ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal K * ∑ j, B j := by
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hpt (ω : ℤ → ShellField d) : pgstepAvg D L' L m (fun i x T ↦ ∑ j,
      F j (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2)
        (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)) ω) ≤
      K * ∑ j, pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m) fun i y ↦ F j i.1 y ω := by
    have := pgstep_cells_marginal D hK hs ha (fun j i y ↦ F j i y.1 ω) fun j i y ↦ hF0 _ _ _ _
    simpa only [pgstepAvg, dcCellEquiv_val] using this
  have ha0 (j : Fin r) (ω : ℤ → ShellField d) : 0 ≤ pairCellAvg (n := D.slot j) (L' := L') (L := L)
      (m := m) fun i y ↦ F j i.1 y ω := by
    have := Proof.finite_pairCellSigma d (D.slot j) L' L m
    let := Fintype.ofFinite (Σ i : pairIndex d (D.slot j) L' L m, pairCells d (D.slot j) L' i.1)
    rw [Proof.pairCellAvg_eq_sum]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hF0 _ _ _ _) (Nat.cast_nonneg _)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (K * ∑ j, pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m)
        fun i y ↦ F j i.1 y ω) ∂M.P.toMeasure := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal K * ∑ j, ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := D.slot j) (L' := L')
        (L := L) (m := m) fun i y ↦ F j i.1 y ω) ∂M.P.toMeasure := by
        simp_rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ ha0 j _]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum']
        exact fun j _ ↦ (gndesc_aemeasurable_pairCellAvg (hFm j)).ennreal_ofReal
    _ ≤ _ := by gcongr with j; exact hB j

theorem pgstep_matInner_smul (c : ℝ) (A : Mat d) : matInner (c • A) (c • A) = c ^ 2 * matInner A A := by
  simp only [matInner, matTranspose, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The cells of a pair `i = (z, z')` have the ancestor `W_{L'}(Q_y) = z'` (`06:29`, at the scale of the pair). -/
theorem pgstep_cellAvg_grand {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (Φ : (Fin d → ℝ) → (Fin d → ℤ) → ℝ) :
    cellAvg (cellIndex d n (m - 2)) (fun y ↦ Φ (descentCentre n L' y) y) =
      pairCellAvg (fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
        Φ (latticePt n i.1.2) y) := by
  rw [← Proof.pairCellAvg_reindex hs (fun y : cellIndex d n (m - 2) ↦ Φ (descentCentre n L' y) y)]
  congr 1
  funext i y
  simp only [Proof.pairCellEquiv_apply_val]
  have hz : ∀ k, (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 k := fun k ↦ by
    have h1 := i.2.2.1 k
    have h2 := i.2.1.1 k
    have h3 : (3 : ℤ) ^ (L' - 2 - n).toNat ∣ (3 : ℤ) ^ (L - 2 - n).toNat :=
      pow_dvd_pow _ (by omega)
    have := dvd_add (h1) (h3.trans h2)
    simpa using this
  have := gndesc_descentCentre_add (d := d) (n := n) (s := L') (by omega) hz
    (r := (y : Fin d → ℤ) - i.1.2) y.2
  rw [add_sub_cancel] at this
  rw [this]

/-- `E ⨍_{Q ∈ 𝒞_n(□_{a-2})} |𝔹_{□_a,Q}|_F² ≤ d² 𝒮_2(a;n)` (Lemma 6.1(3) and `03:28`). -/
theorem pgstep_cell_second (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n a : ℤ}
    (hna : n + 2 ≤ a) (e' : Vec d) (he' : vecNorm e' = 1) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (a - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos a 0 (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos a 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2) * structureFn M e' 2 a n hna := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  by_cases hY : structureFn M e' 2 a n hna = ⊤
  · rw [hY, ENNReal.mul_top (by simpa using hd0.ne')]
    exact le_top
  have hb (α : Fin d) : structureFn M (Pi.single α 1) 2 a n hna ≤
      ENNReal.ofReal (d * (structureFn M e' 2 a n hna).toReal) := by
    refine (bkrem_structureFn_single_le hd hcstar M hM hR hna e' he' α).trans_eq ?_
    rw [ENNReal.ofReal_mul hd0.le, ENNReal.ofReal_toReal hY]
  have := gndesc_moment_of_structureFn (by omega : 0 < d) M (p := 2) le_rfl hna hb
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at this
  refine this.trans_eq ?_
  conv_rhs => rw [← ENNReal.ofReal_toReal hY]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem pgstep_second_aux (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n a m : ℤ}
    (hna : n + 2 ≤ a) (ham : a ≤ m) (e' : Vec d) (he' : vecNorm e' = 1) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos a (descentCentre n a y) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos a (descentCentre n a y) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2) * structureFn M e' 2 a n hna := by
  have := neZero_of_model M
  have hG : Measurable fun p : Mat d × Mat d ↦ matInner p.1 p.1 :=
    gndesc_continuous_matInner_self.measurable.comp measurable_fst
  rw [gndesc_lintegral_cellAvg_descent d hd cstar γ hcstar M hM hR (G := fun p ↦ matInner p.1 p.1)
    hna hna le_rfl (by omega) hG fun _ ↦ gndesc_matInner_self_nonneg _]
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) (pgstep_cell_second hd hcstar M hM hR hna e' he')
  congr 2
  funext y
  rw [gndesc_descentCentre_zero (by omega) y.2]

/-- `E ⨍_{i,y} |𝔹_{V_z,Q_y}|_F² ≤ d² 𝒮_2(L;n)`. -/
theorem pgstep_pair_second_child (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) (he' : vecNorm e' = 1) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
      matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2) * structureFn M e' 2 L n (by omega) := by
  have := neZero_of_model M
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) (pgstep_second_aux hd hcstar M hM hR
    (by omega : n + 2 ≤ L) hs.2.2 e' he')
  rw [gndesc_cellAvg_descentCentre_eq hs (fun c y ↦ matInner
    (cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω)
    (cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω))]

/-- `E ⨍_{i,y} |𝔹_{V'_i,Q_y}|_F² ≤ d² 𝒮_2(L';n)`. -/
theorem pgstep_pair_second_grand (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) (he' : vecNorm e' = 1) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
      matInner (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2) * structureFn M e' 2 L' n hs.1 := by
  have := neZero_of_model M
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) (pgstep_second_aux hd hcstar M hM hR
    hs.1 (by omega : L' ≤ m) e' he')
  rw [pgstep_cellAvg_grand hs (fun c y ↦ matInner
    (cubeMatrix M.nu_pos L' c (cube (latticePt n y) n) ω)
    (cubeMatrix M.nu_pos L' c (cube (latticePt n y) n) ω))]

/-- The marginal bound for a tuple integrand `b⁻² F₀(Q_j)` (the tuple is the cell matrix divided by `b`). -/
theorem pgstep_transfer_scaled (M : ABKModel d) (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K)
    {L' L m : ℤ} (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (F₀ : Fin r → (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ)
    (hF0 : ∀ j i y ω, 0 ≤ F₀ j i y ω)
    (hFm : ∀ j (i : pairIndex d (D.slot j) L' L m) (y : pairCells d (D.slot j) L' i.1),
      AEMeasurable (F₀ j i.1 y) M.P.toMeasure) {b c : ℝ} (hb : 0 < b) {S : Fin r → ℝ≥0∞}
    (hB : ∀ j, ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := D.slot j) (L' := L') (L := L) (m := m)
      fun i y ↦ F₀ j i.1 y ω) ∂M.P.toMeasure ≤ ENNReal.ofReal c * S j) :
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      b⁻¹ ^ 2 * F₀ j (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2)
        (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)) ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal (K * (b⁻¹ ^ 2 * c)) * ∑ j, S j := by
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hbb : 0 ≤ b⁻¹ ^ 2 := by positivity
  refine (pgstep_transfer M D hK hs ha (fun j i y ω ↦ b⁻¹ ^ 2 * F₀ j i y ω)
    (fun j i y ω ↦ mul_nonneg hbb (hF0 j i y ω)) (fun j i y ↦ (hFm j i y).const_mul _)
    (B := fun j ↦ ENNReal.ofReal (b⁻¹ ^ 2) * (ENNReal.ofReal c * S j)) fun j ↦ ?_).trans_eq ?_
  · simp only [recurrence_pairCellAvg_const_mul, ENNReal.ofReal_mul hbb]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hB j)
  · rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul hK0, ← Finset.mul_sum, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hK0 hbb), mul_assoc]

end IntermittentField
