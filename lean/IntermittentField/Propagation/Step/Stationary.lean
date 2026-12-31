module

public import IntermittentField.Propagation.Step.Cells
public import AnomalousScaling.Proof.Recurrence.Sampling
public import Mathlib.Probability.Independence.Basic
public import MatrixChaos.Frozen.Defs.covTensor
import IntermittentField.Genealogy.Descent.Stat
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Pairs
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Proof.Recurrence.Observations

/-! # (Lemma 7.2) stationarity of the child tuples: `⟨⟨g(𝐗)⟩⟩ = ⟨g⟩_L`

`04:35`, `04:50–52`. Choosing a pair `i = (z, z')` uniformly and then a tuple in `I'_i` is choosing the tuple by the
design in `□_{m-2}` (`gndesc_cellAvg_descentCentre_eq`); the child tuple of the ambient cell `x` is the tuple of the
cubes `V_z`, `z = W_L(x)`. The expectation of its design average does not depend on `m` (`gndesc_avg_tile`,
translation invariance of the family `(𝔹_{v+V,v+Q})`, `gndesc_identDistrib_translate`): this is
`gndesc_lintegral_cellAvg_descent` for a whole tuple `(𝔹_{W_L(Q_j), Q_j})_j` of cells `Q_j = x + Q_j'` of one ambient
cell `x` (that lemma is stated for one cell).

* `pgstep_aemeasurable_tuple`: the tuples `𝐗`, `𝐔` are a.e. measurable in the shells.
* `pgstep_lintegral_stationary`: `E ⟨⟨g(𝐗)⟩⟩ = E ⨍_{x ∈ 𝒞_{n_*}(□_{L-2})} ∑_T π(T) g(b⁻¹ 𝔹_{□_L, x+Q_T})`, i.e.
  `⟨g⟩_L` of `pgstep_integral_designLaw` in lintegral form, for every measurable `g ≥ 0`.

**The design average `⟨⟨·⟩⟩` as a finite weighted sum.** `04:35`. `⟨⟨g⟩⟩ = ∑_t c_t g(t)` over the indices
`t = ((i, x), T)` (`PgIdx`), with the weights `c_t = π(T) / #{(i, x)}` (`pgstepWeight`): `pgstepAvg_eq_sum`,
`pgstepWeight_sum`. The mean of a design average is the design average of the means (`pgstepAvg_integral`).

**`N` independent copies of the shells.** `04:12`–`04:14`. The `N` copies live on `Fin N → Ω₀` with `Measure.pi`;
`pgcopy F ω ι = F (ω ι)` is the object `F` of the copy `ι`. Independence, symmetry, integrals and covariances of a
copy are those of the single copy (`pgcopy_indep`, `pgcopy_iIndep`, `pgcopy_identDistrib`, `pgcopy_integral`,
`pgcopy_covTensor`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d r : ℕ}

/-- The tuple of the cells `x + Q_j` of an ambient cell `x` inside `c + □_s` is a.e. measurable in the shells. -/
theorem pgstep_aemeasurable_tuple (M : ABKModel d) (D : Design d r) {s : ℤ} {c : Vec d} (b : ℝ)
    {x : Fin d → ℤ} (hc : cube (latticePt D.ambient x) D.ambient ⊆ cube c s)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
    AEMeasurable (fun ω ↦ pgstepTuple M D s c b x T ω) M.P.toMeasure := by
  have := neZero_of_model M
  unfold pgstepTuple
  refine aemeasurable_pi_iff.2 fun j ↦ ?_
  exact (gndesc_aemeasurable_cubeMatrix M s c (cube_isDomain _ _).1.measurableSet
    ((cube_add_cell_subset (latticePt D.ambient x) (D.slot_le j) (T j).2).trans hc)).const_smul b⁻¹

private theorem pgstepTuple_eq (M : ABKModel d) (D : Design d r) (s : ℤ) (c : Vec d) (b : ℝ)
    (x : Fin d → ℤ) (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    pgstepTuple M D s c b x T ω = fun j ↦ b⁻¹ • cubeMatrix M.nu_pos s c
      (cube (latticePt D.ambient x + latticePt (D.slot j) (T j : Fin d → ℤ)) (D.slot j)) ω := rfl

/-- Translation invariance of a finite family of cube matrices: the law of
`(𝔹_{v+c₀, v+q_i+□_{k_i}})_i` equals that of `(𝔹_{c₀, q_i+□_{k_i}})_i` (for cubes inside `c₀ + □_s`). -/
theorem pgstep_translate_family (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {ι : Type*} (v c₀ : Vec d) (s : ℤ) (q : ι → Vec d) (k : ι → ℤ)
    (h : ∀ i, cube (q i) (k i) ⊆ cube c₀ s) {G : (ι → Mat d) → ℝ≥0∞} (hG : Measurable G) :
    haveI := neZero_of_model M
    ∫⁻ ω, G (fun i ↦ cubeMatrix M.nu_pos s (v + c₀) (cube (v + q i) (k i)) ω) ∂M.P.toMeasure =
      ∫⁻ ω, G (fun i ↦ cubeMatrix M.nu_pos s c₀ (cube (q i) (k i)) ω) ∂M.P.toMeasure := by
  have := neZero_of_model M
  have hid := gndesc_identDistrib_translate d hd cstar γ hcstar M hM hRot v
  have hΨ : Measurable fun F : CubePair d → Mat d ↦ G fun i ↦ F ⟨((c₀, s), (q i, k i)), h i⟩ :=
    hG.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  exact (hid.comp hΨ).lintegral_eq

private theorem pgstep_lintegral_sum_T (M : ABKModel d) (D : Design d r) (s : ℤ) (c : Vec d) (b : ℝ)
    (x : Fin d → ℤ) {g : (Fin r → Mat d) → ℝ} (hg0 : ∀ U, 0 ≤ g U)
    (hm : ∀ T, AEMeasurable (fun ω ↦ g (pgstepTuple M D s c b x T ω)) M.P.toMeasure) :
    ∫⁻ ω, ENNReal.ofReal (∑ T, (D.law T).toReal * g (pgstepTuple M D s c b x T ω)) ∂M.P.toMeasure =
      ∑ T, D.law T * ∫⁻ ω, ENNReal.ofReal (g (pgstepTuple M D s c b x T ω)) ∂M.P.toMeasure := by
  have hw : ∀ T, 0 ≤ (D.law T).toReal := fun T ↦ ENNReal.toReal_nonneg
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun T _ ↦ mul_nonneg (hw T) (hg0 _),
    ENNReal.ofReal_mul (hw _), ENNReal.ofReal_toReal (D.law.apply_ne_top _)]
  rw [lintegral_finsetSum' _ fun T _ ↦ (hm T).ennreal_ofReal.const_mul _]
  exact Finset.sum_congr rfl fun T _ ↦ lintegral_const_mul' _ _ (D.law.apply_ne_top _)

/-- **Lemma 7.2, `⟨⟨g(𝐗)⟩⟩ = ⟨g⟩_L`** (`04:50–52`), in lintegral form: for every measurable `g ≥ 0`, the mean of the
design average `⟨⟨g(𝐗)⟩⟩` of the child tuples `𝐗 = b⁻¹ (𝔹_{V_z, x+Q_j})_j` is the mean of the average over the ambient
cells of `□_{L-2}` of the tuples `b⁻¹ (𝔹_{□_L, x+Q_j})_j` (this is `⟨g⟩_L`, `pgstep_integral_designLaw`). -/
theorem pgstep_lintegral_stationary (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (b : ℝ) {g : (Fin r → Mat d) → ℝ}
    (hg : Measurable g) (hg0 : ∀ U, 0 ≤ g U) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦
        g (pgstepTuple M D L (latticePt D.ambient i.1) b x T ω)) ∂M.P.toMeasure =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d D.ambient (L - 2)) fun x ↦
        ∑ T, (D.law T).toReal * g (pgstepTuple M D L 0 b x T ω)) ∂M.P.toMeasure := by
  classical
  have := neZero_of_model M
  have hnL : D.ambient ≤ L - 2 := by omega
  -- the pointwise identity of the design average
  have hpt : ∀ ω, pgstepAvg D L' L m (fun i x T ↦
      g (pgstepTuple M D L (latticePt D.ambient i.1) b x T ω)) =
      cellAvg (cellIndex d D.ambient (m - 2)) fun x ↦ ∑ T, (D.law T).toReal *
        g (pgstepTuple M D L (descentCentre D.ambient L x) b x T ω) := fun ω ↦
    (gndesc_cellAvg_descentCentre_eq (n := D.ambient) hs fun c x ↦ ∑ T, (D.law T).toReal *
      g (pgstepTuple M D L c b x T ω)).symm
  simp_rw [hpt]
  -- measurability of the integrands, for the cells of `□_l`, `L - 2 ≤ l`
  have hcell : ∀ {l : ℤ}, L - 2 ≤ l → ∀ x : cellIndex d D.ambient l,
      cube (latticePt D.ambient (x : Fin d → ℤ)) D.ambient ⊆ cube (descentCentre D.ambient L x) L := fun {l} hl x ↦
    gndesc_cube_subset_descentCentre hnL (by omega) x.2
  have hmeas : ∀ {l : ℤ}, L - 2 ≤ l → ∀ (x : cellIndex d D.ambient l) T, AEMeasurable (fun ω ↦
      g (pgstepTuple M D L (descentCentre D.ambient L x) b x T ω)) M.P.toMeasure := fun hl x T ↦
    hg.comp_aemeasurable (pgstep_aemeasurable_tuple M D b (hcell hl x) T)
  have hav : ∀ {l : ℤ}, L - 2 ≤ l →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d D.ambient l) fun x ↦ ∑ T, (D.law T).toReal *
        g (pgstepTuple M D L (descentCentre D.ambient L x) b x T ω)) ∂M.P.toMeasure =
      (Nat.card (cellIndex d D.ambient l) : ℝ≥0∞)⁻¹ * ∑ᶠ x : cellIndex d D.ambient l, ∑ T, D.law T *
        ∫⁻ ω, ENNReal.ofReal (g (pgstepTuple M D L (descentCentre D.ambient L x) b x T ω)) ∂M.P.toMeasure :=
    fun {l} hl ↦ by
    refine (gndesc_lintegral_cellAvg (finite_cellIndex d D.ambient l)
      (fun x ω ↦ ∑ T, (D.law T).toReal *
        g (pgstepTuple M D L (descentCentre D.ambient L x) b x T ω))
      (fun x ↦ Finset.aemeasurable_fun_sum _ fun T _ ↦ (hmeas hl x T).const_mul _)
      fun x ω ↦ Finset.sum_nonneg fun T _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 _)).trans ?_
    congr 1
    exact finsum_congr fun x ↦ pgstep_lintegral_sum_T M D L _ b x hg0 (hmeas hl x)
  have hR : ∀ ω, (cellAvg (cellIndex d D.ambient (L - 2)) fun x ↦ ∑ T, (D.law T).toReal *
      g (pgstepTuple M D L 0 b x T ω)) = cellAvg (cellIndex d D.ambient (L - 2)) fun x ↦
      ∑ T, (D.law T).toReal * g (pgstepTuple M D L (descentCentre D.ambient L x) b x T ω) := fun ω ↦ by
    congr 1
    funext x
    rw [gndesc_descentCentre_zero hnL x.2]
  simp_rw [hR]
  rw [hav (by omega : L - 2 ≤ m - 2), hav le_rfl]
  refine gndesc_avg_tile (d := d) (l := m - 2) hnL (by omega) (fun x ↦ ∑ T, D.law T *
    ∫⁻ ω, ENNReal.ofReal (g (pgstepTuple M D L (descentCentre D.ambient L x) b x T ω))
      ∂M.P.toMeasure) fun z hz u hu ↦ ?_
  have hcz := gndesc_descentCentre_add_lattice (d := d) (n := D.ambient) (b := L) hnL hz.1 u
  refine Finset.sum_congr rfl fun T _ ↦ congrArg (D.law T * ·) ?_
  have hsub : ∀ j, cube (latticePt D.ambient u + latticePt (D.slot j) (T j)) (D.slot j) ⊆
      cube (descentCentre D.ambient L u) L := fun j ↦
    (cube_add_cell_subset (latticePt D.ambient u) (D.slot_le j) (T j).2).trans
      (hcell le_rfl ⟨u, hu⟩)
  have := pgstep_translate_family d hd cstar γ hcstar M hM hRot (latticePt D.ambient z)
    (descentCentre D.ambient L u) L (fun j : Fin r ↦ latticePt D.ambient u + latticePt (D.slot j) (T j))
    (fun j ↦ D.slot j) hsub (G := fun Y ↦ ENNReal.ofReal (g fun j ↦ b⁻¹ • Y j))
    (ENNReal.measurable_ofReal.comp (hg.comp (Measurable.of_eval fun j ↦
      (measurable_pi_apply j).const_smul b⁻¹)))
  simp only [pgstepTuple_eq, hcz, latticePt_add, add_assoc]
  exact this

section
open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Proof

variable {d r : ℕ}

noncomputable instance pgstepFintypePairCells (n L' L m : ℤ) :
    Fintype (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :=
  @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)

/-- The indices `t = ((i, x), T)` of the design average. -/
abbrev PgIdx (D : Design d r) (L' L m : ℤ) : Type :=
  (Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1) ×
    ((j : Fin r) → cellIndex d (D.slot j) D.ambient)

/-- The weight `c_t = π(T) / #{(i, x)}`. -/
@[expose] noncomputable def pgstepWeight (D : Design d r) (L' L m : ℤ) (t : PgIdx D L' L m) : ℝ :=
  (D.law t.2).toReal /
    Fintype.card (Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1)

theorem pgstepWeight_nonneg (D : Design d r) (L' L m : ℤ) (t : PgIdx D L' L m) :
    0 ≤ pgstepWeight D L' L m t :=
  div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- `⟨⟨g⟩⟩ = ∑_t c_t g(t)`. -/
theorem pgstepAvg_eq_sum (D : Design d r) (L' L m : ℤ)
    (g : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) →
      ℝ) :
    pgstepAvg D L' L m g = ∑ t : PgIdx D L' L m, pgstepWeight D L' L m t * g t.1.1.1 t.1.2.1 t.2 := by
  unfold pgstepAvg
  rw [pairCellAvg_eq_sum, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun iy _ ↦ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun T _ ↦ by simp only [pgstepWeight]; ring

/-- The index set is nonempty, for `n_* + 2 ≤ L' ≤ L ≤ m`. -/
theorem pgstep_nonempty_cells (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    Nonempty (Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1) :=
  (Equiv.nonempty_congr (pairCellEquiv hs)).2 ⟨⟨0, recurrence_zero_mem_cellIndex d _ _⟩⟩

theorem pgstepWeight_sum (D : Design d r) {L' L m : ℤ} (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    ∑ t : PgIdx D L' L m, pgstepWeight D L' L m t = 1 := by
  have := pgstep_nonempty_cells D hs
  have hc : (Fintype.card (Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∑ T : (j : Fin r) → cellIndex d (D.slot j) D.ambient, (D.law T).toReal = 1 := by
    have h := D.law.tsum_coe
    rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum fun T _ ↦ D.law.apply_ne_top T, ENNReal.toReal_one] at h'
  simp only [pgstepWeight, Fintype.sum_prod_type, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, h1]
  field_simp

/-- The mean of a design average is the design average of the means (terms of weight `0` are not
required to be integrable). -/
theorem pgstepAvg_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (D : Design d r)
    (L' L m : ℤ) (g : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω → ℝ)
    (hg : ∀ t : PgIdx D L' L m, 0 < pgstepWeight D L' L m t → Integrable (g t.1.1.1 t.1.2.1 t.2) μ) :
    ∫ ω, pgstepAvg D L' L m (fun i x T ↦ g i x T ω) ∂μ =
      pgstepAvg D L' L m (fun i x T ↦ ∫ ω, g i x T ω ∂μ) := by
  simp only [pgstepAvg_eq_sum]
  rw [integral_finsetSum _ fun t _ ↦ ?_]
  · exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  · rcases (pgstepWeight_nonneg D L' L m t).eq_or_lt with h | h
    · simp [← h]
    · exact (hg t h).const_mul _

/-- Terms of weight `0` can be dropped from a weighted sum. -/
theorem pgstep_sum_pos (D : Design d r) (L' L m : ℤ) (F : PgIdx D L' L m → ℝ) :
    ∑ t : {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t},
      pgstepWeight D L' L m t.1 * F t.1 = ∑ t, pgstepWeight D L' L m t * F t := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun t ↦ 0 < pgstepWeight D L' L m t)]
  · exact (Finset.sum_subtype (Finset.univ.filter fun t ↦ 0 < pgstepWeight D L' L m t) (by simp)
      fun t ↦ pgstepWeight D L' L m t * F t).symm
  intro t _ h
  exact (pgstepWeight_nonneg D L' L m t).lt_of_ne fun h0 ↦ h (by simp [← h0])

end

section
open MeasureTheory ProbabilityTheory

variable {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- The object `F` of each copy: `pgcopy F ω ι = F (ω ι)`. -/
@[expose] def pgcopy {α : Type*} (F : Ω₀ → α) : (Fin N → Ω₀) → Fin N → α := fun ω ι ↦ F (ω ι)

theorem pgcopy_aemeasurable {α : Type*} [MeasurableSpace α] {F : Ω₀ → α} (hF : AEMeasurable F P) :
    AEMeasurable (pgcopy (N := N) F) (Measure.pi fun _ ↦ P) :=
  aemeasurable_pi_iff.2 fun ι ↦ hF.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ ι)

theorem pgcopy_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {A : Ω₀ → α} {B : Ω₀ → β}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (h : IndepFun A B P) :
    IndepFun (pgcopy (N := N) A) (pgcopy (N := N) B) (Measure.pi fun _ ↦ P) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (pgcopy_aemeasurable hA) (pgcopy_aemeasurable hB)]
  have e := (measurePreserving_arrowProdEquivProdArrow α β (Fin N) (fun _ ↦ P.map A)
    (fun _ ↦ P.map B)).map_eq
  rw [← Measure.pi_map_pi (fun _ ↦ hA), ← Measure.pi_map_pi (fun _ ↦ hB)] at e
  have k2 := Measure.pi_map_pi (μ := fun _ : Fin N ↦ P) (fun _ ↦ hA.prodMk hB)
  have k1 : Measure.map (fun ω ↦ (pgcopy (N := N) A ω, pgcopy (N := N) B ω)) (Measure.pi fun _ ↦ P) =
      Measure.map (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin N))
        (Measure.map (fun (ω : Fin N → Ω₀) ι ↦ (A (ω ι), B (ω ι))) (Measure.pi fun _ ↦ P)) := by
    have hm : AEMeasurable (fun (ω : Fin N → Ω₀) ι ↦ (A (ω ι), B (ω ι))) (Measure.pi fun _ ↦ P) :=
      aemeasurable_pi_iff.2 fun ι ↦ (hA.prodMk hB).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval _ ι)
    rw [AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable hm]
    rfl
  rw [k1, k2, (indepFun_iff_map_prod_eq_prod_map_map hA hB).1 h]
  exact e

theorem pgcopy_iIndep {α : Type*} [MeasurableSpace α] {F : Ω₀ → α} (hF : AEMeasurable F P) :
    iIndepFun (fun (ι : Fin N) (ω : Fin N → Ω₀) ↦ F (ω ι)) (Measure.pi fun _ ↦ P) :=
  iIndepFun_pi (X := fun _ : Fin N ↦ F) fun _ ↦ hF

theorem pgcopy_identDistrib {α : Type*} [MeasurableSpace α] {f g : Ω₀ → α}
    (h : IdentDistrib f g P P) (ι : Fin N) :
    IdentDistrib (fun ω : Fin N → Ω₀ ↦ f (ω ι)) (fun ω ↦ g (ω ι))
      (Measure.pi fun _ ↦ P) (Measure.pi fun _ ↦ P) := by
  have e := Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ P) ι
  have e' := (measurePreserving_eval (fun _ : Fin N ↦ P) ι).map_eq
  refine ⟨h.aemeasurable_fst.comp_quasiMeasurePreserving e, h.aemeasurable_snd.comp_quasiMeasurePreserving e, ?_⟩
  have h1 := AEMeasurable.map_map_of_aemeasurable (g := f) (f := Function.eval ι)
    (μ := Measure.pi fun _ : Fin N ↦ P) (by rw [e']; exact h.aemeasurable_fst) e.aemeasurable
  have h2 := AEMeasurable.map_map_of_aemeasurable (g := g) (f := Function.eval ι)
    (μ := Measure.pi fun _ : Fin N ↦ P) (by rw [e']; exact h.aemeasurable_snd) e.aemeasurable
  rw [e'] at h1 h2
  exact h1.symm.trans (h.map_eq.trans h2)

theorem pgcopy_integral {F : Ω₀ → ℝ} (hF : AEStronglyMeasurable F P) (ι : Fin N) :
    ∫ ω, F (ω ι) ∂(Measure.pi fun _ : Fin N ↦ P) = ∫ x, F x ∂P := by
  have e' := (measurePreserving_eval (fun _ : Fin N ↦ P) ι).map_eq
  calc _ = ∫ x, F x ∂(Measure.map (Function.eval ι) (Measure.pi fun _ : Fin N ↦ P)) :=
        (integral_map (measurePreserving_eval (fun _ : Fin N ↦ P) ι).aemeasurable
          (e'.symm ▸ hF)).symm
    _ = _ := by rw [e']

theorem pgcopy_integrable {F : Ω₀ → ℝ} (hF : AEStronglyMeasurable F P) (ι : Fin N) :
    Integrable (fun ω : Fin N → Ω₀ ↦ F (ω ι)) (Measure.pi fun _ ↦ P) ↔ Integrable F P :=
  (measurePreserving_eval (fun _ : Fin N ↦ P) ι).integrable_comp (g := F) hF

theorem pgcopy_covTensor {d : ℕ} {F : Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hm : ∀ a b : Fin d, AEMeasurable (fun x ↦ F x a b) P) (ι : Fin N) (a b c e : Fin d) :
    MatrixChaos.covTensor (Measure.pi fun _ : Fin N ↦ P) (fun ω ↦ F (ω ι)) a b c e =
      MatrixChaos.covTensor P F a b c e := by
  exact pgcopy_integral ((hm a b).mul (hm c e)).aestronglyMeasurable ι


/-- Two copies: `Measure.pi` on `Fin 2 → Ω₀` is `P.prod P` (`N = 2` of `04:12`). -/
theorem pgstep_pi_two_integral (G : (Fin 2 → Ω₀) → ℝ) :
    ∫ ω, G ω ∂(Measure.pi fun _ : Fin 2 ↦ P) = ∫ z : Ω₀ × Ω₀, G ![z.1, z.2] ∂(P.prod P) := by
  rw [← (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ P)).integral_comp' (fun z : Ω₀ × Ω₀ ↦ G ![z.1, z.2])]
  congr 1
  funext ω
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The same with the two copies exchanged (`Measure.prod_swap`), for the copy `ι = 1`. -/
theorem pgstep_pi_two_integral_swap (G : (Fin 2 → Ω₀) → ℝ) :
    ∫ ω, G ω ∂(Measure.pi fun _ : Fin 2 ↦ P) = ∫ z : Ω₀ × Ω₀, G ![z.2, z.1] ∂(P.prod P) := by
  rw [pgstep_pi_two_integral, ← integral_prod_swap (fun z : Ω₀ × Ω₀ ↦ G ![z.1, z.2])]
  rfl

end

end IntermittentField
