module

public import IntermittentField.Propagation.Step.Sizes
public import IntermittentField.Block.Objects.Basic
import IntermittentField.Block.Factors.Indep
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Propagation.Step.Stationary
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Frozen.neZero_of_model

/-! # (Lemma 7.2) the design average `⟨⟨·⟩⟩`: calculus, measurability, several copies

`04:33–35`, `04:48–60`. Algebra of `pgstepAvg` (monotone, linear, a.e. measurable in the shells) and the reduction of
the `N = 2` copies of the shells to one copy each:
* `pgstepAvg_mono`, `pgstepAvg_nonneg`, `pgstepAvg_comb`, `pgstep_aemeasurable_avg`;
* `pgstepW` (`𝐖 = 𝐗·(Id + 𝐓_z)`, `04:41`) and `pgstep_size_W`: `⟨⟨|𝐖|_F²⟩⟩ ≤ K b⁻² c_T d² ∑_j M_L(n_j)`, by
  (e.prop.marginal), the independence of `𝐓_z` from the cube matrices below (`bkfac_indep`) and
  `E|Id + 𝐓_z|_op² ≤ c_T` (`gndesc_lintegral_mul_indep`);
* `pgstep_copies_le`: for two copies `ω = (ω¹, ω²)` of the shells (the product measure), a bound on
  `⟨⟨a₁(ω¹) + a₂(ω²)⟩⟩` is the sum of the one-copy bounds, for an arbitrary integrand `a_ι` of the copy `ι`
  (no symmetry between the copies is used, and no measurability).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
  AnomalousScaling.Proof
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d r : ℕ}

theorem pgstepAvg_mono (D : Design d r) {L' L m : ℤ} {g h : (Fin d → ℤ) × (Fin d → ℤ) →
    (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ}
    (hgh : ∀ i x T, g i x T ≤ h i x T) : pgstepAvg D L' L m g ≤ pgstepAvg D L' L m h :=
  recurrence_pairCellAvg_mono fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_left (hgh _ _ _) ENNReal.toReal_nonneg

theorem pgstepAvg_nonneg (D : Design d r) {L' L m : ℤ} {g : (Fin d → ℤ) × (Fin d → ℤ) →
    (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ}
    (hg : ∀ i x T, 0 ≤ g i x T) : 0 ≤ pgstepAvg D L' L m g := by
  have h0 : pgstepAvg D L' L m (fun _ _ _ ↦ 0) = 0 := by simp [pgstepAvg, pairCellAvg]
  exact h0 ▸ pgstepAvg_mono D hg

/-- `⟨⟨a g₁ + b g₂ + c g₃⟩⟩ = a ⟨⟨g₁⟩⟩ + b ⟨⟨g₂⟩⟩ + c ⟨⟨g₃⟩⟩`. -/
theorem pgstepAvg_comb (D : Design d r) {L' L m : ℤ} (a b c : ℝ) (g₁ g₂ g₃ : (Fin d → ℤ) × (Fin d → ℤ) →
    (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ) :
    pgstepAvg D L' L m (fun i x T ↦ a * g₁ i x T + b * g₂ i x T + c * g₃ i x T) =
      a * pgstepAvg D L' L m g₁ + b * pgstepAvg D L' L m g₂ + c * pgstepAvg D L' L m g₃ := by
  classical
  have := finite_pairCellSigma d D.ambient L' L m
  let := Fintype.ofFinite (Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1)
  simp only [pgstepAvg, pairCellAvg_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add,
    mul_div_assoc', ← add_div]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  ring

/-- The design average of a.e. measurable integrands is a.e. measurable in the shells. -/
theorem pgstep_aemeasurable_avg (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    {g : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) →
      (ℤ → ShellField d) → ℝ}
    (hg : ∀ (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) T,
      AEMeasurable (g i.1 x T) M.P.toMeasure) :
    AEMeasurable (fun ω ↦ pgstepAvg D L' L m fun i x T ↦ g i x T ω) M.P.toMeasure :=
  gndesc_aemeasurable_pairCellAvg (F := fun i x ω ↦ ∑ T, (D.law T).toReal * g i.1 x T ω) fun i x ↦
    Finset.aemeasurable_fun_sum _ fun T _ ↦ (hg i x T).const_mul _

/-- Two copies of the shells: the mean of `F(ω¹) + G(ω²)` under the product measure is at most
`∫ F + ∫ G`, for arbitrary `F`, `G` (no measurability). -/
theorem pgstep_lintegral_prod_add_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite μ]
    [SFinite ν] (F : Ω₁ → ℝ≥0∞) (G : Ω₂ → ℝ≥0∞) :
    ∫⁻ z, (F z.1 + G z.2) ∂μ.prod ν ≤ ∫⁻ x, F x ∂μ + ∫⁻ y, G y ∂ν := by
  refine (lintegral_prod_le (fun z ↦ F z.1 + G z.2)).trans_eq ?_
  have h1 : ∀ x, ∫⁻ y, (F x + G y) ∂ν = F x + ∫⁻ y, G y ∂ν := fun x ↦ by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  simp_rw [h1]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Lemma 7.2, several copies** (`04:33`): for `N = 2` independent copies of the shells, the mean of
`⟨⟨a₁(ω¹) + a₂(ω²)⟩⟩` is at most the sum of the one-copy means, for any nonnegative integrands `a_ι` of the copies
`ι = 1, 2` (the tuple `Q⃗` is common to both, so the design average is the same). -/
theorem pgstep_copies_le (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    {a₁ a₂ : (ℤ → ShellField d) → (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ}
    (h₁ : ∀ ω i x T, 0 ≤ a₁ ω i x T) (h₂ : ∀ ω i x T, 0 ≤ a₂ ω i x T) :
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ a₁ ω.1 i x T + a₂ ω.2 i x T)
        ∂M.P.toMeasure.prod M.P.toMeasure ≤
      ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m (a₁ ω)) ∂M.P.toMeasure +
        ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m (a₂ ω)) ∂M.P.toMeasure := by
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_))
    (pgstep_lintegral_prod_add_le M.P.toMeasure M.P.toMeasure
      (fun ω ↦ ENNReal.ofReal (pgstepAvg D L' L m (a₁ ω)))
      (fun ω ↦ ENNReal.ofReal (pgstepAvg D L' L m (a₂ ω))))
  have := pgstepAvg_comb D (L' := L') (L := L) (m := m) 1 1 0 (a₁ ω.1) (a₂ ω.2) fun _ _ _ ↦ 0
  simp only [one_mul, zero_mul, add_zero] at this
  rw [this, ENNReal.ofReal_add (pgstepAvg_nonneg D (h₁ _)) (pgstepAvg_nonneg D (h₂ _))]

/-- The tuple `𝐖 = 𝐗·(Id + 𝐓_z)` (`04:41`), with `𝐗` normalized by `b`. -/
@[expose] noncomputable def pgstepW (M : ABKModel d) (D : Design d r) (m L : ℤ) (b : ℝ)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) : Fin r → Mat d :=
  fun j ↦ pgstepTuple M D L (latticePt D.ambient i.1) b x T ω j *
    (1 + bkobjT M m L (latticePt D.ambient i.1) ω)

/-- The integrand of `|𝐖|²` at the cell `y` of scale `n` of the pair `i`. -/
@[expose] noncomputable def pgstepWcell (M : ABKModel d) (m L n : ℤ) (i : (Fin d → ℤ) × (Fin d → ℤ))
    (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  matInner (cubeMatrix M.nu_pos L (latticePt n i.1) (cube (latticePt n y) n) ω *
      (1 + bkobjT M m L (latticePt n i.1) ω))
    (cubeMatrix M.nu_pos L (latticePt n i.1) (cube (latticePt n y) n) ω *
      (1 + bkobjT M m L (latticePt n i.1) ω))

theorem pgstep_tuple_W (M : ABKModel d) (D : Design d r) (m L : ℤ) (b : ℝ)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) (j : Fin r) :
    matInner (pgstepW M D m L b i x T ω j) (pgstepW M D m L b i x T ω j) =
    b⁻¹ ^ 2 * pgstepWcell M m L (D.slot j)
      (dcScale (D.slot j) D.ambient i.1, dcScale (D.slot j) D.ambient i.2)
      (dcScale (D.slot j) D.ambient x + (T j : Fin d → ℤ)) ω := by
  have := neZero_of_model M
  simp only [pgstepW, pgstepWcell, pgstepTuple_apply, latticePt_dcScale (D.slot_le j),
    smul_mul_assoc, pgstep_matInner_smul]

private theorem pgstep_Wcell_aemeasurable (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    AEMeasurable (pgstepWcell M m L n i.1 y) M.P.toMeasure := by
  have := neZero_of_model M
  obtain ⟨s1, -, -⟩ := pgstep_pair_cell_sub hs i y
  exact gndesc_continuous_matInner_self.measurable.comp_aemeasurable
    (gndesc_aemeasurable_mul (gndesc_aemeasurable_cubeMatrix M L _
      (cube_isDomain _ _).1.measurableSet s1)
      ((gndesc_aemeasurable_add_sub (μ := M.P.toMeasure) (U := fun _ ↦ (1 : Mat d))
        aemeasurable_const (bkobj_measurable_T M m L _).aemeasurable).1))

private theorem pgstep_measurable_one_add : Measurable fun T : Mat d ↦ (1 : Mat d) + T :=
  Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
    simp only [Matrix.add_apply]
    exact measurable_const.add ((measurable_pi_apply b).comp (measurable_pi_apply a))

/-- A pair of scale `n ≥ n♭` is a pair of scale `n♭` with the same centres. -/
private theorem pgstep_pair_down {nflat n L' L m : ℤ} (hn : nflat ≤ n)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    ∃ i' ∈ pairIndex d nflat L' L m, latticePt nflat i'.1 = latticePt n i.1.1 :=
  ⟨_, (dcPairEquiv hn hs.1 hs.2.1 i).2, latticePt_dcScale hn _⟩

/-- The cell `y` of the pair `i`: `E |𝔹_{V_z,Q_y}(Id + 𝐓_z)|² ≤ E|𝔹_{V_z,Q_y}|² · c_T`. -/
private theorem pgstep_Wcell_le [NeZero d] (M : ABKModel d) {nflat n L' L m : ℤ} (hn : nflat ≤ n)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hI : ∀ i ∈ pairIndex d nflat L' L m, IndepFun (bkobjT M m L (latticePt nflat i.1))
      (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
        cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.1) (L - 2)}) ↦
        cubeMatrix M.nu_pos L (latticePt nflat i.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
        M.P.toMeasure) {cT : ℝ}
    (hT : ∀ i ∈ pairIndex d nflat L' L m,
      ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (1 + bkobjT M m L (latticePt nflat i.1) ω) ^ 2)
        ∂M.P.toMeasure ≤ ENNReal.ofReal cT)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    ∫⁻ ω, ENNReal.ofReal (pgstepWcell M m L n i.1 y ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal cT * ∫⁻ ω, ENNReal.ofReal (matInner
        (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure := by
  obtain ⟨i', hi', hz⟩ := pgstep_pair_down hn hs i
  have key : ∀ z, latticePt nflat i'.1 = z → IndepFun (bkobjT M m L z)
      (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
        cube (latticePt c.1 c.2) c.1 ⊆ cube z (L - 2)}) ↦
        cubeMatrix M.nu_pos L z (cube (latticePt c.1.1 c.1.2) c.1.1) ω) M.P.toMeasure := by
    rintro z rfl
    exact hI i' hi'
  have hind := key _ hz
  have hT' : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (1 + bkobjT M m L (latticePt n i.1.1) ω) ^ 2)
      ∂M.P.toMeasure ≤ ENNReal.ofReal cT := by
    have := hT i' hi'
    rwa [hz] at this
  let c0 : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
      cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt n i.1.1) (L - 2)} :=
    ⟨(n, (y : Fin d → ℤ)), hn, gndesc_cube_subset_cell (by omega) (gndesc_pair_sub_mem hs i y)⟩
  obtain ⟨s1, -, -⟩ := pgstep_pair_cell_sub hs i y
  have hB := gndesc_aemeasurable_cubeMatrix M L _ (cube_isDomain _ _).1.measurableSet s1
  have h1 := gndesc_lintegral_mul_indep (μ := M.P.toMeasure)
    (Tf := fun ω ↦ 1 + bkobjT M m L (latticePt n i.1.1) ω)
    (pgstep_measurable_one_add.comp (bkobj_measurable_T M m L _))
    (ψ := fun F ↦ F c0) (measurable_pi_apply c0) (Φ := fun ω c ↦ cubeMatrix M.nu_pos L
      (latticePt n i.1.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω) (by exact hB) (by exact hind.comp pgstep_measurable_one_add measurable_id)
  exact h1.trans ((mul_le_mul' le_rfl hT').trans_eq (mul_comm _ _))

/-- The pair-cell average of `|𝔹_{V_z,Q_y}(Id + 𝐓_z)|²` at the scale `n`: at most `c_T d² 𝒮_2(L; n)`. -/
private theorem pgstep_Wcell_pair [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) {nflat n L' L m : ℤ} (hn : nflat ≤ n)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hI : ∀ i ∈ pairIndex d nflat L' L m, IndepFun (bkobjT M m L (latticePt nflat i.1))
      (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
        cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.1) (L - 2)}) ↦
        cubeMatrix M.nu_pos L (latticePt nflat i.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
        M.P.toMeasure) {cT : ℝ}
    (hT : ∀ i ∈ pairIndex d nflat L' L m,
      ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (1 + bkobjT M m L (latticePt nflat i.1) ω) ^ 2)
        ∂M.P.toMeasure ≤ ENNReal.ofReal cT)
    (e' : Vec d) (he' : vecNorm e' = 1) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
      pgstepWcell M m L n i.1 y ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal (cT * (d : ℝ) ^ 2) * structureFn M e' 2 L n (by omega) := by
  classical
  have hcell : ∀ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1), AEMeasurable (fun ω ↦
      matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)) M.P.toMeasure :=
    fun i y ↦ gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix M L _ (cube_isDomain _ _).1.measurableSet
        (pgstep_pair_cell_sub hs i y).1)
  have h2 := gndesc_lintegral_pairCellAvg (μ := M.P.toMeasure) (fun (i : pairIndex d n L' L m)
    (y : pairCells d n L' i.1) ω ↦ matInner
      (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)
      (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)) hcell
    fun _ _ _ ↦ gndesc_matInner_self_nonneg _
  rw [gndesc_lintegral_pairCellAvg _ (fun i y ↦ pgstep_Wcell_aemeasurable M hs i y)
    fun i y ω ↦ gndesc_matInner_self_nonneg _]
  have hfin := finite_pairCellSigma d n L' L m
  let _ := Fintype.ofFinite (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  calc _ ≤ (Nat.card (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) : ℝ≥0∞)⁻¹ *
        ∑ᶠ iy : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1), ENNReal.ofReal cT *
          ∫⁻ ω, ENNReal.ofReal (matInner
            (cubeMatrix M.nu_pos L (latticePt n iy.1.1.1) (cube (latticePt n iy.2) n) ω)
            (cubeMatrix M.nu_pos L (latticePt n iy.1.1.1) (cube (latticePt n iy.2) n) ω))
            ∂M.P.toMeasure := by
        simp only [finsum_eq_sum_of_fintype]
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun iy _ ↦
          pgstep_Wcell_le M hn hs hI hT iy.1 iy.2)
    _ = ENNReal.ofReal cT * ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m)
          fun i y ↦ matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)
            (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure := by
        rw [h2]
        simp only [finsum_eq_sum_of_fintype, ← Finset.mul_sum]
        exact mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal cT * (ENNReal.ofReal ((d : ℝ) ^ 2) * structureFn M e' 2 L n (by omega)) :=
        mul_le_mul' le_rfl (pgstep_pair_second_child hd hcstar M hM hR hs e' he')
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul' (sq_nonneg _)]

/-- **Lemma 7.2, `𝐖`** (`04:58`): `⟨⟨|𝐖|_F²⟩⟩ ≤ K b⁻² c_T d² ∑_j M_L(n_j)`, for `b ≥ 3/4`, given the independence of
`𝐓_z` from the cube matrices below (`bkfac_indep`) and `E|Id + 𝐓_z|_op² ≤ c_T`. -/
theorem pgstep_size_W [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (D : Design d r)
    {K : ℝ} (hK : D.HasMarginalConstant K) {nflat L' L m : ℤ} (hnf : ∀ j, nflat ≤ D.slot j)
    (hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ha : D.ambient + 2 ≤ L')
    (hI : ∀ i ∈ pairIndex d nflat L' L m, IndepFun (bkobjT M m L (latticePt nflat i.1))
      (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
        cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.1) (L - 2)}) ↦
        cubeMatrix M.nu_pos L (latticePt nflat i.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
        M.P.toMeasure) {cT : ℝ}
    (hT : ∀ i ∈ pairIndex d nflat L' L m,
      ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (1 + bkobjT M m L (latticePt nflat i.1) ω) ^ 2)
        ∂M.P.toMeasure ≤ ENNReal.ofReal cT)
    (e' : Vec d) (he' : vecNorm e' = 1) {b : ℝ} (hb : 3 / 4 ≤ b) :
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepW M D m L b i x T ω j) (pgstepW M D m L b i x T ω j)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (K * (b⁻¹ ^ 2 * (cT * (d : ℝ) ^ 2))) *
        ∑ j, structureFn M e' 2 L (D.slot j) (by have := hs j; omega) := by
  have hb0 : 0 < b := by linarith
  simp only [pgstep_tuple_W]
  exact pgstep_transfer_scaled M D hK hs ha (fun j i y ω ↦ pgstepWcell M m L (D.slot j) i y ω)
    (fun j i y ω ↦ gndesc_matInner_self_nonneg _)
    (fun j i y ↦ pgstep_Wcell_aemeasurable M (hs j) i y) hb0 fun j ↦
    pgstep_Wcell_pair hd hcstar M hM hR (hnf j) (hs j) hI hT e' he'


theorem pgstep_opSq_le [NeZero d] (M : ABKModel d) {T : (ℤ → ShellField d) → Mat d}
    {C : ℝ} (hC : 0 ≤ C)
    (h4 : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (T ω) ^ 4) ∂M.P.toMeasure ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (1 + T ω) ^ 2) ∂M.P.toMeasure ≤ ENNReal.ofReal (3 + C) := by
  have hpt : ∀ ω, ENNReal.ofReal (matrixOperatorNorm (1 + T ω) ^ 2) ≤
      ENNReal.ofReal 3 + ENNReal.ofReal (matrixOperatorNorm (T ω) ^ 4) := fun ω ↦ by
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (1 + T ω) (T ω)
    rw [add_sub_cancel_right, matrixOperatorNorm_one] at h1
    have h0 := matrixOperatorNorm_nonneg (1 + T ω)
    have ho := matrixOperatorNorm_nonneg (T ω)
    nlinarith [sq_nonneg (matrixOperatorNorm (T ω) - 1), sq_nonneg (matrixOperatorNorm (T ω) ^ 2 - 1)]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal 3 + ENNReal.ofReal (matrixOperatorNorm (T ω) ^ 4)) ∂M.P.toMeasure :=
        lintegral_mono hpt
    _ = ENNReal.ofReal 3 + ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (T ω) ^ 4) ∂M.P.toMeasure := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal 3 + ENNReal.ofReal C := by gcongr
    _ = _ := (ENNReal.ofReal_add (by norm_num) hC).symm

end IntermittentField
