module

public import IntermittentField.Propagation.Step.Stationary
public import IntermittentField.Frozen.Defs.designLaw
public import IntermittentField.Frozen.Defs.designPairLaw
public import IntermittentField.Propagation.Step.OneStep
import IntermittentField.Propagation.Step.Step3
import IntermittentField.Propagation.Step.Sizes
import IntermittentField.Propagation.Step.StatHyp
import IntermittentField.Genealogy.Descent.Stat
import IntermittentField.Common.DesignTuple
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Stationary
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Frozen.neZero_of_model

/-! # The one-step estimate, final assembly: the `N`-copy stationarity and the design laws

Proposition 4.5 (`04:105`–`04:141`), `04:50`–`04:52`. The pieces of `pgstep_one_step` that identify the weighted sums
of `pgstep_assemble` with `⟨f⟩_s` (`N ∈ {1, 2}` copies, `Measure.pi`):

* `pgstep_stat_copies`: the signed `N`-copy form of `⟨⟨G(𝐗)⟩⟩ = ⟨G⟩_L` (`pgstep_lintegral_stationary` is
  one copy and `ℝ≥0∞`-valued): mean of the design average over the pairs = mean of the average over `□_{L-2}`.
* `pgstep_avg_const`: `⟨⟨G(𝐙)⟩⟩ = ⟨G⟩_m` pointwise (`𝐙` does not depend on the pair).
* `pgstep_law_one`, `pgstep_law_two`: `∫ f d designLaw` and `∫ f d designPairLaw` as the mean of the
  average over `□_{s-2}` of `f(pgcopy …)` on `Measure.pi`.
* `pgstep_real_of_ennreal`: the real form of an `ℝ≥0∞` bound with finite structure functions.

**The one-step assembly for a.e. measurable cube matrices.** `04:105`–`04:141`. `pgstep_assemble_ae` is
`pgstep_assemble` for `X, U, R^d` only a.e. measurable (the cube matrices are measurable only in the `sigmaLE`
σ-algebra): it is `pgstep_assemble` for measurable modifications `.mk`, transported with `IndepFun.congr`,
`Integrable.congr` and `integral_congr_ae`.
`pgstep_zero_apply` and `pgsemiL_zero_r`: for `r = 0` the space is a point, `f` is constant and `𝓛f = 0`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Proof
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

private theorem pgstep_ofReal_cellAvg {S : Set (Fin d → ℤ)} (hS : S.Finite) {F : S → ℝ} (hF : ∀ y, 0 ≤ F y) :
    ENNReal.ofReal (cellAvg S F) = (Nat.card S : ℝ≥0∞)⁻¹ * ∑ᶠ y : S, ENNReal.ofReal (F y) := by
  have h := gndesc_lintegral_cellAvg (μ := Measure.dirac ()) hS (fun y _ ↦ F y)
    (fun y ↦ aemeasurable_const) (fun y _ ↦ hF y)
  simpa using h

private theorem pgstep_cellAvg_add_const {S : Set (Fin d → ℤ)} (hS : S.Finite) (hne : S.Nonempty) (F : S → ℝ)
    (C : ℝ) : cellAvg S (fun y ↦ F y + C) = cellAvg S F + C := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  have : (Nat.card S : ℝ) ≠ 0 := by
    have : Nonempty S := hne.to_subtype
    exact_mod_cast Nat.card_pos.ne'
  simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card] at this ⊢
  field_simp

/-- The tiling identity for a bounded real function. -/
private theorem pgstep_tile_real {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) (e : (Fin d → ℤ) → ℝ) {C : ℝ}
    (hC : ∀ y, |e y| ≤ C)
    (he : ∀ z ∈ subcubeIndex d n k l, ∀ r ∈ cellIndex d n k, e (z + r) = e r) :
    cellAvg (cellIndex d n l) (fun y ↦ e y) = cellAvg (cellIndex d n k) (fun y ↦ e y) := by
  have hf : ∀ k, (cellIndex d n k).Finite := fun k ↦ finite_cellIndex d n k
  have hpos : ∀ y, 0 ≤ e y + C := fun y ↦ by linarith [(abs_le.1 (hC y)).1]
  have h := gndesc_avg_tile hnk hkl (fun y ↦ ENNReal.ofReal (e y + C)) (fun z hz r hr ↦ by rw [he z hz r hr])
  have hne : ∀ k, (cellIndex d n k).Nonempty := fun k ↦ ⟨0, Proof.recurrence_zero_mem_cellIndex d n k⟩
  have hl := pgstep_ofReal_cellAvg (hf l) (F := fun y ↦ e y + C) fun y ↦ hpos y
  have hk := pgstep_ofReal_cellAvg (hf k) (F := fun y ↦ e y + C) fun y ↦ hpos y
  have h2 : ENNReal.ofReal (cellAvg (cellIndex d n l) fun y ↦ e y + C) =
      ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ e y + C) := by rw [hl, hk, h]
  have hnn : ∀ k, 0 ≤ cellAvg (cellIndex d n k) fun y ↦ e y + C := fun k ↦ by
    have := (hf k).to_subtype
    have := Fintype.ofFinite (cellIndex d n k)
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ hpos y) (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_eq_ofReal_iff (hnn l) (hnn k), pgstep_cellAvg_add_const (hf l) (hne l),
    pgstep_cellAvg_add_const (hf k) (hne k)] at h2
  linarith

/-- Translation of the child tuples, `N` copies: the mean of a bounded function of the copies of the tuple of the
cells of `z + u` in `z + c₀ + □_s` is that of the tuple of the cells of `u` in `c₀ + □_s`. -/
private theorem pgstep_copies_translate (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (D : Design d r) {s : ℤ}
    (b : ℝ) (z u : Fin d → ℤ) (c₀ : Vec d) (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient)
    (hsub : ∀ j, cube (latticePt D.ambient u + latticePt (D.slot j) (T j : Fin d → ℤ)) (D.slot j) ⊆ cube c₀ s)
    {G : (Fin N → Fin r → Mat d) → ℝ} (hG : Measurable G) :
    ∫ ω, G (pgcopy (pgstepTuple M D s (latticePt D.ambient z + c₀) b (z + u) T) ω)
        ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) =
      ∫ ω, G (pgcopy (pgstepTuple M D s c₀ b u T) ω) ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) := by
  have := neZero_of_model M
  have hid := gndesc_identDistrib_translate d hd cstar γ hcstar M hM hRot (latticePt D.ambient z)
  have hΨ : Measurable fun F : CubePair d → Mat d ↦ fun j : Fin r ↦ b⁻¹ • F
      ⟨((c₀, s), (latticePt D.ambient u + latticePt (D.slot j) (T j : Fin d → ℤ), D.slot j)), hsub j⟩ :=
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply _).const_smul b⁻¹
  have hid' := hid.comp hΨ
  refine pgstep_copies_integral_eq (μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure)
    (ωc := fun ι (ω : Fin N → ℤ → ShellField d) ↦ ω ι) (fun ι ↦ measurable_pi_apply ι)
    (fun ι ↦ (measurePreserving_eval (fun _ : Fin N ↦ M.P.toMeasure) ι).map_eq)
    (pgcopy_iIndep (F := id) measurable_id.aemeasurable) ?_ hG
  convert hid' using 2 with ω
  · funext ω j
    simp only [pgstepTuple, Function.comp_apply]
    rw [latticePt_add, add_assoc]
  · rfl

/-- **`⟨⟨g(𝐗)⟩⟩ = ⟨g⟩_L` for `N` copies, signed** (`04:50–52`): for a bounded measurable `G` of the `N`
copies, the mean of the design average of `G` at the child tuples `𝐗` is the mean of the average over the
ambient cells of `□_{L-2}` of `G` at the tuples of `□_L`. -/
theorem pgstep_stat_copies (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (D : Design d r)
    {L' L m : ℤ} (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (b : ℝ)
    {G : (Fin N → Fin r → Mat d) → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ V, |G V| ≤ C) :
    ∫ ω, pgstepAvg D L' L m (fun i x T ↦ G (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) b x T) ω))
        ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) =
      ∫ ω, cellAvg (cellIndex d D.ambient (L - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        G (pgcopy (pgstepTuple M D L 0 b x T) ω)) ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) := by
  classical
  have := neZero_of_model M
  set μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure with hμ
  have hnL : D.ambient ≤ L - 2 := by omega
  have hcell : ∀ {l : ℤ}, L - 2 ≤ l → ∀ x : cellIndex d D.ambient l,
      cube (latticePt D.ambient (x : Fin d → ℤ)) D.ambient ⊆ cube (descentCentre D.ambient L x) L :=
    fun {l} hl x ↦ gndesc_cube_subset_descentCentre hnL (by omega) x.2
  have hint : ∀ {c : Vec d} {x : Fin d → ℤ} {T}, cube (latticePt D.ambient x) D.ambient ⊆ cube c L →
      Integrable (fun ω ↦ G (pgcopy (pgstepTuple M D L c b x T) ω)) μ := fun hx ↦
    Integrable.of_bound (hG.comp_aemeasurable (pgcopy_aemeasurable (pgstep_aemeasurable_tuple M D b hx _))).aestronglyMeasurable
      C (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC _)
  let e : Vec d → (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ :=
    fun c x T ↦ ∫ ω, G (pgcopy (pgstepTuple M D L c b x T) ω) ∂μ
  have hLHS := pgstepAvg_integral D L' L m (μ := μ)
    (fun i x T ω ↦ G (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) b x T) ω)) fun t _ ↦
      hint (pgstep_pair_cell_sub hs t.1.1 t.1.2).1
  have hB := gndesc_cellAvg_descentCentre_eq (n := D.ambient) hs
    (fun c y ↦ ∑ T, (D.law T).toReal * e c y T)
  have hw : ∀ T : (j : Fin r) → cellIndex d (D.slot j) D.ambient, 0 ≤ (D.law T).toReal := fun T ↦ ENNReal.toReal_nonneg
  have heC : ∀ c x T, |e c x T| ≤ C := fun c x T ↦ by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := C)
      (f := fun ω ↦ G (pgcopy (pgstepTuple M D L c b x T) ω)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hC _)
    simpa using this
  have hbd : ∀ c x, |∑ T, (D.law T).toReal * e c x T| ≤ (∑ T, (D.law T).toReal) * C := fun c x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hw T)]
    exact mul_le_mul_of_nonneg_left (heC c x T) (hw T)
  have hmain : (cellAvg (cellIndex d D.ambient (m - 2)) fun y ↦ ∑ T, (D.law T).toReal *
      e (descentCentre D.ambient L y) y T) = cellAvg (cellIndex d D.ambient (L - 2)) fun y ↦ ∑ T, (D.law T).toReal *
      e 0 y T := by
    have htile := pgstep_tile_real (n := D.ambient) hnL (by omega : L - 2 ≤ m - 2)
      (fun y ↦ ∑ T, (D.law T).toReal * e (descentCentre D.ambient L y) y T) (fun y ↦ hbd _ _)
      (fun z hz u hu ↦ by
        have hcz := gndesc_descentCentre_add_lattice (d := d) (n := D.ambient) (b := L) hnL hz.1 u
        simp only [hcz]
        refine Finset.sum_congr rfl fun T _ ↦ congrArg ((D.law T).toReal * ·) ?_
        exact pgstep_copies_translate d hd cstar γ hcstar M hM hRot D b z u _ T
          (fun j ↦ (cube_add_cell_subset (latticePt D.ambient u) (D.slot_le j) (T j).2).trans
            (hcell (le_refl _) ⟨u, hu⟩)) hG)
    refine htile.trans ?_
    congr 1
    funext y
    rw [gndesc_descentCentre_zero hnL y.2]
  have hRHS : ∫ ω, cellAvg (cellIndex d D.ambient (L - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        G (pgcopy (pgstepTuple M D L 0 b x T) ω)) ∂μ =
      cellAvg (cellIndex d D.ambient (L - 2)) fun y ↦ ∑ T, (D.law T).toReal * e 0 y T := by
    have : Finite (cellIndex d D.ambient (L - 2)) := (finite_cellIndex d _ _).to_subtype
    have hi : ∀ (y : cellIndex d D.ambient (L - 2)) T,
        Integrable (fun ω ↦ G (pgcopy (pgstepTuple M D L 0 b y T) ω)) μ := fun y T ↦
      hint (by simpa [gndesc_descentCentre_zero hnL y.2] using hcell (le_refl _) y)
    rw [recurrence_integral_cellAvg fun y ↦ integrable_finsetSum _ fun T _ ↦ (hi y T).const_mul _]
    congr 1
    funext y
    rw [integral_finsetSum _ fun T _ ↦ (hi y T).const_mul _]
    exact Finset.sum_congr rfl fun T _ ↦ integral_const_mul _ _
  rw [hLHS, hRHS, ← hmain]
  exact hB.symm

/-- `⟨⟨g(𝐙)⟩⟩ = ⟨g⟩_m`, pointwise: the tuple `𝐙` of the cells of `□_m` does not depend on the pair. -/
theorem pgstep_avg_const (D : Design d r) {L' L m : ℤ} (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (g : (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ) :
    pgstepAvg D L' L m (fun _ x T ↦ g x T) =
      cellAvg (cellIndex d D.ambient (m - 2)) (fun x ↦ ∑ T, (D.law T).toReal * g x T) :=
  (gndesc_cellAvg_descentCentre_eq (n := D.ambient) hs (fun _ y ↦ ∑ T, (D.law T).toReal * g y T)).symm

/-- The mixture of the laws of `Ψ x t` over `x` (uniform) and `t ∼ w`: its integral is the average. -/
private theorem pgstep_integral_mixture {S : Set (Fin d → ℤ)} [Fintype S] {Tt α Ω₂ : Type*} [Fintype Tt]
    [MeasurableSpace α] [MeasurableSpace Ω₂] (μ : Measure Ω₂) [IsProbabilityMeasure μ] (w : PMF Tt)
    (Ψ : S → Tt → Ω₂ → α) (hΨ : ∀ x t, Measurable (Ψ x t)) {g : α → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ a, |g a| ≤ C) :
    ∫ a, g a ∂((Nat.card S : ℝ≥0∞)⁻¹ • ∑ x, ∑ t, w t • μ.map (Ψ x t)) =
      ∫ ω, cellAvg S (fun x ↦ ∑ t, (w t).toReal * g (Ψ x t ω)) ∂μ := by
  have hint : ∀ x t, Integrable (fun ω ↦ g (Ψ x t ω)) μ := fun x t ↦
    Integrable.of_bound (hg.comp (hΨ x t)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC _)
  have hR : ∀ x t, Integrable g (w t • μ.map (Ψ x t)) := fun x t ↦
    (Integrable.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs]; exact hC _)).smul_measure (w.apply_ne_top t)
  simp only [cellAvg, finsum_eq_sum_of_fintype, div_eq_inv_mul]
  rw [integral_const_mul, integral_smul_measure, integral_finsetSum_measure fun x _ ↦
      (integrable_finsetSum_measure).2 fun t _ ↦ hR x t,
    integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun t _ ↦ (hint x t).const_mul _,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun t _ ↦ (hint x t).const_mul _, integral_finsetSum_measure fun t _ ↦ hR x t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, integral_smul_measure, integral_map (hΨ x t).aemeasurable
    hg.aestronglyMeasurable, smul_eq_mul]

/-- `⟨f⟩_s` for one copy (`N = 1`): the integral against `designLaw` as an integral over the shells. -/
theorem pgstep_law_one (M : ABKModel d) (D : Design d r) (s : ℤ) (hs : D.ambient + 2 ≤ s)
    {f : (Fin 1 → Fin r → Mat d) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    ∫ U, f (fun _ ↦ U) ∂designLaw M D s hs =
      ∫ ω, cellAvg (cellIndex d D.ambient (s - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        f (pgcopy (pgstepTuple M D s 0 (meanFactor M s) x T) ω)) ∂(Measure.pi fun _ : Fin 1 ↦ M.P.toMeasure) := by
  classical
  have := neZero_of_model M
  have h := pgstep_integral_mixture M.P.toMeasure D.law
    (fun (x : cellIndex d D.ambient (s - 2)) T ↦ pgstepTuple M D s 0 (meanFactor M s) x T)
    (fun x T ↦ measurable_designTuple M D s hs x T) (g := fun U ↦ f (fun _ ↦ U))
    (hf.comp (Measurable.of_eval fun _ ↦ measurable_id)) (C := C) fun U ↦ hC _
  refine Eq.trans (by simp only [designLaw, Measure.sum_fintype]; rfl) (h.trans ?_)
  have hp : ∀ (ω : Fin 1 → ℤ → ShellField d) x T, pgcopy (pgstepTuple M D s 0 (meanFactor M s) x T) ω =
      fun _ ↦ pgstepTuple M D s 0 (meanFactor M s) x T (ω 0) := fun ω x T ↦ funext fun ι ↦ by
    rw [Subsingleton.elim ι 0]; rfl
  simp only [hp]
  exact ((measurePreserving_funUnique M.P.toMeasure (Fin 1)).integral_comp'
    (g := fun ω0 ↦ cellAvg (cellIndex d D.ambient (s - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
      f (fun _ ↦ pgstepTuple M D s 0 (meanFactor M s) x T ω0)))).symm

/-- `⟨f⟩_s` for two copies (`N = 2`): the integral against `designPairLaw`. -/
theorem pgstep_law_two (M : ABKModel d) (D : Design d r) (s : ℤ) (hs : D.ambient + 2 ≤ s)
    {f : (Fin 2 → Fin r → Mat d) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    ∫ U, f ![U.1, U.2] ∂designPairLaw M D s hs =
      ∫ ω, cellAvg (cellIndex d D.ambient (s - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        f (pgcopy (pgstepTuple M D s 0 (meanFactor M s) x T) ω)) ∂(Measure.pi fun _ : Fin 2 ↦ M.P.toMeasure) := by
  classical
  have := neZero_of_model M
  have hm : Measurable fun U : (Fin r → Mat d) × (Fin r → Mat d) ↦ f ![U.1, U.2] :=
    hf.comp (measurable_pi_iff.2 fun i ↦ by fin_cases i <;> simp [measurable_fst, measurable_snd])
  have h := pgstep_integral_mixture (M.P.toMeasure.prod M.P.toMeasure) D.law
    (fun (x : cellIndex d D.ambient (s - 2)) T ω ↦
      (pgstepTuple M D s 0 (meanFactor M s) x T ω.1, pgstepTuple M D s 0 (meanFactor M s) x T ω.2))
    (fun x T ↦ ((measurable_designTuple M D s hs x T).comp measurable_fst).prodMk
      ((measurable_designTuple M D s hs x T).comp measurable_snd)) hm (C := C) fun U ↦ hC _
  refine Eq.trans (by simp only [designPairLaw, Measure.sum_fintype]; rfl) (h.trans ?_)
  rw [pgstep_pi_two_integral]
  congr 1
  funext z
  congr 2
  funext x
  congr 1
  funext T
  congr 2
  funext ι
  fin_cases ι <;> rfl

/-- From the `ℝ≥0∞` form of the decoupling bound (`pgstep_dec`) and of the sizes to the real bound, when the
structure functions are finite. -/
theorem pgstep_real_of_ennreal {x a n : ℝ} {S : ℝ≥0∞} (hS : S ≠ ⊤) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal n * (ENNReal.ofReal a * S)) : x ≤ n * (a * S.toReal) := by
  have hS' : S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hS).symm
  rw [hS', ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hn] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [ENNReal.toReal_nonneg (a := S)])).1 h

section
open MeasureTheory ProbabilityTheory Homogenization
open scoped Matrix.Norms.Elementwise

variable {d N r : ℕ}

private theorem pgstep_wsum_congr_ae {Z : Type*} [Fintype Z] {c : Z → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F F' : Z → Ω → ℝ} (h : ∀ t, F t =ᵐ[μ] F' t) :
    ∑ t, c t * ∫ ω, F t ω ∂μ = ∑ t, c t * ∫ ω, F' t ω ∂μ :=
  Finset.sum_congr rfl fun t _ ↦ by rw [integral_congr_ae (h t)]

/-- **Steps 1–5 on the average**, with `X, U, R^d` a.e. measurable: `pgstep_assemble` up to null sets. -/
theorem pgstep_assemble_ae {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc0 : ∀ t, 0 ≤ c t)
    (hc1 : ∑ t, c t = 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    {X U Rd : Z → Ω → Fin N → Fin r → Mat d} {T P Sg : Z → Ω → Fin N → Mat d}
    (A : Z → Fin N → Mat d)
    (hX : ∀ t, AEMeasurable (X t) μ) (hU : ∀ t, AEMeasurable (U t) μ)
    (hRd : ∀ t, AEMeasurable (Rd t) μ)
    (hT : ∀ t, Measurable (T t)) (hP : ∀ t, Measurable (P t)) (hSg : ∀ t, Measurable (Sg t))
    (hind : ∀ t, IndepFun (X t) (T t) μ) (hcomp : ∀ t, iIndepFun (fun ι ω ↦ T t ω ι) μ)
    (hsym : ∀ t ι, IdentDistrib (fun ω ↦ -T t ω ι) (fun ω ↦ T t ω ι) μ μ)
    (hmom4 : ∀ t ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (T t ω ι) ^ 4) μ) {c4 : ℝ}
    (hc4 : ∀ t ι, ∫ ω, MatrixChaos.frobNorm (T t ω ι) ^ 4 ∂μ ≤ c4) {ℓ cc : ℝ}
    (hcov : ∀ t ι a b c' e, |MatrixChaos.covTensor μ (fun ω ↦ T t ω ι) a b c' e -
      ℓ * MatrixChaos.chat d a b c' e| ≤ cc)
    (hindP : ∀ t, IndepFun (U t) (P t) μ)
    (hP1 : ∀ t ι a b, Integrable (fun ω ↦ P t ω ι a b) μ ∧ ∫ ω, P t ω ι a b ∂μ = (1 : Mat d) a b)
    (hmom2 : ∀ t ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (P t ω ι - 1) ^ 2) μ) {c2 : ℝ}
    (hc2 : ∀ t ι, ∫ ω, MatrixChaos.frobNorm (P t ω ι - 1) ^ 2 ∂μ ≤ c2) (hc2n : 0 ≤ c2) {εA : ℝ}
    (hεA : 0 ≤ εA) (hA : ∀ t i, MatrixChaos.frobNorm (A t i) ≤ εA) {δ σ ρ : ℝ} (hδ : |δ| ≤ 1)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hU1 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (U t ω)) μ)
    (hΔ2 : ∀ t, Integrable (fun ω ↦ pgsemiFrob ((-δ) • pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
      (1 - δ) • (pgstepRight (U t ω) (Sg t ω) + Rd t ω)) ^ 2) μ)
    (hRH2 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) -
      pgstepRight (U t ω) (P t ω)) ^ 2 + pgsemiFrob (pgstepRight (U t ω) (Sg t ω)) ^ 2) μ)
    (hH1 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (pgstepRight (U t ω) (Sg t ω))) μ)
    (hRd2 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (Rd t ω) ^ 2) μ) {SΔ Sv Sd S1 S2 : ℝ}
    (hSΔ : ∑ t, c t * ∫ ω, pgsemiFrob ((-δ) • pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
      (1 - δ) • (pgstepRight (U t ω) (Sg t ω) + Rd t ω)) ^ 2 ∂μ ≤ SΔ)
    (hSv : ∑ t, c t * ∫ ω, (pgsemiFrob (pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) -
      pgstepRight (U t ω) (P t ω)) ^ 2 + pgsemiFrob (pgstepRight (U t ω) (Sg t ω)) ^ 2) ∂μ ≤ Sv)
    (hSd : ∑ t, c t * ∫ ω, pgsemiFrob (Rd t ω) ^ 2 ∂μ ≤ Sd)
    (hS1 : ∑ t, c t * ∫ ω, pgsemiFrob (U t ω) ∂μ ≤ S1)
    (hS2 : ∑ t, c t * ∫ ω, pgsemiFrob (pgstepRight (U t ω) (A t)) ∂μ ≤ S2) {Bd μ' e6 : ℝ}
    (hdec : |∑ t, c t * ∫ ω, fderiv ℝ f (pgstepRight (U t ω) (P t ω))
      (pgstepRight (U t ω) (fun i ↦ Sg t ω i - A t i)) ∂μ| ≤ Bd)
    (hstat : ∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (pgstepRight (U t ω) (A t)) ∂μ =
      μ' * ∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ)
    (hcancel : |-δ * (∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ) +
      (1 - δ) * μ' * (∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ)| ≤ e6) :
    |∑ t, c t * ∫ ω, f (pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
          ((-δ) • pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
            (1 - δ) • (pgstepRight (U t ω) (Sg t ω) + Rd t ω))) ∂μ -
        ∑ t, c t * ∫ ω, f (X t ω) ∂μ - ℓ * ∑ t, c t * ∫ ω, pgsemiL f (X t ω) ∂μ| ≤
      (pgsemiNorm f).toReal * (1 / 2 * SΔ + |δ| * σ + (|δ| / σ + 1) * Sv + ρ + ρ⁻¹ * Sd +
        (80 * N ^ 4 * c4 + N * d ^ 4 / 2 * cc)) +
        |δ| * (16 * N ^ 2 * c2 * ((pgsemiNorm f).toReal * S1)) +
        2 * (12 * N ^ 2 * c2 * ((pgsemiNorm f).toReal * S2)) + 2 * Bd + e6 := by
  classical
  obtain ⟨X', hX', hXe⟩ : ∃ X' : Z → Ω → Fin N → Fin r → Mat d, (∀ t, Measurable (X' t)) ∧
      ∀ t, X t =ᵐ[μ] X' t :=
    ⟨fun t ↦ (hX t).mk _, fun t ↦ (hX t).measurable_mk, fun t ↦ (hX t).ae_eq_mk⟩
  obtain ⟨U', hU', hUe⟩ : ∃ U' : Z → Ω → Fin N → Fin r → Mat d, (∀ t, Measurable (U' t)) ∧
      ∀ t, U t =ᵐ[μ] U' t :=
    ⟨fun t ↦ (hU t).mk _, fun t ↦ (hU t).measurable_mk, fun t ↦ (hU t).ae_eq_mk⟩
  obtain ⟨R', hR', hRe⟩ : ∃ R' : Z → Ω → Fin N → Fin r → Mat d, (∀ t, Measurable (R' t)) ∧
      ∀ t, Rd t =ᵐ[μ] R' t :=
    ⟨fun t ↦ (hRd t).mk _, fun t ↦ (hRd t).measurable_mk, fun t ↦ (hRd t).ae_eq_mk⟩
  have hae : ∀ t, ∀ᵐ ω ∂μ, X t ω = X' t ω ∧ U t ω = U' t ω ∧ Rd t ω = R' t ω := fun t ↦ by
    filter_upwards [hXe t, hUe t, hRe t] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have eU : ∑ t, c t * ∫ ω, fderiv ℝ f (U' t ω) (U' t ω) ∂μ =
      ∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ :=
    pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.2.1]
  have eA : ∑ t, c t * ∫ ω, fderiv ℝ f (U' t ω) (pgstepRight (U' t ω) (A t)) ∂μ =
      ∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (pgstepRight (U t ω) (A t)) ∂μ :=
    pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.2.1]
  have key := pgstep_assemble (X := X') (U := U') (Rd := R') (Bd := Bd) (μ' := μ') (e6 := e6)
   (SΔ := SΔ) (Sv := Sv) (Sd := Sd) (S1 := S1) (S2 := S2) hc0 hc1 hf hfn A hX' hU' hR' hT hP hSg
    (fun t ↦ (hind t).congr (hXe t) (Filter.EventuallyEq.refl _ _)) hcomp hsym hmom4 hc4 hcov
    (fun t ↦ (hindP t).congr (hUe t) (Filter.EventuallyEq.refl _ _)) hP1 hmom2 hc2 hc2n hεA hA hδ hσ hρ
    (fun t ↦ (hU1 t).congr (by filter_upwards [hae t] with ω h; simp only [h.2.1]))
    (fun t ↦ (hΔ2 t).congr (by filter_upwards [hae t] with ω h; simp only [h.1, h.2.1, h.2.2]))
    (fun t ↦ (hRH2 t).congr (by filter_upwards [hae t] with ω h; simp only [h.1, h.2.1]))
    (fun t ↦ (hH1 t).congr (by filter_upwards [hae t] with ω h; simp only [h.2.1]))
    (fun t ↦ (hRd2 t).congr (by filter_upwards [hae t] with ω h; simp only [h.2.2]))
    ((pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.1, h.2.1, h.2.2]).trans_le hSΔ)
    ((pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.1, h.2.1]).trans_le hSv)
    ((pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.2.2]).trans_le hSd)
    ((pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.2.1]).trans_le hS1)
    ((pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.2.1]).trans_le hS2)
    (le_of_eq_of_le (congrArg abs (pgstep_wsum_congr_ae fun t ↦ by
      filter_upwards [hae t] with ω h; simp only [h.2.1])) hdec)
    (by rw [eA, eU]; exact hstat) (by rw [eU]; exact hcancel)
  refine le_of_eq_of_le ?_ key
  congr 3
  · exact pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.1, h.2.1, h.2.2]
  · exact pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.1]
  · exact pgstep_wsum_congr_ae fun t ↦ by filter_upwards [hae t] with ω h; simp only [h.1]

/-- `r = 0`: the space `Fin N → Fin 0 → Mat d` is a point, so `f` is constant. -/
theorem pgstep_zero_const (f : (Fin N → Fin 0 → Mat d) → ℝ) (V W : Fin N → Fin 0 → Mat d) :
    f V = f W :=
  congrArg f (Subsingleton.elim _ _)

/-- `r = 0`: `𝓛f = 0` (its arguments live in a point). -/
theorem pgsemiL_zero_r (f : (Fin N → Fin 0 → Mat d) → ℝ) (V : Fin N → Fin 0 → Mat d) :
    pgsemiL f V = 0 := by
  have h0 : ∀ (g : Fin N → Fin 0 → Mat d), g = 0 := fun g ↦ Subsingleton.elim _ _
  simp only [pgsemiL, h0 (fun k j ↦ if k = _ then V k j * _ else 0), map_zero,
    mul_zero, Finset.sum_const_zero]

end

end IntermittentField
