module

public import AnomalousScaling.Model.Block.Means
public import AnomalousScaling.Model.Core.Structure
public import AnomalousScaling.Model.Core.Cells
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Shared.OrthogonalHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Haar identity and stationarity (AZ Lemma 3.4)

AZ Lemma `l.haar` (`sections/03-renormalization.tex:70-72`), proved as in
`sections/05-preliminaries.tex:62-70`:
`𝒮_p(l) = E ⨍_y |Qᵗ_{□_l,y} e'|^p` for `p ≥ 2`, `l ≥ n+2`, and for `z ∈ 3^n ℤ^d` the family
`(Q_{z+□_l,z+y})_y` has the law of `(Q_{□_l,y})_y`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem kappa_pos [NeZero d] {p : ℝ} (hp : 0 ≤ p) : 0 < kappa d p := by
  have := isProbabilityMeasure_haarO (d := d)
  have : (haarO d).IsHaarMeasure := by unfold haarO; infer_instance
  have hf : vecDot (firstCoordVec d) (firstCoordVec d) = 1 := by
    rw [vecDot, Finset.sum_eq_single (0 : Fin d)]
    · simp [firstCoordVec]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using h))
      simp [firstCoordVec, this]
    · simp
  have hc : Continuous fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      |vecDot (matVecMul R.1 (firstCoordVec d)) (firstCoordVec d)| ^ p := by
    refine Continuous.rpow_const (continuous_abs.comp ?_) fun _ ↦ Or.inr hp
    exact (continuous_subtype_val.matrix_mulVec continuous_const).dotProduct continuous_const
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun R ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (x := 1) ?_
  have h1 : matVecMul (1 : Mat d) (firstCoordVec d) = firstCoordVec d := Matrix.one_mulVec _
  rw [OneMemClass.coe_one, h1, hf, abs_one, Real.one_rpow]
  exact one_ne_zero

/-- The Haar integral of `∑_y |v_y · Rᵗe|^p` (`|e| = 1`), as in `Prelim/Shared/OrthogonalHaar.lean`. -/
private theorem lintegral_haarO_sum [NeZero d] {ι : Type*} [Fintype ι] (v : ι → Vec d) {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) {p N : ℝ} (hp0 : 0 ≤ p) (hN : 0 ≤ N) :
    (∫⁻ R, ENNReal.ofReal ((∑ y, |vecDot (v y) (matVecMul (matTranspose R.1) e)| ^ p) / N)
        ∂haarO d) =
      ENNReal.ofReal (kappa d p) *
        ENNReal.ofReal ((∑ y, Book.Ch02.vecNorm (v y) ^ p) / N) := by
  have := isProbabilityMeasure_haarO (d := d)
  have : (haarO d).IsHaarMeasure := by unfold haarO; infer_instance
  have hf1 : Book.Ch02.vecNorm (firstCoordVec d) = 1 := by
    have h : firstCoordVec d = Pi.single (0 : Fin d) 1 := by
      funext i
      simp only [firstCoordVec, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    rw [Book.Ch02.vecNorm, h, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hH := fun y ↦ Fresh.integral_abs_vecDot_orthogonalGroup_rpow (haarO d) hp0 (v y) he hf1
  have hint := (integrable_finsetSum Finset.univ fun y _ ↦ (hH y).1).div_const N
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun R ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hN),
    ← ENNReal.ofReal_mul (kappa_pos hp0).le]
  refine congrArg ENNReal.ofReal ?_
  rw [integral_div, integral_finsetSum _ fun y _ ↦ (hH y).1, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / N) (Finset.sum_congr rfl fun y _ ↦ (hH y).2)

private theorem measurable_haarIntegrand {ι : Type*} [Fintype ι] (e : Vec d) (p N : ℝ)
    (v : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) → ι → Vec d)
    (hv : ∀ y i, Measurable fun q ↦ v q y i) :
    Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦ ENNReal.ofReal
      ((∑ y, |vecDot (v q y) (matVecMul (matTranspose q.1.1) e)| ^ p) / N) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.div_const
    (Finset.measurable_sum _ fun y _ ↦ ?_) _)
  have h : Measurable fun q ↦ vecDot (v q y) (matVecMul (matTranspose q.1.1) e) :=
    Finset.measurable_sum _ fun i _ ↦ (hv y i).mul <| Finset.measurable_sum _ fun j _ ↦
      (((continuous_subtype_val.matrix_elem j i).measurable).comp measurable_fst).mul_const _
  exact (continuous_abs.measurable.comp h).pow_const p

/-- Tonelli and the invariance of the law: `E ∫ Φ(R, ω^{R,0}) dR = E ∫ Φ(R, ω) dR`. -/
private theorem lintegral_haarO_envPull (M : ABKModel d) (hR : IsRotationInvariant M)
    (Φ : Matrix.orthogonalGroup (Fin d) ℝ → (ℤ → ShellField d) → ℝ≥0∞)
    (hm : Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦ Φ q.1 q.2)
    (hm' : Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      Φ q.1 (envPull q.1.1 0 q.2)) :
    (∫⁻ ω, ∫⁻ R, Φ R (envPull R.1 0 ω) ∂haarO d ∂M.P.toMeasure) =
      ∫⁻ ω, ∫⁻ R, Φ R ω ∂haarO d ∂M.P.toMeasure := by
  have := isProbabilityMeasure_haarO (d := d)
  rw [← lintegral_lintegral_swap (μ := haarO d) (ν := M.P.toMeasure)
      (f := fun R ω ↦ Φ R (envPull R.1 0 ω)) hm'.aemeasurable,
    ← lintegral_lintegral_swap (μ := haarO d) (ν := M.P.toMeasure) (f := Φ) hm.aemeasurable]
  refine lintegral_congr fun R ↦ ?_
  have hmR : Measurable (Φ R) := hm.comp (measurable_prodMk_left (x := R))
  rw [← lintegral_map hmR (measurable_envPull R.1 0), map_envPull M hR R.2]

/-- The Haar average of the cell moment is the average of `|Qᵗ e'|^p` (`|e| = |e'| = 1`). -/
private theorem structureFunction_eq_lintegral (M : ABKModel d) [NeZero d]
    (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l) {e e' : Vec d}
    (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1) {p : ℝ} (hp0 : 0 ≤ p)
    [Fintype (cellIndex d n (l - 2))]
    (Q : cellIndex d n (l - 2) → (ℤ → ShellField d) → Mat d)
    (hQ : ∀ y ω, Q y ω = cellMatrix M.nu_pos hl (z := 0) (z' := y.1)
      (by rw [sub_zero]; exact y.2) ω) :
    structureFunction M n e e' p l = ∫⁻ ω, ENNReal.ofReal
      ((∑ y, Book.Ch02.vecNorm (matVecMul (matTranspose (Q y ω)) e') ^ p) /
        Nat.card (cellIndex d n (l - 2))) ∂M.P.toMeasure := by
  have hQm : ∀ y i j, Measurable fun ω ↦ Q y ω i j := fun y i j ↦ by
    simp only [hQ]
    exact measurable_cellMatrix M.nu_pos hl _ i j
  have hQR : ∀ y i j, Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      Q y (envPull q.1.1 0 q.2) i j := fun y i j ↦ by
    simp only [hQ]
    exact measurable_cellMatrix_envPull M.nu_pos hl _ i j
  have hvm : ∀ C : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) →
        cellIndex d n (l - 2) → Mat d, (∀ y i j, Measurable fun q ↦ C q y i j) →
      ∀ y i, Measurable fun q ↦ matVecMul (matTranspose (C q y)) e' i := fun C hC y i ↦
    Finset.measurable_sum _ fun j _ ↦ (hC y j i).mul_const _
  set N : ℝ := (Nat.card (cellIndex d n (l - 2)) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- `Φ(R, ω)` is the integrand after the pull-back by `R`
  let Φ : Matrix.orthogonalGroup (Fin d) ℝ → (ℤ → ShellField d) → ℝ≥0∞ := fun R ω ↦
    ENNReal.ofReal ((∑ y, |vecDot (matVecMul (matTranspose (Q y ω)) e')
      (matVecMul (matTranspose R.1) e)| ^ p) / N)
  have hpull : ∀ R ω, ENNReal.ofReal (cellMoment M n e e' p l R ω) = Φ R (envPull R.1 0 ω) := by
    intro R ω
    rw [cellMoment_eq_cellMatrix M hl]
    simp only [Φ, hQ, hN]
  have hm : Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      Φ q.1 q.2 :=
    measurable_haarIntegrand e p N _ (hvm (fun q y ↦ Q y q.2) fun y i j ↦
      (hQm y i j).comp measurable_snd)
  have hm' : Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      Φ q.1 (envPull q.1.1 0 q.2) :=
    measurable_haarIntegrand e p N _ (hvm (fun q y ↦ Q y (envPull q.1.1 0 q.2)) hQR)
  have hinner : ∀ ω, (∫⁻ R, Φ R ω ∂haarO d) = ENNReal.ofReal (kappa d p) * ENNReal.ofReal
      ((∑ y, Book.Ch02.vecNorm (matVecMul (matTranspose (Q y ω)) e') ^ p) / N) := fun ω ↦
    lintegral_haarO_sum (fun y ↦ matVecMul (matTranspose (Q y ω)) e') he hp0 hN0
  have hnorm : normalization e' p = kappa d p := by
    rw [normalization, he', Real.one_rpow, mul_one]
  rw [structureFunction]
  simp only [hpull]
  rw [lintegral_haarO_envPull M hR Φ hm hm', lintegral_congr hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hnorm,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (kappa_pos hp0).le),
    inv_mul_cancel₀ (kappa_pos hp0).ne', ENNReal.ofReal_one, one_mul]

/-- The Haar identity of AZ Lemma 3.4 for every positive real order. -/
theorem structureFunction_eq_cellAvg_of_pos (M : ABKModel d)
    (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l)
    {e e' : Vec d} (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) :
    haveI := neZero_of_model M
    structureFunction M n e e' p l = ∫⁻ ω, ENNReal.ofReal
      (cellAvg (cellIndex d n (l - 2)) fun y ↦
        Book.Ch02.vecNorm (matVecMul (matTranspose
          (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p) ∂M.P.toMeasure := by
  let := neZero_of_model M
  let := (finite_cellIndex d n (l - 2)).fintype
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact structureFunction_eq_lintegral M hR hl he he' hp.le _ fun _ _ ↦ rfl

/-- Stationarity of the family of cell matrices. -/
private theorem map_cellMatrix_family (M : ABKModel d) [NeZero d] (hR : IsRotationInvariant M)
    {n l : ℤ} (hl : n + 2 ≤ l) (z : Fin d → ℤ)
    (Q Qz : (ℤ → ShellField d) → cellIndex d n (l - 2) → Mat d)
    (hQ : ∀ ω y, Q ω y = cellMatrix M.nu_pos hl (z := 0) (z' := y.1)
      (by rw [sub_zero]; exact y.2) ω)
    (hQz : ∀ ω y, Qz ω y = cellMatrix M.nu_pos hl (z := z) (z' := z + y.1)
      (by rw [add_sub_cancel_left]; exact y.2) ω) :
    AEMeasurable Qz M.P.toMeasure ∧
      Measure.map Qz M.P.toMeasure = Measure.map Q M.P.toMeasure := by
  have hQm : Measurable Q := by
    refine Measurable.of_eval fun y ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [hQ]
    exact measurable_cellMatrix M.nu_pos hl _ i j
  have h : Qz = Q ∘ envPull 1 ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) := by
    funext ω y
    rw [Function.comp_apply, hQz, hQ]
    exact cellMatrix_translate M.nu_pos hl z _ _ ω
  rw [h]
  refine ⟨(hQm.comp (measurable_envPull _ _)).aemeasurable, ?_⟩
  rw [← Measure.map_map hQm (measurable_envPull _ _), map_envPull M hR (one_mem _)]

namespace Pullback

/-- **AZ Lemma 3.4** (Haar identity and stationarity). -/
theorem haar_stationarity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) (n : ℤ) (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1)
    (he' : Book.Ch02.vecNorm e' = 1) :
    haveI := neZero_of_model M
    (∀ p : ℝ, 2 ≤ p → ∀ (l : ℤ) (hl : n + 2 ≤ l),
      structureFunction M n e e' p l = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (l - 2))
        fun y ↦ Book.Ch02.vecNorm (matVecMul (matTranspose
          (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p) ∂M.P.toMeasure) ∧
    ∀ (l : ℤ) (hl : n + 2 ≤ l) (z : Fin d → ℤ),
      AEMeasurable (fun ω (y : cellIndex d n (l - 2)) ↦
          cellMatrix M.nu_pos hl (z := z) (z' := z + y) (by simp) ω) M.P.toMeasure ∧
      Measure.map (fun ω (y : cellIndex d n (l - 2)) ↦
          cellMatrix M.nu_pos hl (z := z) (z' := z + y) (by simp) ω) M.P.toMeasure =
        Measure.map (fun ω (y : cellIndex d n (l - 2)) ↦
          cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) M.P.toMeasure := by
  have := neZero_of_model M
  -- the model assumptions of the statement are not needed beyond `hR`
  have := And.intro hd (And.intro hcstar (And.intro hγ hM))
  refine ⟨fun p hp l hl ↦ ?_, fun l hl z ↦
    map_cellMatrix_family M hR hl z _ _ (fun _ _ ↦ rfl) fun _ _ ↦ rfl⟩
  exact structureFunction_eq_cellAvg_of_pos M hR hl he he' (zero_lt_two.trans_le hp)

end Pullback

end AnomalousScaling
