module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
import AnomalousScaling.Frozen.haar_stationarity
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix
import AnomalousScaling.FirstOrder.Mean.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Frozen.block_mean_startup
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix

/-! # (e.prop.rows): the rows of the cell matrices

`04:11`.

**(Lemma 7.2) the sizes as Bochner bounds.** `04:49`–`04:60`, `04:112`–`04:115`. The size bounds of `pgstep_sizes` and
`pgstep_sizes_W` are lintegral bounds for `⟨⟨·⟩⟩ = ∑_t c_t E[·]`; `pgstep_assemble` takes Bochner bounds and
integrability for every index.
* `pgstep_wsum_bochner`: a lintegral bound for `∑_t c_t G_t` (`c_t > 0`, `G_t ≥ 0`) gives `G_t` integrable for
  every `t` and `∑_t c_t ∫ G_t ≤ S`: these are the hypotheses `hΔ2`, `hRH2`, `hRd2` and `hSΔ`, `hSv`, `hSd`.
* `pgstep_wavg_le_sqrt`: `∑_t c_t ∫ X_t ≤ (∑_t c_t ∫ X_t²)^{1/2}` (Cauchy–Schwarz): `hS1`, `hS2`.
* `pgstep_KM_lower`: `K M_s(𝐧) ≥ 9/16` for `r ≥ 1` (`pgstep_rows`); for `r = 0` the sums are empty.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Jensen's inequality for the lower integral of a square. -/
theorem pgstep_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → ℝ} (hu : Integrable u μ) :
    ENNReal.ofReal ((∫ ω, u ω ∂μ) ^ 2) ≤ ∫⁻ ω, ENNReal.ofReal (u ω ^ 2) ∂μ := by
  by_cases h : ∫⁻ ω, ENNReal.ofReal (u ω ^ 2) ∂μ = ⊤
  · simp [h]
  have hint : Integrable (fun ω ↦ u ω ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hu.aestronglyMeasurable.pow 2)
      (ae_of_all _ fun _ ↦ sq_nonneg _)).1 h
  have hm : MemLp u 2 μ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 hint
  have h1 := variance_nonneg u μ
  rw [variance_eq_sub hm] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simp at h1; linarith)

/-- The rows of an average of matrices dominate the row average of the average. -/
theorem pgstep_rows_pt (S : Set (Fin d → ℤ)) [Finite S] (f : S → Mat d) (e : Vec d)
    (he : vecNorm e = 1) :
    (∑ a, ∑ b, e b * cellAvg S (fun y ↦ f y b a) * e a) ^ 2 ≤
      cellAvg S fun y ↦ vecNorm (matVecMul (matTranspose (f y)) e) ^ (2 : ℝ) := by
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  have hv : ∀ B : Mat d, vecNorm (matVecMul (matTranspose B) e) ^ (2 : ℝ) =
      ∑ i, (∑ j, B j i * e j) * (∑ j, B j i * e j) := fun B ↦ by
    rw [Real.rpow_two, vecNorm_sq_eq_vecNormSq]
    rfl
  have he2 : ∑ a, e a * e a = 1 := by
    have := vecNorm_sq_eq_vecNormSq e
    rw [he] at this
    simpa [vecNormSq, vecDot] using this.symm
  have hq : ∀ y, (∑ a, ∑ b, e b * f y b a * e a) ^ 2 ≤
      vecNorm (matVecMul (matTranspose (f y)) e) ^ (2 : ℝ) := fun y ↦ by
    rw [hv]
    have h1 : ∑ a, ∑ b, e b * f y b a * e a = ∑ a, (∑ b, f y b a * e b) * e a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h1]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ∑ b, f y b a * e b) e
    have h3 : ∑ a, e a ^ 2 = 1 := by simpa [sq] using he2
    rw [h3, mul_one] at h2
    simpa [sq] using h2
  have hc : (Finset.univ : Finset S).card = Nat.card S := by simp [Nat.card_eq_fintype_card]
  set c : ℝ := (Nat.card S : ℝ)
  have key : ∀ a b, e b * ((∑ y, f y b a) / c) * e a = (∑ y, e b * f y b a * e a) / c := by
    intro a b
    have : ∑ y, e b * f y b a * e a = (e b * (∑ y, f y b a)) * e a := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [this]
    ring
  have hcs : (∑ a, ∑ b, e b * ((∑ y, f y b a) / c) * e a) =
      (∑ y, ∑ a, ∑ b, e b * f y b a * e a) / c := by
    simp_rw [key, ← Finset.sum_div]
    congr 1
    calc ∑ a, ∑ b, ∑ y, e b * f y b a * e a = ∑ a, ∑ y, ∑ b, e b * f y b a * e a :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hcs]
  by_cases hc0 : c = 0
  · simp [hc0]
  have hcpos : 0 < c := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0)
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y : S ↦
    ∑ a, ∑ b, e b * f y b a * e a)
  rw [hc] at h1
  have h2 : ∑ y, (∑ a, ∑ b, e b * f y b a * e a) ^ 2 ≤
      ∑ y, vecNorm (matVecMul (matTranspose (f y)) e) ^ (2 : ℝ) := Finset.sum_le_sum fun y _ ↦ hq y
  rw [div_pow, div_le_div_iff₀ (by positivity) hcpos]
  nlinarith [h1, h2]

/-- Stationarity of the rows: translating the cube does not change the law of the row average. -/
theorem pgstep_rows_eq (M : ABKModel d) (γ cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (s n : ℤ) (z : Fin d → ℤ) (hn : n + 2 ≤ s) (e : Vec d) (he : vecNorm e = 1) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        vecNorm (matVecMul (matTranspose (cubeMatrix M.nu_pos s (latticePt n z)
          (cube (latticePt n (z + y)) n) ω)) e) ^ (2 : ℝ)) ∂M.P.toMeasure =
      structureFn M e 2 s n hn := by
  have := neZero_of_model M
  obtain ⟨-, hst⟩ := haar_stationarity d hd cstar hcstar γ hγ M hM hR n e e he he
  obtain ⟨hae, hmap⟩ := hst s hn z
  obtain ⟨hae0, -⟩ := hst s hn 0
  have hΦ : Measurable fun B : Mat d ↦ vecNorm (matVecMul (matTranspose B) e) ^ (2 : ℝ) := by
    have hv : ∀ B : Mat d, vecNorm (matVecMul (matTranspose B) e) ^ (2 : ℝ) =
        ∑ i, (∑ j, B j i * e j) * (∑ j, B j i * e j) := fun B ↦ by
      rw [Real.rpow_two, vecNorm_sq_eq_vecNormSq]
      rfl
    simp_rw [hv]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hm : ∀ j, Measurable fun B : Mat d ↦ B j i * e j := fun j ↦
      ((measurable_pi_apply i).comp (measurable_pi_apply j)).mul_const _
    exact (Finset.measurable_sum _ fun j _ ↦ hm j).mul (Finset.measurable_sum _ fun j _ ↦ hm j)
  have hG : Measurable fun A : cellIndex d n (s - 2) → Mat d ↦ ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        vecNorm (matVecMul (matTranspose (A y)) e) ^ (2 : ℝ)) := by
    have : Finite (cellIndex d n (s - 2)) := (finite_cellIndex d n (s - 2)).to_subtype
    have := Fintype.ofFinite (cellIndex d n (s - 2))
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_sum _ fun y _ ↦ hΦ.comp (measurable_pi_apply y)).div_const _ |>.ennreal_ofReal
  have h1 := lintegral_map' hG.aemeasurable hae
  have hc : ∀ (w : Fin d → ℤ) ω (y : cellIndex d n (s - 2)),
      cubeMatrix M.nu_pos s (latticePt n w) (cube (latticePt n (w + y)) n) ω =
        cellMatrix M.nu_pos hn (z := w) (z' := w + y)
          (by simpa only [add_sub_cancel_left] using y.2) ω := fun w ω y ↦
    cubeMatrix_eq_cellMatrix M.nu_pos hn _ ω
  have hc0 : ∀ ω (y : cellIndex d n (s - 2)),
      cellMatrix M.nu_pos hn (z := 0) (z' := (0 : Fin d → ℤ) + (y : Fin d → ℤ)) (by simp) ω =
        cellMatrix M.nu_pos hn (z := 0) (z' := (y : Fin d → ℤ)) (by simp) ω := fun ω y ↦ by
    rw [← cubeMatrix_eq_cellMatrix M.nu_pos hn (by simp) ω,
      ← cubeMatrix_eq_cellMatrix M.nu_pos hn (by simp) ω]
    simp
  have hae0' : AEMeasurable (fun ω (y : cellIndex d n (s - 2)) ↦
      cellMatrix M.nu_pos hn (z := 0) (z' := (y : Fin d → ℤ)) (by simp) ω) M.P.toMeasure := by
    convert hae0 using 3 with ω y
    exact (hc0 _ _).symm
  have h0 := lintegral_map' hG.aemeasurable hae0'
  calc _ = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
          vecNorm (matVecMul (matTranspose (cellMatrix M.nu_pos hn (z := z) (z' := z + y)
            (by simpa only [add_sub_cancel_left] using y.2) ω)) e) ^ (2 : ℝ)) ∂M.P.toMeasure := by
        simp only [hc]
    _ = _ := h1.symm
    _ = _ := by rw [hmap]
    _ = _ := h0
    _ = _ := rfl


/-- The lower bound `M_s(n) ≥ b_s²`: Jensen's inequality for the rows of the cell average. -/
theorem pgstep_rows_lower (M : ABKModel d) (γ cstar : ℝ) (hd : 2 ≤ d)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) (s n : ℤ) (hn : n + 2 ≤ s) (e : Vec d) (he : vecNorm e = 1) :
    haveI := neZero_of_model M
    ENNReal.ofReal (meanFactor M s ^ 2) ≤ structureFn M e 2 s n hn := by
  have := neZero_of_model M
  rw [← pgstep_rows_eq M γ cstar hd hcstar hγ hM hR s n 0 hn e he]
  obtain ⟨hint, hval⟩ := integral_cubeMatrix_eq_meanFactor M s
  have hE := (hval (meanFactor M s)).2 rfl
  have hent : ∀ a b : Fin d, ∫ ω, cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω a b ∂M.P.toMeasure =
      meanFactor M s * (1 : Mat d) a b := fun a b ↦ by
    rw [← eval_integral (fun i ↦ (hint.eval a).eval i) b,
      ← eval_integral (fun i ↦ hint.eval i) a]
    exact congrArg (fun A : Mat d ↦ A a b) hE
  set u : (ℤ → ShellField d) → ℝ := fun ω ↦
    ∑ a, ∑ b, e b * cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω b a * e a with hu
  have hui : Integrable u M.P.toMeasure :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (((hint.eval b).eval a).const_mul (e b)).mul_const (e a)
  have hint_u : ∫ ω, u ω ∂M.P.toMeasure = meanFactor M s := by
    have he2 : ∑ a, e a * e a = 1 := by
      have := vecNorm_sq_eq_vecNormSq e
      rw [he] at this
      simpa [vecNormSq, vecDot] using this.symm
    simp only [hu]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (((hint.eval b).eval a).const_mul (e b)).mul_const (e a)]
    simp only [integral_finsetSum _ fun b _ ↦
      (((hint.eval b).eval _).const_mul (e b)).mul_const (e _), integral_mul_const,
      integral_const_mul, hent, Matrix.one_apply]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have : ∑ x, e x * meanFactor M s * e x = meanFactor M s * ∑ x, e x * e x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [this, he2, mul_one]
  have hpt : ∀ ω, u ω ^ 2 ≤ cellAvg (cellIndex d n (s - 2)) fun y ↦
      vecNorm (matVecMul (matTranspose (cubeMatrix M.nu_pos s (latticePt n 0)
        (cube (latticePt n ((0 : Fin d → ℤ) + (y : Fin d → ℤ))) n) ω)) e) ^ (2 : ℝ) := fun ω ↦ by
    have : Finite (cellIndex d n (s - 2)) := (finite_cellIndex d n (s - 2)).to_subtype
    have h1 := pgstep_rows_pt (cellIndex d n (s - 2)) (fun y ↦ cubeMatrix M.nu_pos s (latticePt n 0)
        (cube (latticePt n ((0 : Fin d → ℤ) + (y : Fin d → ℤ))) n) ω) e he
    have h2 : ∀ a b : Fin d, cellAvg (cellIndex d n (s - 2)) (fun y ↦ cubeMatrix M.nu_pos s (latticePt n 0)
        (cube (latticePt n ((0 : Fin d → ℤ) + (y : Fin d → ℤ))) n) ω a b) = cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω a b := by
      intro a b
      have h3 := FirstOrder.cellAvg_cellMatrix_eq_innerMatrix M.nu_pos hn 0 ω a b
      rw [← cubeMatrix_eq_innerMatrix, TwoLevel.latticePt_zero] at h3
      rw [← h3]
      congr 1
      funext y
      exact congrArg (fun A : Mat d ↦ A a b) (cubeMatrix_eq_cellMatrix M.nu_pos hn (by simp) ω)
    simp only [h2] at h1
    exact h1
  calc ENNReal.ofReal (meanFactor M s ^ 2) = ENNReal.ofReal ((∫ ω, u ω ∂M.P.toMeasure) ^ 2) := by
        rw [hint_u]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (u ω ^ 2) ∂M.P.toMeasure := pgstep_sq_integral_le hui
    _ ≤ _ := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)

theorem pgstep_rows (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (s n : ℤ) (z : Fin d → ℤ) (hn : n + 2 ≤ s) (e : Vec d),
    vecNorm e = 1 →
      haveI := neZero_of_model M
      3 / 4 ≤ meanFactor M s ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        vecNorm (matVecMul (matTranspose (cubeMatrix M.nu_pos s (latticePt n z)
          (cube (latticePt n (z + y)) n) ω)) e) ^ (2 : ℝ)) ∂M.P.toMeasure =
        structureFn M e 2 s n hn ∧
      ENNReal.ofReal (9 / 16) ≤ structureFn M e 2 s n hn := by
  obtain ⟨J₁, hJ⟩ := block_mean_startup d hd cstar hcstar κ hκ
  obtain ⟨C, γs, hγs, h⟩ := hJ (max J₁ 1) (2 * max J₁ 1 + 2) (2 * max J₁ 1 + 2 + max J₁ 1 + 1)
    (le_max_left _ _) (le_max_right _ _) (by omega) rfl
  refine ⟨min γs (1 / 256), lt_min hγs (by norm_num), fun γ hγ hγle M hM hR s n z hn e he ↦ ?_⟩
  have := neZero_of_model M
  have hγ' : 0 < γ ∧ γ ≤ 1 / 256 := ⟨hγ, hγle.trans (min_le_right _ _)⟩
  obtain ⟨-, hb1, hb2, -⟩ := h γ hγ (hγle.trans (min_le_left _ _)) M hM hR s 0 (s - 2) le_rfl
  have h34 : 3 / 4 ≤ meanFactor M s := by
    have := abs_le.1 (hb1.trans hb2)
    linarith
  refine ⟨h34, pgstep_rows_eq M γ cstar hd hcstar hγ' hM hR s n z hn e he, ?_⟩
  exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans
    (pgstep_rows_lower M γ cstar hd hcstar hγ' hM hR s n hn e he)

section
open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

/-- A lintegral bound for a positive combination of nonnegative `G_t` gives each `G_t` integrable and
the Bochner bound `∑_t c_t ∫ G_t ≤ S`. -/
theorem pgstep_wsum_bochner {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc : ∀ t, 0 < c t) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {G : Z → Ω → ℝ} (hG0 : ∀ t ω, 0 ≤ G t ω)
    (hGm : ∀ t, AEMeasurable (G t) μ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∫⁻ ω, ENNReal.ofReal (∑ t, c t * G t ω) ∂μ ≤ ENNReal.ofReal S) :
    (∀ t, Integrable (G t) μ) ∧ ∑ t, c t * ∫ ω, G t ω ∂μ ≤ S := by
  have hFm : AEMeasurable (fun ω ↦ ∑ t, c t * G t ω) μ :=
    Finset.aemeasurable_fun_sum _ fun t _ ↦ (hGm t).const_mul _
  have hF0 : ∀ ω, 0 ≤ ∑ t, c t * G t ω := fun ω ↦
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hc t).le (hG0 t ω)
  have hint : ∀ t, Integrable (G t) μ := fun t ↦ by
    have h1 : ∫⁻ ω, ENNReal.ofReal (c t) * ENNReal.ofReal (G t ω) ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := S)) ?_
      refine (lintegral_mono fun ω ↦ ?_).trans hS
      rw [← ENNReal.ofReal_mul (hc t).le]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun t ↦ c t * G t ω)
        (fun s _ ↦ mul_nonneg (hc s).le (hG0 s ω)) (Finset.mem_univ t))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have h2 : ∫⁻ ω, ENNReal.ofReal (G t ω) ∂μ ≠ ⊤ := fun h ↦ h1 (by
      rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hc t)).ne'])
    have := integrable_toReal_of_lintegral_ne_top (hGm t).ennreal_ofReal h2
    simpa only [ENNReal.toReal_ofReal (hG0 t _)] using this
  refine ⟨hint, ?_⟩
  have e : ∑ t, c t * ∫ ω, G t ω ∂μ = ∫ ω, ∑ t, c t * G t ω ∂μ := by
    rw [integral_finsetSum _ fun t _ ↦ (hint t).const_mul _]
    exact Finset.sum_congr rfl fun t _ ↦ (integral_const_mul _ _).symm
  rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans_eq (ENNReal.toReal_ofReal hS0)

/-- Cauchy–Schwarz for the weighted mean: `∑_t c_t E[X_t] ≤ (∑_t c_t E[X_t²])^{1/2}` (`c ≥ 0`, `∑ c = 1`). -/
theorem pgstep_wavg_le_sqrt {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∑ t, c t = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ}
    (hXm : ∀ t, AEStronglyMeasurable (X t) μ) (hX2 : ∀ t, Integrable (fun ω ↦ X t ω ^ 2) μ) :
    ∑ t, c t * ∫ ω, X t ω ∂μ ≤ Real.sqrt (∑ t, c t * ∫ ω, X t ω ^ 2 ∂μ) := by
  have hvar : ∀ t, (∫ ω, X t ω ∂μ) ^ 2 ≤ ∫ ω, X t ω ^ 2 ∂μ := fun t ↦ by
    have := variance_nonneg (X t) μ
    rwa [variance_eq_sub ((memLp_two_iff_integrable_sq (hXm t)).2 (hX2 t)), sub_nonneg] at this
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t ↦ Real.sqrt (c t))
    (fun t ↦ Real.sqrt (c t) * ∫ ω, X t ω ∂μ)
  have e1 : ∀ t, Real.sqrt (c t) * (Real.sqrt (c t) * ∫ ω, X t ω ∂μ) = c t * ∫ ω, X t ω ∂μ := fun t ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt (hc0 t)]
  have e2 : ∀ t, (Real.sqrt (c t) * ∫ ω, X t ω ∂μ) ^ 2 = c t * (∫ ω, X t ω ∂μ) ^ 2 := fun t ↦ by
    rw [mul_pow, Real.sq_sqrt (hc0 t)]
  simp only [e1, e2, Real.sq_sqrt (hc0 _), hc1, one_mul] at h1
  refine h1.trans (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hvar t) (hc0 t))

/-- **`K M_s(𝐧) ≥ 9/16`** (`04:115`), from the rows `pgstep_rows`, for `r ≥ 1`. -/
theorem pgstep_KM_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K → r ≠ 0 →
    ∀ s : ℤ, ∀ hs : ∀ j, D.slot j + 2 ≤ s, ∀ e' : Vec d, vecNorm e' = 1 →
      ENNReal.ofReal (9 / 16) ≤ ENNReal.ofReal K * ∑ j, structureFn M e' 2 s (D.slot j) (hs j) := by
  obtain ⟨γ₀, hγ₀, h⟩ := pgstep_rows d hd cstar hcstar κ hκ
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hRot r D K hK hr s hs e' he' ↦ ?_⟩
  let j₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have h1 := (h γ hγ hle M hM hRot s (D.slot j₀) 0 (hs j₀) e' he').2.2
  have hK1 : 1 ≤ ENNReal.ofReal K := by simpa using ENNReal.ofReal_le_ofReal hK.1
  calc ENNReal.ofReal (9 / 16) ≤ structureFn M e' 2 s (D.slot j₀) (hs j₀) := h1
    _ ≤ ∑ j, structureFn M e' 2 s (D.slot j) (hs j) :=
        Finset.single_le_sum (f := fun j ↦ structureFn M e' 2 s (D.slot j) (hs j)) (fun _ _ ↦ bot_le)
          (Finset.mem_univ j₀)
    _ ≤ _ := le_mul_of_one_le_left bot_le hK1

end

end IntermittentField
