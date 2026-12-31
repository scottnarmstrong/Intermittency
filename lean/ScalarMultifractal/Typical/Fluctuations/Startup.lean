module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Propagation.Law.Meas
public import ScalarMultifractal.Typical.Fluctuations.TestNorm
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Frozen.designAverage_eq_integral_designLaw
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Propagation.Step.Step3
import IntermittentField.Variance.Main.Cells
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The start-up scale of the single-cell averages (Lemma 10.9, Step 1)

Source: `sections/10b-heights.tex:96-98`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- For the design with one slot at the ambient scale, `⟨f⟩_s` is the mean of the average over the
cells of scale `n`. -/
theorem integral_pglawOne (M : ABKModel d) {n s : ℤ} (D : Design d 1) (hD : D.ambient = n)
    (hD' : D.slot = fun _ ↦ n)
    (hs : n + 2 ≤ s) {f : Mat d → ℝ} (hf : ContDiff ℝ 4 f) (hn : testNorm f ≠ ∞) :
    haveI := neZero_of_model M
    ∫ x, f (x 0 0) ∂pglawOne M D s = ∫ ω, cellAvg (cellIndex d n (s - 2)) (fun y ↦
      f ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure := by
  have := neZero_of_model M
  obtain ⟨a, sl, hle, law⟩ := D
  simp only at hD hD'
  subst hD hD'
  let F : (Fin 1 → Mat d) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun U ↦ f (U 0))
    (hf.continuous.comp (continuous_apply 0)) (testNorm f).toReal fun U ↦ abs_le_testNorm hn (U 0)
  have h1 := pglawOne_integral M ⟨a, fun _ ↦ a, hle, law⟩ (s := s) hs (contDiff_lift hf).continuous
  have h2 := (designAverage_eq_integral_designLaw M ⟨a, fun _ ↦ a, hle, law⟩ s hs F).2
  refine h1.trans (h2.symm.trans ?_)
  unfold designAverage
  congr 1
  funext ω
  refine congrArg _ (funext fun y ↦ ?_)
  have h3 (T : (j : Fin 1) → cellIndex d a a) : latticePt a (T 0 : Fin d → ℤ) = 0 := by
    have h4 : (T 0 : Fin d → ℤ) ∈ ({0} : Set (Fin d → ℤ)) := by
      rw [← Fresh.cellIndex_self_eq_singleton d a]; exact (T 0).2
    rw [Set.mem_singleton_iff.1 h4]
    ext i
    simp [latticePt]
  have h5 (T : (j : Fin 1) → cellIndex d a a)
    : (F fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
      (cube (latticePt a (y : Fin d → ℤ) + latticePt a (T j : Fin d → ℤ)) a) ω) =
      f ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (latticePt a y) a) ω) := by
    change f ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
      (cube (latticePt a (y : Fin d → ℤ) + latticePt a (T 0 : Fin d → ℤ)) a) ω) = _
    rw [h3, add_zero]
  refine (tsum_congr fun T ↦ congrArg _ (h5 T)).trans ?_
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq fun T ↦ law.apply_ne_top T, law.tsum_coe,
    ENNReal.toReal_one, one_mul]

/-- The matrix of a cell of `□_{s-2}` is measurable. -/
theorem aemeasurable_cell (M : ABKModel d) [NeZero d] {n s : ℤ} (hs : n + 2 ≤ s)
    (y : cellIndex d n (s - 2)) :
    AEMeasurable (fun ω ↦ cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω) M.P.toMeasure := by
  have h := gndesc_cell_subset (n := n) (s := s) (x := 0) (y := (y : Fin d → ℤ)) hs (by simp)
  rw [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at h
  exact gndesc_aemeasurable_cubeMatrix M s 0 h.1 h.2

theorem measurable_test {f : Mat d → ℝ} (hf : Continuous f) : Measurable f := by
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  exact hf.measurable

/-- **The start-up scale**: for a function `g` and `n + 2 ≤ s`, the mean of the average of
`g(b⁻¹ 𝔹)` is close to `g(Id)` if `b` is close to one and `E ⨍ |𝔹 - Id|² ≤ c`. -/
theorem startup_le (M : ABKModel d) [NeZero d] {n s : ℤ} (hs : n + 2 ≤ s) {g : Mat d → ℝ}
    (hg : ContDiff ℝ 4 g)
    (hn : testNorm g ≠ ∞) {b t c : ℝ} (hb : |b - 1| ≤ 1 / 4) (ht : 0 < t) (hc : 0 ≤ c)
    (hB : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (c * t ^ 2)) :
    |∫ ω, cellAvg (cellIndex d n (s - 2))
      (fun y ↦ g (b⁻¹ • cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure - g 1| ≤ (testNorm g).toReal * (2 * |b - 1| + (1 + c) * t) := by
  have hfin := finite_cellIndex d n (s - 2)
  have := hfin.fintype
  have hne : Nonempty (cellIndex d n (s - 2)) := ⟨⟨0, crvar2_zero_mem n (s - 2)⟩⟩
  have hcard : (Fintype.card (cellIndex d n (s - 2)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  set Q : ℝ := (testNorm g).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  let B (y : cellIndex d n (s - 2)) (ω : ℤ → ShellField d) : Mat d :=
    cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω
  have hBm (y) : AEMeasurable (B y) M.P.toMeasure := aemeasurable_cell M hs y
  let X (ω : ℤ → ShellField d) : ℝ := cellAvg (cellIndex d n (s - 2)) fun y ↦ matInner (B y ω - 1)
    (B y ω - 1)
  have hXm : AEMeasurable X M.P.toMeasure := gndesc_aemeasurable_cellAvg hfin fun y ↦
    (measurable_test (f := fun A : Mat d ↦ matInner (A - 1) (A - 1))
      (gndesc_continuous_matInner_self.comp (continuous_id.sub continuous_const))).comp_aemeasurable
        (hBm y)
  have hX0 (ω) : 0 ≤ X ω := by
    simp only [X, cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ gndesc_matInner_self_nonneg _) (Nat.cast_nonneg _)
  have hXi : Integrable X M.P.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hXm.aestronglyMeasurable (.of_forall hX0)).1
      (hB.trans_lt ENNReal.ofReal_lt_top).ne
  have hXle : ∫ ω, X ω ∂M.P.toMeasure ≤ c * t ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hXi (.of_forall hX0)]
    exact hB
  let Z (ω : ℤ → ShellField d) : ℝ := cellAvg (cellIndex d n (s - 2)) fun y ↦ g (b⁻¹ • B y ω)
  have hZm : AEMeasurable Z M.P.toMeasure := gndesc_aemeasurable_cellAvg hfin fun y ↦
    (measurable_test (f := fun A : Mat d ↦ g (b⁻¹ • A))
      (hg.continuous.comp (continuous_const_smul _))).comp_aemeasurable (hBm y)
  have hZi : Integrable Z M.P.toMeasure := Integrable.of_bound hZm.aestronglyMeasurable Q
    (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact crvar2_abs_cellAvg_le hfin hQ fun y ↦ abs_le_testNorm hn _)
  rw [abs_le] at hb
  have hpt (ω) : |Z ω - g 1| ≤ Q * (2 * |b - 1| + t) + Q / t * X ω := by
    have e : Z ω - g 1 = (∑ y, (g (b⁻¹ • B y ω) - g 1)) / Fintype.card (cellIndex d n (s - 2)) := by
      simp only [Z, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
        Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp
    have h1 (y : cellIndex d n (s - 2)) : |g (b⁻¹ • B y ω) - g 1| ≤
        Q * (2 * |b - 1| + t) + Q / t * matInner (B y ω - 1) (B y ω - 1) := by
      have h2 := abs_inv_smul_sub_le hg hn (b := b) (by linarith) (by linarith) (B y ω)
      have h3 := abs_sub_le_testNorm hg hn (B y ω) 1
      rw [pgstep_matInner_self]
      set F := MatrixChaos.frobNorm (B y ω - 1)
      have h4 : F ≤ t + F ^ 2 / t := by
        rw [← sub_nonneg, show t + F ^ 2 / t - F = ((F - t / 2) ^ 2 + 3 / 4 * t ^ 2) / t by
          field_simp; ring]
        positivity
      have h5 := mul_le_mul_of_nonneg_left h4 hQ
      calc _ ≤ _ := abs_sub_le _ (g (B y ω)) _
        _ ≤ 2 * |b - 1| * Q + Q * (t + F ^ 2 / t) := add_le_add h2 (h3.trans h5)
        _ = _ := by ring
    have e2 : Q * (2 * |b - 1| + t) + Q / t * X ω =
        (∑ y, (Q * (2 * |b - 1| + t) + Q / t * matInner (B y ω - 1) (B y ω - 1))) /
          Fintype.card (cellIndex d n (s - 2)) := by
      simp only [X, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
        Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
    rw [e, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (Fintype.card (cellIndex d n (s - 2))) : (0 : ℝ) ≤ _), e2]
    exact div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ h1 y))
      (Nat.cast_nonneg _)
  have e3 : ∫ ω, Z ω ∂M.P.toMeasure - g 1 = ∫ ω, (Z ω - g 1) ∂M.P.toMeasure := by
    rw [integral_sub hZi (integrable_const _)]; simp
  change |∫ ω, Z ω ∂M.P.toMeasure - g 1| ≤ _
  rw [e3]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hZi.sub (integrable_const _)).abs
    ((integrable_const _).add (hXi.const_mul _)) hpt).trans ?_)
  rw [integral_add' (integrable_const _) (hXi.const_mul _), show ∫ ω, Q / t *
    X ω ∂M.P.toMeasure = _ from integral_const_mul _ _]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h6 := mul_le_mul_of_nonneg_left hXle (div_nonneg hQ ht.le)
  have e4 : Q / t * (c * t ^ 2) = Q * (c * t) := by field_simp
  rw [e4] at h6
  linarith

end ScalarMultifractal.Typical.Fluctuations
