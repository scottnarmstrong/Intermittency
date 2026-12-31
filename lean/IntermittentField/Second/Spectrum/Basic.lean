module

public import IntermittentField.Second.Spectrum.Cov

import Mathlib.Probability.Independence.Integration
import AnomalousScaling.Model.Core.Facts

/-!
# The covariance `𝖪` of one shell: symmetries, support, continuity (`sections/10-second.tex:91-92`)

For `μ₀` the law of the shell `j₀` of an `ABKModel`:
* `sospec_cov_translate`: `E[J(z)J(w)] = 𝖪(z - w)` (stationarity, (J1));
* `sospec_K_support`: `𝖪(z) = 0` for `|z| ≥ √d` (range of dependence and mean zero);
* `sospec_K_rot`: the `O(d)`-equivariance of `𝖪`; `sospec_K_neg`: `𝖪` is even; `sospec_K_swap`:
  `𝖪_{lc,ab} = 𝖪_{ab,lc}`; `sospec_K_skew_*`: antisymmetry of the entries;
* `sospec_K_continuous`, `sospec_K_compactSupport`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField
variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

theorem sospec_stationary (z : Vec d) : μ₀.map (ShellField.translate z) = μ₀ := by
  have := M.J1.stationary z
  rw [← hlaw]
  simpa [ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map] using this

theorem sospec_cov_translate (z w : Vec d) (a b l c : Fin d) :
    ∫ j, j z a b * j w l c ∂μ₀ = sospecK μ₀ a b l c (z - w) := by
  unfold sospecK
  have hF : AEStronglyMeasurable (fun j : ShellField d ↦ j (z - w) a b * j 0 l c)
      (μ₀.map (ShellField.translate w)) :=
    ((ShellField.measurable_eval_entry _ a b).mul
      (ShellField.measurable_eval_entry _ l c)).aestronglyMeasurable
  have := integral_map (μ := μ₀) (ShellField.measurable_translate w).aemeasurable hF
  rw [sospec_stationary hlaw w] at this
  rw [this]
  simp [ShellField.translate_apply]


omit hlaw in
theorem sospec_entry_mean (x : Vec d) (a b : Fin d) : ∫ ω, ω 0 x a b ∂M.P.toMeasure = 0 := by
  have hi := M.J1.integrable x
  have h : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Mat d}, Integrable X μ →
      ∫ ω, X ω a b ∂μ = (∫ ω, X ω ∂μ) a b := fun hX ↦
    ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.integral_comp_comm hX)
  rw [h hi, M.J1.mean_zero x]
  rfl

omit hlaw in
private theorem sospec_indep_entries (hs : PointRangeDependence M) {z w : Vec d}
    (hz : Real.sqrt d ≤ Book.Ch02.vecNorm (z - w)) (a b l c : Fin d) :
    IndepFun (fun ω : ℤ → ShellField d ↦ ω 0 z a b) (fun ω ↦ ω 0 w l c) M.P.toMeasure := by
  have hind := hs {z} {w} (measurableSet_singleton _) (measurableSet_singleton _)
    (by simpa using hz)
  have key : ∀ (x : Vec d) (a b : Fin d), (⨆ y ∈ ({x} : Set (Vec d)),
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance) ≥
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x a b) inferInstance := by
    intro x a b
    have h1 : MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x a b) inferInstance =
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x)
          (MeasurableSpace.comap (fun A : Mat d ↦ A a b) inferInstance) := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [h1]
    refine le_trans (MeasurableSpace.comap_mono ((measurable_pi_apply b).comp (measurable_pi_apply a) : Measurable fun A : Mat d ↦ A a b).comap_le) ?_
    refine le_iSup₂_of_le x rfl le_rfl
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind (key z a b)) (key w l c)

theorem sospec_K_support {z : Vec d} (hz : Real.sqrt d ≤ Book.Ch02.vecNorm z) (hs : PointRangeDependence M)
    (a b l c : Fin d) : sospecK μ₀ a b l c z = 0 := by
  unfold sospecK
  rw [← hlaw, integral_map (measurable_pi_apply 0).aemeasurable
    ((ShellField.measurable_eval_entry _ a b).mul
      (ShellField.measurable_eval_entry _ l c)).aestronglyMeasurable]
  have := IndepFun.integral_mul_eq_mul_integral (sospec_indep_entries hs (z := z) (w := 0) (by simpa using hz) a b l c)
    ((ShellField.measurable_eval_entry z a b).comp (measurable_pi_apply 0)).aestronglyMeasurable
    ((ShellField.measurable_eval_entry 0 l c).comp (measurable_pi_apply 0)).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this, sospec_entry_mean]
  simp


omit hlaw in
private theorem sospec_conj_entry (R : Mat d) (j : ShellField d) (x : Vec d) (a b : Fin d) :
    conjShell (matTranspose R) j x a b =
      ∑ a', ∑ b', R a a' * j ((matTranspose R).mulVec x) a' b' * R b b' := by
  show (matTranspose (matTranspose R) * j ((matTranspose R).mulVec x) * matTranspose R) a b = _
  simp only [matTranspose, Matrix.transpose_transpose, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]


omit hlaw in
theorem sospec_integral_sum4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin d → Fin d → Fin d → Fin d → α → ℝ} (hf : ∀ a b l c, Integrable (f a b l c) μ) :
    ∫ j, ∑ a, ∑ b, ∑ l, ∑ c, f a b l c j ∂μ = ∑ a, ∑ b, ∑ l, ∑ c, ∫ j, f a b l c j ∂μ := by
  rw [integral_finsetSum _ fun a _ ↦ ?_]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ ?_]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ ?_]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_finsetSum _ fun c _ ↦ hf a b l c]
      · exact integrable_finsetSum _ fun c _ ↦ hf a b l c
    · exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun c _ ↦ hf a b l c
  · exact integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun c _ ↦ hf a b l c

theorem sospec_K_rot (hR : IsRotationInvariant M) {R : Mat d}
    (hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a b l c : Fin d) (z : Vec d) :
    sospecK μ₀ a b l c z = ∑ a', ∑ b', ∑ l', ∑ c', R a a' * R b b' * R l l' * R c c' *
      sospecK μ₀ a' b' l' c' ((matTranspose R).mulVec z) := by
  have hmap : μ₀.map (conjShell (matTranspose R)) = μ₀ := by
    have := hR R hRo
    rw [← hlaw]
    simpa [ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map] using this
  have hF : AEStronglyMeasurable (fun j : ShellField d ↦ j z a b * j 0 l c) (μ₀.map (conjShell (matTranspose R))) :=
    ((ShellField.measurable_eval_entry _ a b).mul
      (ShellField.measurable_eval_entry _ l c)).aestronglyMeasurable
  unfold sospecK
  have := integral_map (measurable_conjShell _).aemeasurable hF
  rw [hmap] at this
  rw [this]
  have key : ∀ x : ShellField d,
      conjShell (matTranspose R) x z a b * conjShell (matTranspose R) x 0 l c =
        ∑ a', ∑ b', ∑ l', ∑ c', R a a' * R b b' * R l l' * R c c' *
          (x ((matTranspose R).mulVec z) a' b' * x 0 l' c') := by
    intro x
    simp only [sospec_conj_entry, Matrix.mulVec_zero, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun l' _ ↦
      Finset.sum_congr rfl fun c' _ ↦ ?_
    ring
  simp only [key]
  rw [sospec_integral_sum4 fun a' b' l' c' ↦ (sospec_integrable_mul hlaw _ _ a' b' l' c').const_mul _]
  simp only [integral_const_mul]


theorem sospec_K_neg (hR : IsRotationInvariant M) (a b l c : Fin d) (z : Vec d) :
    sospecK μ₀ a b l c (-z) = sospecK μ₀ a b l c z := by
  have hRo : (-1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp
  rw [sospec_K_rot hlaw hR hRo a b l c z]
  simp [matTranspose, Matrix.one_apply, Matrix.neg_mulVec]

omit hlaw in
theorem sospec_K_skew_left (a b l c : Fin d) (z : Vec d) :
    sospecK μ₀ b a l c z = - sospecK μ₀ a b l c z := by
  unfold sospecK
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun j ↦ ?_)
  simp [ShellField.skew_entry j z a b]


theorem sospec_K_swap (hR : IsRotationInvariant M) (a b l c : Fin d) (z : Vec d) :
    sospecK μ₀ l c a b z = sospecK μ₀ a b l c z := by
  have h := sospec_cov_translate hlaw 0 z a b l c
  rw [zero_sub, sospec_K_neg hlaw hR] at h
  rw [← h]
  simp only [sospecK, mul_comm]


theorem sospec_K_continuous (a b l c : Fin d) : Continuous (sospecK μ₀ a b l c) := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  obtain ⟨G, hG, hb⟩ := sospec_dominator M (‖z₀‖ + 1)
  rw [hlaw] at hG hb
  refine continuousAt_of_dominated (bound := fun j ↦ G j * G j) ?_ ?_ (hG.integrable_mul hG) ?_
  · exact Filter.Eventually.of_forall fun z ↦ ((ShellField.measurable_eval_entry z a b).mul
      (ShellField.measurable_eval_entry 0 l c)).aestronglyMeasurable
  · have : ∀ᶠ z in nhds z₀, ‖z‖ ≤ ‖z₀‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
      have := norm_le_norm_add_norm_sub' z z₀
      rw [mem_ball_iff_norm] at hz
      linarith
    filter_upwards [this] with z hz
    filter_upwards [hb] with j hj
    have h1 := (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans (hj z hz).1
    have h2 := (Book.Ch02.abs_entry_le_matrixOperatorNorm _ l c).trans
      (hj 0 (by simp; positivity)).1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · refine Filter.Eventually.of_forall fun j ↦ ?_
    exact (((ShellField.contDiff_two j).continuous.matrix_elem a b).mul continuous_const).continuousAt


omit hlaw in
theorem sospec_norm_le_vecNorm (z : Vec d) : ‖z‖ ≤ Book.Ch02.vecNorm z := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 z) i

theorem sospec_K_compactSupport (hs : PointRangeDependence M) (a b l c : Fin d) :
    HasCompactSupport (sospecK μ₀ a b l c) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (Real.sqrt d)) fun z hz ↦
    sospec_K_support hlaw (by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact hz.le.trans (sospec_norm_le_vecNorm z)) hs a b l c

end IntermittentField
