module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Separable.XVersion.Moment
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Common.KolmogorovQ.Sup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Spatial versions and unit-band suprema

Kolmogorov's criterion gives continuous spatial paths at each time. The
quantitative criterion at time one bounds their oscillation on balls.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

private noncomputable def xversionVec (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun ij => A ij.1 ij.2

private def xversionMat (v : EuclideanSpace ℝ (Fin d × Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => v (i, j)

private theorem xversionVec_continuous : Continuous (xversionVec (d := d)) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun ij =>
    (continuous_apply ij.2).comp (continuous_apply ij.1))

private theorem xversionMat_continuous : Continuous (xversionMat (d := d)) :=
  continuous_matrix fun i j => (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous

private theorem xversionVec_sub (A B : Matrix (Fin d) (Fin d) ℝ) :
    xversionVec A - xversionVec B = xversionVec (A - B) := rfl

private theorem xversionVec_norm (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖xversionVec A‖ = frobNorm A := by
  rw [EuclideanSpace.norm_eq, frobNorm, frob, Matrix.trace]
  congr 1
  simp only [xversionVec, WithLp.ofLp_toLp, Fintype.sum_prod_type, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _

private theorem xversion_lintegral_bound {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (T t : ℝ≥0)
    (h : ∀ x y, Integrable (fun ω => frobNorm (sepChaos hX β t x ω - sepChaos hX β t y ω) ^ q) P ∧
      ∫ ω, frobNorm (sepChaos hX β t x ω - sepChaos hX β t y ω) ^ q ∂P ≤
        C * (min (Real.exp T * ‖x - y‖) 1) ^ q)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ENNReal.ofReal (frobNorm (sepChaos hX β t x ω - sepChaos hX β t y ω) ^ q) ∂P ≤
      ENNReal.ofReal ((C * Real.exp T ^ q) * ‖x - y‖ ^ q) := by
  obtain ⟨hi, hle⟩ := h x y
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal (hle.trans ?_)
  rw [mul_assoc, ← Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (le_min (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) zero_le_one) (min_le_left _ _) hq) hC

/-- The separable chaos has a jointly measurable spatial version at each time whose
spatial paths are continuous for every sample. -/
theorem exists_isJointVersion_continuous (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E', IsJointVersion hX β E' ∧ ∀ t ω, Continuous (E' t ω) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have h (t : ℝ≥0) : ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ,
      Measurable (Function.uncurry fun ω x => Y x ω) ∧
      (∀ ω, Continuous fun x => Y x ω) ∧ ∀ x, Y x =ᵐ[P] sepChaos hX β t x := by
    let q : ℝ := d + 2
    have hq : 2 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) d]
    have hqd : (d : ℝ) < q := by dsimp [q]; linarith
    have hq0 : 0 ≤ q := by linarith
    obtain ⟨C, hC, hM⟩ := integral_frobNorm_rpow_sepChaos_sub_le_on hk₀ σS2 σΩ2 β hq t
    let Z := fun x ω => xversionVec (sepChaos hX β t x ω)
    have hm (x : EuclideanSpace ℝ (Fin d)) : Measurable (Z x) :=
      xversionVec_continuous.measurable.comp (sepChaos hX β t x).measurable
    let M : ℝ≥0 := ⟨C * Real.exp t ^ q, by positivity⟩
    have hbound (x y : EuclideanSpace ℝ (Fin d)) :
        ∫⁻ ω, ‖Z x ω - Z y ω‖ₑ ^ q ∂P ≤ (M : ℝ≥0∞) * edist x y ^ q := by
      have hle := xversion_lintegral_bound hq0 hC hX β t t (hM hX t le_rfl) x y
      have he (A : Matrix (Fin d) (Fin d) ℝ) :
          ‖xversionVec A‖ₑ ^ q = ENNReal.ofReal (frobNorm A ^ q) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0, xversionVec_norm]
      simp_rw [Z, xversionVec_sub, he]
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (x - y)) hq0,
        ← ENNReal.ofReal_mul M.coe_nonneg]
      exact hle
    obtain ⟨Y, hYm, hYc, hYa⟩ := Kolmogorov.exists_continuous_modification_euclidean hm
      (by linarith : 0 < q) hqd (fun _ => ⟨_, fun x _ y _ => hbound x y⟩)
    exact ⟨fun x ω => xversionMat (Y x ω), xversionMat_continuous.measurable.comp hYm,
      fun ω => xversionMat_continuous.comp (hYc ω),
      fun x => (hYa x).mono fun _ he => congrArg xversionMat he⟩
  choose Y hYm hYc hYa using h
  exact ⟨fun t ω x => Y t x ω, ⟨hYm, hYa⟩, hYc⟩

private theorem xversion_unit_sup_high (hk₀ : SatisfiesK2 k₀ 1 φ)
    (σS2 σΩ2 β : ℝ) {p : ℝ} (hp : 2 ≤ p) (hpd : (d : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {hX : IsSepNoise P X σS2 σΩ2 k₀}
        {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      IsJointVersion hX β E → (∀ ω, Continuous (E 1 ω)) → ∀ x r, 0 < r →
        ∫⁻ ω, ⨆ y ∈ Metric.ball x r, ENNReal.ofReal (frobNorm (E 1 ω y - E 1 ω x) ^ p) ∂P ≤
          ENNReal.ofReal (C * r ^ p) := by
  have hmain := KolmogorovQ.lintegral_iSup_dist_rpow_le (n := d)
    (E := EuclideanSpace ℝ (Fin d × Fin d)) (p := p) (α := p - d) (by linarith) (sub_pos.mpr hpd)
  obtain ⟨K, hK⟩ := hmain
  obtain ⟨C, hC, hM⟩ := integral_frobNorm_rpow_sepChaos_sub_le_on hk₀ σS2 σΩ2 β hp 1
  let M := C * Real.exp 1 ^ p
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hp0 : 0 ≤ p := by linarith
  refine ⟨max K 0 * M, mul_nonneg (le_max_right _ _) hM0, ?_⟩
  intro Ω _ P _ X hX E hE hc x r hr
  let Y := fun y ω => xversionVec (E 1 ω y)
  have hm (y : EuclideanSpace ℝ (Fin d)) : Measurable (Y y) :=
    xversionVec_continuous.measurable.comp ((hE.1 1).comp (measurable_id.prodMk measurable_const))
  have he (A B : Matrix (Fin d) (Fin d) ℝ) :
      ‖xversionVec A - xversionVec B‖ₑ ^ p = ENNReal.ofReal (frobNorm (A - B) ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0, xversionVec_sub, xversionVec_norm]
  have hinc (y z : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, ‖Y y ω - Y z ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (M * ‖y - z‖ ^ p) := by
    simp_rw [Y, he]
    rw [lintegral_congr_ae (g := fun ω => ENNReal.ofReal
      (frobNorm (sepChaos hX β 1 y ω - sepChaos hX β 1 z ω) ^ p)) (by
        filter_upwards [hE.2 1 y, hE.2 1 z] with ω hy hz
        exact congrArg₂ (fun A B => ENNReal.ofReal (frobNorm (A - B) ^ p)) hy hz)]
    exact xversion_lintegral_bound hp0 hC hX β 1 1 (hM hX 1 le_rfl) y z
  have heq : (d : ℝ) + (p - d) = p := by ring
  have h := hK P Y M x r hr hm (fun ω => xversionVec_continuous.comp (hc ω))
    (fun y z _ _ => by rw [heq]; exact hinc y z)
  simp only [Y, he, heq] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))

private theorem xversion_rpow_bound {u r p q : ℝ} (hu : 0 ≤ u) (hr : 0 < r)
    (hq : 0 ≤ q) (hqp : q ≤ p) :
    u ^ q ≤ r ^ q + (r ^ q / r ^ p) * u ^ p := by
  have hD : 0 ≤ r ^ q / r ^ p := div_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _)
  rcases le_or_gt u r with h | h
  · exact (Real.rpow_le_rpow hu h hq).trans
      (le_add_of_nonneg_right (mul_nonneg hD (Real.rpow_nonneg hu _)))
  · refine le_trans ?_ (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _))
    have h' := Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).2 h.le) hqp
    rw [div_mul_eq_mul_div]
    rwa [Real.div_rpow hu hr.le, Real.div_rpow hu hr.le, div_le_iff₀ (Real.rpow_pos_of_pos hr q),
      mul_comm, ← mul_div_assoc] at h'

/-- The order-`q` moment of the unit-time oscillation of any spatially continuous
joint version on a ball is at most a constant times the radius to the power `q`. -/
theorem lintegral_iSup_sepChaos_one_sub_le (hk₀ : SatisfiesK2 k₀ 1 φ)
    (σS2 σΩ2 β : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {hX : IsSepNoise P X σS2 σΩ2 k₀}
        {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      IsJointVersion hX β E → (∀ ω, Continuous (E 1 ω)) → ∀ x r, 0 < r →
        ∫⁻ ω, ⨆ y ∈ Metric.ball x r, ENNReal.ofReal (frobNorm (E 1 ω y - E 1 ω x) ^ q) ∂P ≤
          ENNReal.ofReal (C * r ^ q) := by
  let p := max q ((d : ℝ) + 2)
  have hp : 2 ≤ p := (by linarith [Nat.cast_nonneg (α := ℝ) d] : (2 : ℝ) ≤ d + 2).trans
    (le_max_right _ _)
  have hpd : (d : ℝ) < p := (by linarith : (d : ℝ) < d + 2).trans_le (le_max_right _ _)
  obtain ⟨C, hC, hM⟩ := xversion_unit_sup_high hk₀ σS2 σΩ2 β hp hpd
  refine ⟨1 + C, by positivity, ?_⟩
  intro Ω _ P _ X hX E hE hc x r hr
  let D := r ^ q / r ^ p
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let F := fun ω => ⨆ y ∈ Metric.ball x r,
    ENNReal.ofReal (frobNorm (E 1 ω y - E 1 ω x) ^ p)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (r ^ q) + ENNReal.ofReal D * F ω ∂P := by
      apply lintegral_mono
      intro ω
      refine iSup₂_le fun y hy => ?_
      let u := frobNorm (E 1 ω y - E 1 ω x)
      have hu : 0 ≤ u := Real.sqrt_nonneg _
      change ENNReal.ofReal (u ^ q) ≤ _
      apply (ENNReal.ofReal_le_ofReal (xversion_rpow_bound (p := p) hu hr (by linarith) (le_max_left _ _))).trans
      rw [ENNReal.ofReal_add (Real.rpow_nonneg hr.le _) (mul_nonneg hD (Real.rpow_nonneg hu _)),
        ENNReal.ofReal_mul hD]
      apply add_le_add le_rfl (mul_le_mul' le_rfl ?_)
      exact le_iSup₂ (f := fun y (_ : y ∈ Metric.ball x r) =>
        ENNReal.ofReal (frobNorm (E 1 ω y - E 1 ω x) ^ p)) y hy
    _ ≤ ENNReal.ofReal (r ^ q) + ENNReal.ofReal D * ENNReal.ofReal (C * r ^ p) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add le_rfl (mul_le_mul' le_rfl (hM hE hc x r hr))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_add (Real.rpow_nonneg hr.le _)
        (mul_nonneg hD (mul_nonneg hC (Real.rpow_nonneg hr.le _)))]
      congr 1
      dsimp only [D]
      have h := (Real.rpow_pos_of_pos hr p).ne'
      field_simp

end MatrixChaos.Separable
