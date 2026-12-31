module

public import AZCondensed.Defs.Interface.FreshTensorAt
public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import Algsuperdiff.Section3.Cutoff.ShellIndependence
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import AZCondensed.Slopes.BandRowA.DeletionMoments
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! Spatial averaging of the fresh shell representation. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

private theorem shell_entry_integrable (z : Vec d) (m : ℤ) (j : ShellField d)
    (i k : Fin d) : IntegrableOn (fun x ↦ oneShellTensor z m j x i k) (cube z m) := by
  let : IsFiniteMeasure (volume.restrict (cube z m)) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  unfold oneShellTensor
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
    (Lp.memLp _)).integrable one_le_two

theorem oneShellTensor_volumeAverage_entry_eq_integral (z : Vec d) (m : ℤ) (j : ShellField d)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hsub : U ⊆ cube z m)
    (hrep : ∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x)
    (i k : Fin d) :
    volumeAverageMat U (oneShellTensor z m j) i k =
      ∫ x : U, oneShellTensorAt z m j ⟨x.1, hsub x.2⟩ i k
        ∂((volume U)⁻¹ • Measure.comap Subtype.val volume) := by
  let τ : Measure U := Measure.comap Subtype.val volume
  have he : (fun x : U ↦ oneShellTensorAt z m j ⟨x.1, hsub x.2⟩ i k) =ᵐ[τ]
      (fun x : U ↦ oneShellTensor z m j x.1 i k) := by
    have H := (ae_restrict_iff_subtype hU).1 (ae_restrict_of_ae_restrict_of_subset hsub hrep)
    filter_upwards [H] with x hx
    exact congrFun (congrFun (hx (hsub x.2)) i) k
  rw [integral_smul_measure, ENNReal.toReal_inv, integral_congr_ae he]
  exact congrArg ((volume U).toReal⁻¹ * ·)
    (integral_subtype_comap hU (fun x ↦ oneShellTensor z m j x i k)).symm

theorem measurable_oneShellTensorAt_entry_on_subset (z : Vec d) (m : ℤ)
    {U : Set (Vec d)} (hsub : U ⊆ cube z m)
    (hc : ∀ j : ShellField d, Continuous (oneShellTensorAt z m j))
    (hm : ∀ x : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x))
    (i k : Fin d) :
    Measurable (fun t : ShellField d × U ↦ oneShellTensorAt z m t.1 ⟨t.2.1, hsub t.2.2⟩ i k) := by
  let e (x : U) : cube z m := ⟨x.1, hsub x.2⟩
  let f (x : U) (j : ShellField d) : ℝ := oneShellTensorAt z m j (e x) i k
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let E : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
  have hc' (j : ShellField d) : Continuous (fun x : U ↦ f x j) :=
    E.continuous.comp ((hc j).comp he)
  have hm' (x : U) : Measurable (f x) := E.continuous.measurable.comp (hm (e x))
  have h : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable hc' hm'
  have hs : Measurable (Prod.swap : ShellField d × U → U × ShellField d) := measurable_swap
  change Measurable (Function.uncurry f ∘ Prod.swap)
  exact h.comp hs

omit [NeZero d] in
private theorem shellAverage_operatorNorm_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Mat d} (hX : Measurable X) {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ i j, eLpNorm (fun ω ↦ X ω i j) (ENNReal.ofReal q) μ ≤ B) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (X ω)) (ENNReal.ofReal q) μ ≤
      (d : ℝ≥0∞) ^ 2 * B := by
  classical
  let F (i j : Fin d) (ω : Ω) : ℝ := |X ω i j|
  have hm (i j : Fin d) : Measurable (fun ω ↦ X ω i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hX)
  have he (ω : Ω) : matrixOperatorNorm (X ω) ≤ (∑ i, ∑ j, F i j) ω := by
    simpa only [F, Finset.sum_apply, matrixOperatorNorm_zero, Matrix.zero_apply, sub_zero, zero_add]
      using matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries (X ω) 0
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  calc
    _ ≤ eLpNorm (∑ i, ∑ j, F i j) (ENNReal.ofReal q) μ := eLpNorm_mono_real
      (ShellField.continuous_matrixOperatorNorm.measurable.comp hX).aestronglyMeasurable
      (fun ω ↦ (Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)).trans_le (he ω))
    _ ≤ ∑ i : Fin d, eLpNorm (∑ j, F i j) (ENNReal.ofReal q) μ :=
      eLpNorm_sum_le hq'
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, B := by
      refine Finset.sum_le_sum fun i _ ↦ (eLpNorm_sum_le hq').trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact (eLpNorm_norm _ (hm i j).aestronglyMeasurable).trans_le (hB i j)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      pow_two, mul_assoc]

/-- The spatial average is measurable in the supplied shell, and its moment
is bounded in terms of the uniform pointwise moments on the averaging set. -/
theorem oneShellTensor_average_bound_of_pointwise (M : ABKModel d) (z : Vec d) (m k : ℤ)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hsub : U ⊆ cube z m)
    (hvol : volume U ≠ 0)
    (hrep : ∀ j : ShellField d, Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x))
    (hm : ∀ x : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x))
    (q : ℝ) (hq : 1 ≤ q) (B : ℝ≥0∞)
    (hB : ∀ x : U, eLpNorm (fun ω ↦ matrixOperatorNorm
      (oneShellTensorAt z m (ω k) ⟨x.1, hsub x.2⟩)) (ENNReal.ofReal q) M.P.toMeasure ≤ B) :
    Measurable (fun j : ShellField d ↦ volumeAverageMat U (oneShellTensor z m j)) ∧
    eLpNorm (fun ω ↦ matrixOperatorNorm (volumeAverageMat U (oneShellTensor z m (ω k))))
      (ENNReal.ofReal q) M.P.toMeasure ≤ (d : ℝ≥0∞) ^ 2 * B := by
  let ν : Measure U := (volume U)⁻¹ • Measure.comap Subtype.val volume
  have hfin : volume U ≠ ⊤ := ((measure_mono hsub).trans_lt
    (Model.cube_isDomain z m).2.1.measure_lt_top).ne
  let : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply hU,
      Set.image_univ, Subtype.range_coe, ENNReal.inv_mul_cancel hvol hfin]⟩
  let F (i l : Fin d) (t : ShellField d × U) :=
    oneShellTensorAt z m t.1 ⟨t.2.1, hsub t.2.2⟩ i l
  have hF (i l : Fin d) : Measurable (F i l) :=
    measurable_oneShellTensorAt_entry_on_subset z m hsub (fun j ↦ (hrep j).1) hm i l
  have hav (j : ShellField d) (i l : Fin d) :
      volumeAverageMat U (oneShellTensor z m j) i l = ∫ x, F i l (j, x) ∂ν :=
    oneShellTensor_volumeAverage_entry_eq_integral z m j hU hsub (hrep j).2 i l
  have hmav : Measurable (fun j : ShellField d ↦ volumeAverageMat U (oneShellTensor z m j)) := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_pi_iff.2
    intro l
    have hI : Measurable (fun j ↦ ∫ x, F i l (j, x) ∂ν) :=
      (hF i l).stronglyMeasurable.integral_prod_right'.measurable
    exact (funext fun j ↦ hav j i l).symm ▸ hI
  refine ⟨hmav, shellAverage_operatorNorm_bound
    (hmav.comp (ShellField.measurable_shellCoordinate k)) hq (fun i l ↦ ?_)⟩
  let G (t : (ℤ → ShellField d) × U) := F i l (t.1 k, t.2)
  have hG : Measurable G := (hF i l).comp
    ((ShellField.measurable_shellCoordinate k).prodMap measurable_id)
  have hGb (x : U) : eLpNorm (fun ω ↦ G (ω, x)) (ENNReal.ofReal q) M.P.toMeasure ≤ B :=
    (eLpNorm_mono_real ((hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun ω ↦ abs_entry_le_matrixOperatorNorm (oneShellTensorAt z m (ω k)
        ⟨x.1, hsub x.2⟩) i l)).trans (hB x)
  have hnorm := eLpNorm_spatial_average_le M.P.toMeasure ν G hG hq hGb
  have heq : (fun ω : ℤ → ShellField d ↦ volumeAverageMat U (oneShellTensor z m (ω k)) i l) =
      fun ω ↦ ∫ x, G (ω, x) ∂ν := funext fun ω ↦ hav (ω k) i l
  change eLpNorm (fun ω : ℤ → ShellField d ↦
    volumeAverageMat U (oneShellTensor z m (ω k)) i l) (ENNReal.ofReal q) M.P.toMeasure ≤ B
  rw [heq]
  exact hnorm

/-- Spatially averaged shell decomposition, for any measurable subset of the
parent. Linearity of integration applies to weak gradients in the finite sum. -/
theorem freshTensor_volumeAverage_eq_sum (M : ABKModel d) (z : Vec d) (m : ℤ)
    (g : ℕ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : U ⊆ cube z m)
    (he : freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) :
    volumeAverageMat U (freshTensor M z m g ω) =
      (sigmaBar M (m - g))⁻¹ • ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m,
        volumeAverageMat U (oneShellTensor z m (ω k)) := by
  ext i j
  have he' := (ae_restrict_of_ae_restrict_of_subset hU he).mono
    (fun x hx ↦ congrFun (congrFun hx i) j)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at he' ⊢
  unfold volumeAverageMat volumeAverage
  rw [integral_congr_ae he', integral_const_mul, integral_finsetSum _
    (fun k _ ↦ (shell_entry_integrable z m (ω k) i j).mono_set hU), mul_left_comm, Finset.mul_sum]

/-- Measurability in any shell block carrying the supplied coordinates of the
fresh forcing. This also applies when one of the coordinates is constant. -/
theorem freshPairMatrix_measurable_of_shellCoordinates (M : ABKModel d) (z y : Vec d)
    (m L : ℤ) (hLm : L ≤ m) (hU : cube y (L - 2) ⊆ cube z m)
    (a : (ℤ → ShellField d) → ℤ → ShellField d) (I : Set ℤ)
    (ha : ∀ k ∈ Finset.Ioc L m, Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ a ω k))
    (havg : Measurable (fun j : ShellField d ↦ volumeAverageMat (cube y (L - 2)) (oneShellTensor z m j)))
    (hdec : ∀ ω, freshTensor M z m (m - L).toNat ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M (m - ((m - L).toNat : ℤ)))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - ((m - L).toNat : ℤ)) m, oneShellTensor z m (ω k) x)) :
    Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ freshPairMatrix M z y m L (a ω)) := by
  have hg : m - ((m - L).toNat : ℤ) = L := by omega
  have he (ω : ℤ → ShellField d) : freshPairMatrix M z y m L (a ω) =
      1 + (sigmaBar M L)⁻¹ • ∑ k ∈ Finset.Ioc L m,
        volumeAverageMat (cube y (L - 2)) (oneShellTensor z m (a ω k)) := by
    unfold freshPairMatrix
    rw [freshTensor_volumeAverage_eq_sum M z m _ _ hU (hdec (a ω)), hg]
  simp_rw [he]
  let _ : MeasurableSpace (ℤ → ShellField d) := Cutoff.shellIndexSigma I
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  refine measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun k hk ↦ ?_))
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (havg.comp (ha k hk)))

end AZCondensed.Slopes
