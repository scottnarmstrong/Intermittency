module

public import AZCondensed.Slopes.BandRowA2.FreshAverage
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.MeasureTheory.Integral.Prod

/-! The mean of a volume-averaged fresh Dirichlet response. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

private theorem integral_spatialAverage_eq_zero {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) (ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Ω × X → ℝ) (hF : Measurable F) {B : ℝ≥0∞} (hB : B < ⊤)
    (hpt : ∀ t, eLpNorm (fun ω ↦ F (ω, t)) 1 μ ≤ B)
    (hzero : ∀ t, (∫ ω, F (ω, t) ∂μ) = 0) :
    Integrable (fun ω ↦ ∫ t, F (ω, t) ∂ν) μ ∧ (∫ ω, ∫ t, F (ω, t) ∂ν ∂μ) = 0 := by
  have hI : Integrable F (μ.prod ν) := by
    refine ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
    rw [lintegral_prod_symm _ hF.enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : X, B ∂ν := lintegral_mono fun t ↦ by
        have hFt : AEStronglyMeasurable (fun ω ↦ F (ω, t)) μ :=
          (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        exact (eLpNorm_one_eq_lintegral_enorm hFt).symm.trans_le (hpt t)
      _ < ⊤ := by simpa only [lintegral_const, measure_univ, mul_one] using hB
  refine ⟨hI.integral_prod_left, ?_⟩
  rw [← integral_prod _ hI, integral_prod_symm _ hI]
  simp only [hzero, integral_zero]

private theorem oneShellTensor_volumeAverage_centered_entry (M : ABKModel d)
    (z : Vec d) (m r : ℤ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hsub : U ⊆ cube z m) (hvol : volume U ≠ 0)
    (hrep : ∀ j : ShellField d, Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x))
    (hm : ∀ t : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j t))
    (hc : ∀ t : cube z m,
      Integrable (fun ω ↦ oneShellTensorAt z m (ω r) t) M.P.toMeasure ∧
      (∫ ω, oneShellTensorAt z m (ω r) t ∂M.P.toMeasure) = 0)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hpoint : ∀ t : U, eLpNorm (fun ω ↦ matrixOperatorNorm
      (oneShellTensorAt z m (ω r) ⟨t.1, hsub t.2⟩)) 1 M.P.toMeasure ≤ B)
    (i j : Fin d) :
    Integrable (fun ω ↦ volumeAverageMat U (oneShellTensor z m (ω r)) i j) M.P.toMeasure ∧
    (∫ ω, volumeAverageMat U (oneShellTensor z m (ω r)) i j ∂M.P.toMeasure) = 0 := by
  let μ := M.P.toMeasure
  let ν : Measure U := (volume U)⁻¹ • Measure.comap Subtype.val volume
  have hfin : volume U ≠ ⊤ := ((measure_mono hsub).trans_lt
    (Model.cube_isDomain z m).2.1.measure_lt_top).ne
  let : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply hU,
      Set.image_univ, Subtype.range_coe, ENNReal.inv_mul_cancel hvol hfin]⟩
  let f (t : ShellField d × U) :=
    oneShellTensorAt z m t.1 ⟨t.2.1, hsub t.2.2⟩ i j
  let T (t : (ℤ → ShellField d) × U) : ShellField d × U := (t.1 r, t.2)
  let F := f ∘ T
  have hf : Measurable f :=
    measurable_oneShellTensorAt_entry_on_subset z m hsub (fun j ↦ (hrep j).1) hm i j
  have hT : Measurable T := (ShellField.measurable_shellCoordinate r).prodMap measurable_id
  have hF : Measurable F := hf.comp hT
  have hp (t : U) : eLpNorm (fun ω ↦ F (ω, t)) 1 μ ≤ B := by
    have hFt : AEStronglyMeasurable (fun ω ↦ F (ω, t)) μ :=
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact (eLpNorm_mono_real hFt (fun ω ↦ abs_entry_le_matrixOperatorNorm
      (oneShellTensorAt z m (ω r) ⟨t.1, hsub t.2⟩) i j)).trans (hpoint t)
  have he : (fun ω : ℤ → ShellField d ↦ volumeAverageMat U (oneShellTensor z m (ω r)) i j) =
      fun ω ↦ ∫ t, F (ω, t) ∂ν := funext fun ω ↦
    oneShellTensor_volumeAverage_entry_eq_integral z m (ω r) hU hsub (hrep (ω r)).2 i j
  have hzero (t : U) : (∫ ω, F (ω, t) ∂μ) = 0 := by
    let E : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have ht := hc ⟨t.1, hsub t.2⟩
    change (∫ ω, E (oneShellTensorAt z m (ω r) ⟨t.1, hsub t.2⟩) ∂μ) = 0
    exact (E.integral_comp_comm ht.1).trans ((congrArg E ht.2).trans (map_zero E))
  have h := integral_spatialAverage_eq_zero μ ν F hF hB hp hzero
  rw [he]
  exact h

/-- Every entry of a fresh pair matrix has the mean of the corresponding entry
of the identity. -/
theorem freshPairMatrix_integral_entry_of_shell_moments (M : ABKModel d)
    (z y : Vec d) (m L : ℤ) (hLm : L ≤ m) (hsub : cube y (L - 2) ⊆ cube z m)
    (hdec : ∀ ω, freshTensor M z m (m - L).toNat ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M (m - ((m - L).toNat : ℤ)))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - ((m - L).toNat : ℤ)) m, oneShellTensor z m (ω k) x))
    (hrep : ∀ j : ShellField d, Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x))
    (hm : ∀ t : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j t))
    (hc : ∀ r ∈ Finset.Ioc L m, ∀ t : cube z m,
      Integrable (fun ω ↦ oneShellTensorAt z m (ω r) t) M.P.toMeasure ∧
      (∫ ω, oneShellTensorAt z m (ω r) t ∂M.P.toMeasure) = 0)
    (B : ℤ → ℝ≥0∞) (hB : ∀ r ∈ Finset.Ioc L m, B r < ⊤)
    (hpoint : ∀ r ∈ Finset.Ioc L m, ∀ t : cube y (L - 2), eLpNorm (fun ω ↦ matrixOperatorNorm
      (oneShellTensorAt z m (ω r) ⟨t.1, hsub t.2⟩)) 1 M.P.toMeasure ≤ B r)
    (i j : Fin d) :
    Integrable (fun ω ↦ freshPairMatrix M z y m L ω i j) M.P.toMeasure ∧
    (∫ ω, freshPairMatrix M z y m L ω i j ∂M.P.toMeasure) = (1 : Mat d) i j := by
  let U := cube y (L - 2)
  have hU : MeasurableSet U := (Model.cube_isDomain y (L - 2)).1.measurableSet
  have hvol : volume U ≠ 0 := by
    have ht := Prelim.volume_cube_toReal y (L - 2)
    change (volume U).toReal = _ at ht
    exact (ENNReal.toReal_pos_iff.mp (by rw [ht]; positivity)).1.ne'
  have hg : m - ((m - L).toNat : ℤ) = L := by omega
  let X (r : ℤ) (ω : ℤ → ShellField d) := volumeAverageMat U (oneShellTensor z m (ω r)) i j
  let P := M.P.toMeasure
  have hr (r : ℤ) (hr : r ∈ Finset.Ioc L m) :
      Integrable (X r) P ∧ (∫ ω, X r ω ∂P) = 0 :=
    oneShellTensor_volumeAverage_centered_entry M z m r hU hsub hvol hrep hm (hc r hr)
      (hB r hr) (hpoint r hr) i j
  have he (ω : ℤ → ShellField d) : freshPairMatrix M z y m L ω i j =
      (1 : Mat d) i j + (sigmaBar M L)⁻¹ * ∑ r ∈ Finset.Ioc L m, X r ω := by
    rw [freshPairMatrix, freshTensor_volumeAverage_eq_sum M z m _ ω hsub (hdec ω), hg]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, X, U]
  simp_rw [he]
  have hi := integrable_finsetSum _ (fun r hr' ↦ (hr r hr').1)
  refine ⟨(integrable_const _).add (hi.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun r hr' ↦ (hr r hr').1), Finset.sum_eq_zero (fun r hr' ↦ (hr r hr').2)]
  simp

end AZCondensed.Slopes
