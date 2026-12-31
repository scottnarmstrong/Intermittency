module

public import MatrixChaos.Fields.Smooth.RadialProfile
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MatrixChaos.Fields.Smooth.Translation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Kernels of the smooth divergence-free Gaussian field

The kernel for component (i) is the skew tensor of the (i)-th coordinate vector and
the gradient of the translated radial potential. Orthogonal invariance of the skew
tensor inner product gives the law symmetries.
-/

public section

open MeasureTheory Set Metric Matrix
open scoped ContDiff InnerProductSpace

namespace MatrixChaos.Fields.Smooth

variable {d : ℕ}

noncomputable abbrev FieldNoise (d : ℕ) :=
  Lp (SkewCoordinates d) 2 (volume : Measure (FieldSpace d))

private noncomputable def skewProfile (u : FieldSpace d) : FieldSpace d → SkewCoordinates d :=
  skewTensor u ∘ radialGradient

private theorem skewProfile_smooth (u : FieldSpace d) : ContDiff ℝ ∞ (skewProfile u) :=
  ContDiff.comp (skewTensor u).contDiff contDiff_radialGradient

private theorem skewProfile_support (u : FieldSpace d) :
    tsupport (skewProfile u) ⊆ closedBall 0 2 :=
  (tsupport_comp_subset (g := skewTensor u) (map_zero _) _).trans radialGradient_support

private theorem skewProfile_cs (u : FieldSpace d) : HasCompactSupport (skewProfile u) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (skewProfile_support u)

/-- The translated skew kernel evaluated by the isonormal process. -/
noncomputable def fieldKernel (u x : FieldSpace d) : FieldNoise d :=
  translateLp (skewProfile_smooth u).continuous (skewProfile_cs u) x

theorem fieldKernel_smooth (u : FieldSpace d) : ContDiff ℝ ∞ (fieldKernel u) := by
  unfold fieldKernel
  exact contDiff_translateLp (skewProfile_smooth u) (skewProfile_cs u)

theorem fieldKernel_ae (u x : FieldSpace d) :
    ⇑(fieldKernel u x) =ᵐ[volume] fun z => skewTensor u (radialGradient (x - z)) := by
  unfold fieldKernel
  exact translateLp_ae_eval (f := skewProfile u) _ _ x

theorem fderiv_fieldKernel_ae (u x v : FieldSpace d) :
    ⇑(fderiv ℝ (fieldKernel u) x v) =ᵐ[volume]
      fun z => skewTensor u (fderiv ℝ radialGradient (x - z) v) := by
  unfold fieldKernel
  refine (fderiv_translateLp_ae ((skewProfile_smooth u).of_le (by simp))
    (skewProfile_cs u) x v).mono fun z hz => ?_
  have hd := (skewTensor u).hasFDerivAt.comp (x - z)
    (contDiff_radialGradient.differentiable (by simp) (x - z)).hasFDerivAt
  rw [hz]
  dsimp only [skewProfile]
  rw [hd.fderiv]
  rfl

theorem fieldKernel_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → FieldSpace d) (x : FieldSpace d) :
    fieldKernel (∑ i ∈ s, c i • u i) x = ∑ i ∈ s, c i • fieldKernel (u i) x := by
  have hswap (a b : FieldSpace d) : skewTensor a b = -skewTensor b a := by
    ext ⟨i, j⟩
    change skewTensor a b (i, j) = -skewTensor b a (i, j)
    simp only [skewTensor_apply]
    ring
  apply Lp.ext
  refine (fieldKernel_ae _ _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm
  have hc (i : ι) : ⇑(c i • fieldKernel (u i) x) =ᵐ[volume]
      fun z => c i • skewTensor (u i) (radialGradient (x - z)) :=
    (Lp.coeFn_smul _ _).trans ((fieldKernel_ae _ _).mono fun _ hz =>
      congrArg (fun v : SkewCoordinates d => c i • v) hz)
  filter_upwards [ae_all_iff.2 (fun i : s => hc i)] with z hz
  rw [Finset.sum_apply]
  calc
    _ = -skewTensor (radialGradient (x - z)) (∑ i ∈ s, c i • u i) := hswap _ _
    _ = ∑ i ∈ s, c i • skewTensor (u i) (radialGradient (x - z)) := by
      simp only [map_sum, map_smul, ← Finset.sum_neg_distrib, ← smul_neg,
        ← hswap _ (radialGradient (x - z))]
    _ = _ := Finset.sum_congr rfl fun i hi => (hz ⟨i, hi⟩).symm

theorem fieldKernel_inner (u v x y : FieldSpace d) :
    ⟪fieldKernel u x, fieldKernel v y⟫_ℝ = ∫ z,
      ⟪skewTensor u (radialGradient (x - z)), skewTensor v (radialGradient (y - z))⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldKernel_ae u x, fieldKernel_ae v y] with z h₁ h₂
  rw [h₁, h₂]

theorem fieldKernel_stationary (u v x y h : FieldSpace d) :
    ⟪fieldKernel u (x + h), fieldKernel v (y + h)⟫_ℝ =
      ⟪fieldKernel u x, fieldKernel v y⟫_ℝ := by
  rw [fieldKernel_inner, fieldKernel_inner]
  let g (z : FieldSpace d) :=
    ⟪skewTensor u (radialGradient (x - z)), skewTensor v (radialGradient (y - z))⟫_ℝ
  calc
    _ = ∫ z, g (z + -h) := integral_congr_ae (Filter.Eventually.of_forall fun z => by
      dsimp only [g]
      rw [show x + h - z = x - (z + -h) by abel,
          show y + h - z = y - (z + -h) by abel])
    _ = _ := integral_add_right_eq_self g (-h)

theorem fieldKernel_rotate (U : FieldSpace d ≃ₗᵢ[ℝ] FieldSpace d) (u v x y : FieldSpace d) :
    ⟪fieldKernel (U u) (U x), fieldKernel (U v) (U y)⟫_ℝ =
      ⟪fieldKernel u x, fieldKernel v y⟫_ℝ := by
  rw [fieldKernel_inner, fieldKernel_inner]
  let g (z : FieldSpace d) :=
    ⟪skewTensor (U u) (radialGradient (U x - z)), skewTensor (U v) (radialGradient (U y - z))⟫_ℝ
  calc
    _ = ∫ z, g (U z) := (U.measurePreserving.integral_comp
      U.toHomeomorph.toMeasurableEquiv.measurableEmbedding g).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun z => by
      dsimp only [g]
      rw [← map_sub U, ← map_sub U, radialGradient_rotate, radialGradient_rotate,
        skewTensor_inner, skewTensor_inner]
      simp only [U.inner_map_map])

theorem fieldKernel_short_range (u v x : FieldSpace d) (hx : 5 ≤ ‖x‖) :
    ⟪fieldKernel u x, fieldKernel v 0⟫_ℝ = 0 := by
  rw [fieldKernel_inner]
  refine integral_eq_zero_of_ae ?_
  exact Filter.Eventually.of_forall fun z => by
    dsimp only [Pi.zero_apply]
    rcases le_or_gt ‖z‖ 2 with hz | hz
    · have h : x - z ∉ tsupport radialGradient := by
        intro hb
        have hle := mem_closedBall_zero_iff.mp (radialGradient_support hb)
        have hnorm := norm_add_le (x - z) z
        rw [sub_add_cancel] at hnorm
        linarith
      rw [image_eq_zero_of_notMem_tsupport h, map_zero, inner_zero_left]
    · have h : (0 : FieldSpace d) - z ∉ tsupport radialGradient := by
        intro hb
        have hle := mem_closedBall_zero_iff.mp (radialGradient_support hb)
        exact hz.not_ge (by simpa only [zero_sub, norm_neg] using hle)
      rw [image_eq_zero_of_notMem_tsupport h, map_zero, inner_zero_right]

theorem fieldKernel_divergence (x : FieldSpace d) :
    ∑ i : Fin d, fderiv ℝ (fieldKernel (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = 0 := by
  apply Lp.ext
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hi (i : Fin d) := fderiv_fieldKernel_ae (EuclideanSpace.single i 1) x
    (EuclideanSpace.single i 1)
  filter_upwards [ae_all_iff.2 hi, Lp.coeFn_zero (E := SkewCoordinates d) (p := 2)
    (μ := (volume : Measure (FieldSpace d)))] with z hz hzero
  rw [Finset.sum_apply, hzero, Pi.zero_apply]
  simp_rw [hz]
  ext ⟨a, b⟩
  let e (i : Fin d) : FieldSpace d := EuclideanSpace.single i 1
  let A := fderiv ℝ radialGradient (x - z)
  have he (i j : Fin d) : e i j = if i = j then 1 else 0 := by
    simp [e, eq_comm]
  change ((∑ i, skewTensor (e i) (A (e i))) : SkewCoordinates d) (a, b) = 0
  rw [show (∑ i, skewTensor (e i) (A (e i)) : SkewCoordinates d) (a, b) =
      ∑ i, skewTensor (e i) (A (e i)) (a, b) from map_sum
      (EuclideanSpace.proj (𝕜 := ℝ) (a, b)) _ _]
  simp only [skewTensor_apply, he, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs := radialGradient_hessian_symm (x - z) (e a) (e b)
  have hb (i : Fin d) : e i = EuclideanSpace.basisFun (Fin d) ℝ i :=
    (EuclideanSpace.basisFun_apply (Fin d) ℝ i).symm
  simp only [hb, EuclideanSpace.inner_basisFun_real] at hs
  exact sub_eq_zero.mpr (by simpa only [A, e, EuclideanSpace.basisFun_apply] using hs)

end MatrixChaos.Fields.Smooth
