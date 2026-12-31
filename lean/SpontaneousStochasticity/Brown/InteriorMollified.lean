module

public import SpontaneousStochasticity.Brown.Mollification
public import SpontaneousStochasticity.Brown.MollifyApprox
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-!
# The shifted equation for the mollified representatives

The weak equation is unchanged by replacing its value representative on the
cube. Convolution of the shifted load then gives the classical equation at
every point whose mollifier support lies in the cube.
-/

public section

namespace SpontaneousStochasticity.Brown

open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open DivergenceFormProcess.Form Homogenization MeasureTheory Set Metric
open scoped ENNReal Convolution

variable {d : ℕ} {Q : Set (Vec d)}

theorem brownianMollify_shifted_equation (hQ : IsOpen Q)
    {sigma lam : ℝ} {w f : Vec d → ℝ} {u : H1Function Q}
    (hu : IsScalarForcedWeakSolution (fun _ => sigma • (1 : Mat d)) Q
      (fun x => f x - lam * u.toFun x) u)
    (hw : u.toFun =ᵐ[volume.restrict Q] w)
    (hfI : LocallyIntegrable (Q.indicator f) volume)
    (hwI : LocallyIntegrable (Q.indicator w) volume)
    (δ : Set.Ioi (0 : ℝ)) (n : ℕ) (x : Vec d)
    (hx : closedBall x δ.1 ⊆ Q) :
    lam * brownianMollify δ n (Q.indicator w) x -
      sigma * euclideanCoordLaplacian (brownianMollify δ n (Q.indicator w)) x =
      brownianMollify δ n (Q.indicator f) x := by
  let b := brownianMollifier (d := d) δ n
  let K := b.normed volume
  have hc : HasCompactSupport K := b.hasCompactSupport_normed
  have hs : ContDiff ℝ (⊤ : ℕ∞) K := b.contDiff_normed
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hWeak := hu.congr_datum (g' := fun y => f y - lam * w y)
    (hw.mono fun y hy => by
      change f y - lam * w y = f y - lam * u.toFun y
      rw [hy])
  have hSupp : tsupport (fun y : Vec d => K (x - y)) ⊆ Q := by
    refine (tsupport_comp_const_sub_subset_closedBall ?_ x).trans hx
    change tsupport (b.normed volume) ⊆ _
    rw [b.tsupport_normed_eq]
    exact closedBall_subset_closedBall (brownianMollifier_rOut_le δ n)
  have he := brownian_mollify_scalar_weak hQ hWeak hs hc x hSupp
  have hrep : Q.indicator u.toFun =ᵐ[volume] Q.indicator w :=
    (ae_eq_restrict_iff_indicator_ae_eq hQ.measurableSet).1 hw
  change sigma * euclideanCoordLaplacian (K ⋆[L, volume] Q.indicator u.toFun) x =
    - (K ⋆[L, volume] Q.indicator (fun y => f y - lam * w y)) x at he
  rw [convolution_congr L Filter.EventuallyEq.rfl hrep] at he
  have hind : Q.indicator (fun y => f y - lam * w y) =
      Q.indicator f + (-lam) • Q.indicator w := by
    funext y
    by_cases hy : y ∈ Q
    · simp [hy, sub_eq_add_neg, Pi.smul_apply, smul_eq_mul]
    · simp [hy, Pi.smul_apply]
  have hF : ConvolutionExistsAt K (Q.indicator f) x L volume :=
    hc.convolutionExists_left (L := L) hs.continuous hfI x
  have hW : ConvolutionExistsAt K ((-lam) • Q.indicator w) x L volume :=
    hc.convolutionExists_left (L := L) hs.continuous (hwI.smul _) x
  rw [hind, hF.distrib_add hW, convolution_smul] at he
  change sigma * euclideanCoordLaplacian (brownianMollify δ n (Q.indicator w)) x =
    -(brownianMollify δ n (Q.indicator f) x + (-lam) *
      brownianMollify δ n (Q.indicator w) x) at he
  linarith only [he]

end SpontaneousStochasticity.Brown
