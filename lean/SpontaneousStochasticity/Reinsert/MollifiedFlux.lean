module

public import Homogenization.Ambient.CoefficientFieldHilbert
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The flux decomposition used before applying the comparison inverse -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory

/-- Decompose the averaged total flux into the clipped comparison flux
and the five terms in sections/05-contraction.tex:325–327.
Here the matrix actions are continuous linear maps on the Euclidean vector
carrier. The same identity with the odd gradient in place of the restored
gradient is used for the even correction. -/
theorem reinsertion_mollified_flux_decomposition {d : ℕ} {X : Type*}
    [MeasurableSpace X] (μ : Measure X)
    (A B K : X → HilbertVec d →L[ℝ] HilbertVec d)
    (S B₀ Btr K₀ : HilbertVec d →L[ℝ] HilbertVec d) (u w : X → HilbertVec d)
    (hu : Integrable u μ) (hw : Integrable w μ)
    (hA : Integrable (fun x => (A x - S) (w x)) μ)
    (hB : Integrable (fun x => (B x - B₀) (w x)) μ)
    (hK : Integrable (fun x => (K x - K₀) (u x)) μ) :
    let U := ∫ x, u x ∂μ
    let W := ∫ x, w x ∂μ
    let J := ∫ x, (A x + B x) (w x) + K x (u x) ∂μ
    J = (S + Btr) W + (K₀ U +
      (∫ x, (K x - K₀) (u x) ∂μ) +
      (∫ x, (A x - S) (w x) ∂μ) +
      (∫ x, (B x - B₀) (w x) ∂μ) +
      (B₀ - Btr) W) := by
  intro U W J
  let c (x : X) := (S + Btr) (w x)
  let a (x : X) := (A x - S) (w x)
  let b (x : X) := (B x - B₀) (w x)
  let k (x : X) := (K x - K₀) (u x)
  let s (x : X) := K₀ (u x)
  let r (x : X) := (B₀ - Btr) (w x)
  have hc : Integrable c μ := (S + Btr).integrable_comp hw
  have hs : Integrable s μ := K₀.integrable_comp hu
  have hr : Integrable r μ := (B₀ - Btr).integrable_comp hw
  calc
    J = ∫ x, c x + (s x + k x + a x + b x + r x) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [c, s, k, a, b, r, add_apply, sub_apply]
        abel
    _ = _ := by
      change Integrable a μ at hA
      change Integrable b μ at hB
      change Integrable k μ at hK
      change (∫ x, (c + (s + k + a + b + r)) x ∂μ) = _
      rw [integral_add' hc ((((hs.add hK).add hA).add hB).add hr),
        integral_add' (((hs.add hK).add hA).add hB) hr,
        integral_add' ((hs.add hK).add hA) hB, integral_add' (hs.add hK) hA, integral_add' hs hK]
      change (∫ x, (S + Btr) (w x) ∂μ) + ((∫ x, K₀ (u x) ∂μ) +
        (∫ x, k x ∂μ) + (∫ x, a x ∂μ) + (∫ x, b x ∂μ) +
        (∫ x, (B₀ - Btr) (w x) ∂μ)) = _
      rw [(S + Btr).integral_comp_comm hw, K₀.integral_comp_comm hu, (B₀ - Btr).integral_comp_comm hw]

end SpontaneousStochasticity.Reinsert
