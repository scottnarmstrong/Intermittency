module

public import SpontaneousStochasticity.Omit.SpatialTriangle
public import SpontaneousStochasticity.Omit.BoxAverage
import Algsuperdiff.Section4.Provider.Homogenization.HomMollifyLipschitz
import Mathlib.MeasureTheory.Function.L2Space

/-! # The three contributions to the moving-average gradient -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Interfaces.Energy
open Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem omission_moving_gradient_split {d : ℕ} (e p : Vec d)
    (F G : HilbertVec d) (B : Fin d → HilbertVec d) :
    HilbertVec.ofVec (e + F.toVec - ∑ i, p i • (basisVec i + (B i).toVec)) =
      (F - G) + (HilbertVec.ofVec e + G - HilbertVec.ofVec p) - ∑ i, p i • B i := by
  let T := (HilbertVec.continuousLinearEquivVec d).symm.toLinearEquiv.toLinearMap
  have H (a : Vec d) : T a = HilbertVec.ofVec a := rfl
  have hcancel (y : HilbertVec d) : T y.toVec = y :=
    (HilbertVec.continuousLinearEquivVec d).symm_apply_apply _
  have hp : (∑ i, p i • basisVec i) = p :=
    (Algsuperdiff.Section4.Provider.Homogenization.eq_sum_smul_basisVec p).symm
  have he : (∑ i, p i • (basisVec i + (B i).toVec)) = p + ∑ i, p i • (B i).toVec := by
    simp only [smul_add, Finset.sum_add_distrib, hp]
  rw [he, ← H, map_sub, map_add, map_add, hcancel, map_sum]
  simp only [hcancel, H]
  abel

private theorem omission_moving_spatial_sum {d : ℕ} {U : Set (Vec d)} {ι E : Type*}
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Vec d → E} {B : ι → Vec d → E} (p : ι → ℝ)
    (hX : MemLp X 2 (volume.restrict U)) (hY : MemLp Y 2 (volume.restrict U))
    (hB : ∀ i, MemLp (B i) 2 (volume.restrict U)) :
    let Z : Vec d → E := fun x => ∑ i, p i • B i x
    normalizedL2On U (fun x => ‖X x + Y x + -Z x‖) ≤
      normalizedL2On U (fun x => ‖X x‖) + normalizedL2On U (fun x => ‖Y x‖) +
        ∑ i, |p i| * normalizedL2On U (fun x => ‖B i x‖) := by
  intro Z
  have hZ : MemLp Z 2 (volume.restrict U) :=
    memLp_finsetSum _ (fun i _ => (hB i).const_smul _)
  have h₁ := omission_spatial_norm_add_le (f := X + Y) (g := -Z) (hX.add hY) hZ.neg
  have h₂ := omission_spatial_norm_add_le (f := X) (g := Y) hX hY
  have h₃ := omission_spatial_norm_sum_le (U := U) Finset.univ p B (fun i _ => hB i)
  have h₁' : normalizedL2On U (fun x => ‖X x + Y x + -Z x‖) ≤
      normalizedL2On U (fun x => ‖X x + Y x‖) + normalizedL2On U (fun x => ‖Z x‖) := by
    simpa only [Pi.add_apply, Pi.neg_apply, norm_neg] using h₁
  exact h₁'.trans (add_le_add h₂ h₃)

/-- The spatial norm of the moving-average gradient is bounded by the
box comparison, the comparison oscillation, and the slope-weighted
base-cutoff projection errors, with the three signs of the expansion. -/
theorem omission_moving_gradient_bound {d : ℕ} {U : Set (Vec d)}
    (grad : Vec d → Vec d) (e p : Vec d) (F G : Vec d → HilbertVec d)
    (B : Fin d → Vec d → HilbertVec d)
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hB : ∀ i, MemLp (B i) 2 (volume.restrict U))
    [IsFiniteMeasure (volume.restrict U)]
    (hgrad : grad =ᵐ[volume.restrict U] fun x =>
      e + (F x).toVec - ∑ i, p i • (basisVec i + (B i x).toVec)) :
    normalizedL2On U (fun x => ‖HilbertVec.ofVec (grad x)‖) ≤
      normalizedL2On U (fun x => ‖F x - G x‖) +
        normalizedL2On U (fun x => ‖HilbertVec.ofVec e + G x - HilbertVec.ofVec p‖) +
        ∑ i, |p i| * normalizedL2On U (fun x => ‖B i x‖) := by
  let X : Vec d → HilbertVec d := fun x => F x - G x
  let Y : Vec d → HilbertVec d := fun x => HilbertVec.ofVec e + G x - HilbertVec.ofVec p
  let Z : Vec d → HilbertVec d := fun x => ∑ i, p i • B i x
  have hX : MemLp X 2 (volume.restrict U) := hF.sub hG
  have he : MemLp (fun _ : Vec d => HilbertVec.ofVec e) 2 (volume.restrict U) := memLp_const _
  have hp : MemLp (fun _ : Vec d => HilbertVec.ofVec p) 2 (volume.restrict U) := memLp_const _
  have hY : MemLp Y 2 (volume.restrict U) := (he.add hG).sub hp
  have heq : (fun x => ‖HilbertVec.ofVec (grad x)‖ ^ (2 : ℕ)) =ᵐ[volume.restrict U]
      fun x => ‖X x + Y x + -Z x‖ ^ (2 : ℕ) := by
    refine hgrad.mono fun x hx => ?_
    have H := omission_moving_gradient_split e p (F x) (G x) (fun i => B i x)
    change ‖HilbertVec.ofVec (grad x)‖ ^ (2 : ℕ) = _
    rw [hx, H, sub_eq_add_neg]
  change Real.sqrt ((volume U).toReal⁻¹ * ∫ x in U, ‖HilbertVec.ofVec (grad x)‖ ^ (2 : ℕ)) ≤ _
  rw [integral_congr_ae heq]
  exact omission_moving_spatial_sum p hX hY hB

end SpontaneousStochasticity.Omit
