module

public import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionGeometry
public import Homogenization.Sobolev.H1.Definitions
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddPackagingCore
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerTransportNorms
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryReflectionChain
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Sobolev.PotentialSolenoidalL2

/-!
# Gradient energy of an odd reflection

The gradient of an odd Sobolev function reflects with the corresponding
coordinate signs. Each unfolded face doubles the gradient energy.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.Section4.Provider.ExcessDecay

variable {d : ℕ}

private theorem killed_reflected_gradient_energy {U : Set (Vec d)}
    (hU : IsOpen U) (c : ℝ) (i : Fin d)
    (hs : ∀ x : Vec d, coordFaceReflection c i x ∈ U ↔ x ∈ U)
    (w : H1Function U) (hw : ∀ x, w.toFun (coordFaceReflection c i x) = -w.toFun x) :
    ∀ᵐ x ∂volume.restrict U,
      vecDot (w.grad (coordFaceReflection c i x)) (w.grad (coordFaceReflection c i x)) =
        vecDot (w.grad x) (w.grad x) := by
  let R := coordFaceReflection (d := d) c i
  have he : R ⁻¹' U = U := Set.ext hs
  have hmp : MeasurePreserving R (volume.restrict U) (volume.restrict U) := by
    have h := (measurePreserving_coordFaceReflection (d := d) c i).restrict_preimage hU.measurableSet
    change MeasurePreserving R (volume.restrict (R ⁻¹' U)) (volume.restrict U) at h
    rwa [he] at h
  have hg : GradMemL2On U (fun x => coordReflectionLinear i (w.grad (R x))) := by
    intro j
    simp only [coordReflectionLinear_apply_coord]
    exact ((w.gradMemL2 j).comp_measurePreserving hmp).const_mul _
  let wr : H1Function U :=
    ⟨fun x => w.toFun (R x), fun x => coordReflectionLinear i (w.grad (R x)),
      w.memL2.comp_measurePreserving hmp, hg,
      hasWeakGradientOn_comp_coordFaceReflection_of_symm hU.measurableSet c i hs w.hasWeakGradient⟩
  have h := h1grad_ae_eq_of_toFun_ae_eq hU (u := wr) (v := -w)
    (Filter.Eventually.of_forall fun x => by
      rw [H1Function.neg_toFun]
      exact hw x)
  filter_upwards [h] with x hx
  change coordReflectionLinear i (w.grad (R x)) = (-w).grad x at hx
  rw [← vecDot_coordReflectionLinear_coordReflectionLinear i (w.grad (coordFaceReflection c i x)),
    show coordReflectionLinear i (w.grad (coordFaceReflection c i x)) = (-w).grad x from hx,
    H1Function.neg_grad, vecDot_neg_left, vecDot_neg_right, neg_neg]

private theorem killed_integral_double_sector
    {x₀ : Vec d} {r : ℝ} {S T : Finset (Fin d)} {sigma : Fin d → ℝ} {i : Fin d}
    (hiS : i ∈ S) (hiT : i ∉ T) (hi : sigma i ≠ 0)
    {f : Vec d → ℝ} (hf : IntegrableOn f (euclideanBall x₀ r))
    (hfR : (fun x => f (coordFaceReflection (x₀ i) i x)) =ᵐ[volume.restrict (euclideanBall x₀ r)] f) :
    (∫ x in partialReflectedBallSector x₀ r S sigma (insert i T), f x) =
      2 * ∫ x in partialReflectedBallSector x₀ r S sigma T, f x := by
  let V := partialReflectedBallSector x₀ r S sigma (insert i T)
  let W := partialReflectedBallSector x₀ r S sigma T
  let R := coordFaceReflection (x₀ i) i
  have hR (x : Vec d) : R x ∈ V ↔ x ∈ V :=
    mem_partialReflectedBallSector_coordFaceReflection_iff (Finset.mem_insert_self i T) x
  have hW : faceHalf V i (x₀ i) (sigma i) = W :=
    faceHalf_partialReflectedBallSector_insert hiS hiT
  have hsub : W ⊆ V := hW ▸ fun _ hx => hx.1
  have hsubR : R ⁻¹' W ⊆ V := fun x hx => (hR x).1 (hsub hx)
  have heq : ∀ x : Vec d, x ∈ W ↔ x ∈ V ∧ 0 < sigma i * (x₀ i - x i) := by
    intro x
    rw [← hW, mem_faceHalf_iff]
  have hflip (x : Vec d) : sigma i * (x₀ i - R x i) = -(sigma i * (x₀ i - x i)) := by
    dsimp only [R]
    rw [Homogenization.coordFaceReflection_apply, ite_eq_left rfl]
    ring
  have hdis : Disjoint W (R ⁻¹' W) := by
    refine Set.disjoint_left.2 fun x hx hxR => ?_
    have h₁ := ((heq x).1 hx).2
    have h₂ := ((heq (R x)).1 hxR).2
    rw [hflip] at h₂
    exact (not_lt_of_ge h₁.le) (neg_pos.1 h₂)
  have hplane : ∀ᵐ x ∂(volume : Measure (Vec d)), x i ≠ x₀ i := by
    rw [ae_iff]
    simpa only [not_not] using Schauder.volume_coordHyperplane_eq_zero i (x₀ i)
  have hunion : V =ᵐ[(volume : Measure (Vec d))] W ∪ R ⁻¹' W := by
    filter_upwards [hplane] with x hx
    refine propext ⟨fun hxV => ?_, fun h => h.elim (fun h => hsub h) (fun h => hsubR h)⟩
    have hne : sigma i * (x₀ i - x i) ≠ 0 := mul_ne_zero hi (sub_ne_zero.mpr hx.symm)
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact Or.inr ((heq (R x)).2 ⟨(hR x).2 hxV, (hflip x).symm ▸ neg_pos.2 hn⟩)
    · exact Or.inl ((heq x).2 ⟨hxV, hp⟩)
  have hwM : MeasurableSet W := (isOpen_partialReflectedBallSector x₀ r S sigma T).measurableSet
  have hRmeas : Measurable R := (continuous_coordFaceReflection _ _).measurable
  have hVB : V ⊆ euclideanBall x₀ r := fun _ hx => (mem_partialReflectedBallSector_iff.1 hx).1
  rw [setIntegral_congr_set hunion, setIntegral_union hdis (hRmeas hwM)
    (hf.mono_set (hsub.trans hVB)) (hf.mono_set (hsubR.trans hVB)), two_mul]
  congr 1
  calc
    (∫ x in R ⁻¹' W, f x) = ∫ x in R ⁻¹' W, f (R x) :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hsubR.trans hVB) hfR.symm)
    _ = ∫ x in W, f x := setIntegral_comp_coordFaceReflection i hwM f

/-- The energy on the whole reflected ball is the energy on the original
sector multiplied by the number of reflected copies. -/
theorem killed_oddReflection_energy {x₀ : Vec d} {r : ℝ}
    {S : Finset (Fin d)} {sigma : Fin d → ℝ} (hsigma : ∀ i ∈ S, |sigma i| = 1)
    (w : H1Function (euclideanBall x₀ r))
    (hw : ∀ i ∈ S, ∀ x, w.toFun (coordFaceReflection (x₀ i) i x) = -w.toFun x) :
    (∫ x in euclideanBall x₀ r, vecDot (w.grad x) (w.grad x)) =
      (2 : ℝ) ^ S.card * ∫ x in ballSector x₀ r S sigma, vecDot (w.grad x) (w.grad x) := by
  let f (x : Vec d) := vecDot (w.grad x) (w.grad x)
  have hf : IntegrableOn f (euclideanBall x₀ r) :=
    integrableOn_vecDot_of_memVectorL2 w.grad_memVectorL2 w.grad_memVectorL2
  have h (T : Finset (Fin d)) (hT : T ⊆ S) :
      (∫ x in partialReflectedBallSector x₀ r S sigma T, f x) =
        (2 : ℝ) ^ T.card * ∫ x in ballSector x₀ r S sigma, f x := by
    induction T using Finset.induction_on with
    | empty => simp only [partialReflectedBallSector, Finset.card_empty, pow_zero, one_mul, ballSector]
    | insert i T hi ih =>
      have hiS := hT (Finset.mem_insert_self i T)
      have hT' : T ⊆ S := fun j hj => hT (Finset.mem_insert_of_mem hj)
      have hn : sigma i ≠ 0 := by
        intro hz
        simpa only [hz, abs_zero, zero_ne_one] using hsigma i hiS
      have hRf := killed_reflected_gradient_energy (isOpen_euclideanBall x₀ r) (x₀ i) i
        (mem_euclideanBall_coordFaceReflection_center_iff x₀ r i) w (hw i hiS)
      rw [killed_integral_double_sector hiS hi hn hf hRf, ih hT',
        Finset.card_insert_of_notMem hi, pow_succ]
      ring
  change (∫ x in euclideanBall x₀ r, f x) = _
  simpa only [partialReflectedBallSector_self] using h S Finset.Subset.rfl

end SpontaneousStochasticity.Resolvent
