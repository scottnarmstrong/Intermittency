module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Homogenization.CoarseGraining.Definitions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Average gradients of solutions are linear in the boundary slope

AZ Definition 3.2(b) (`sections/03`) defines the inner matrix and the cell matrices by
`Q ξ = (∇F(V, ξ, 0; a))_S`. The statement here is for any family `sol` of zero-trace parts with
`ℓ_ξ + sol ξ` a weak solution: the gradient of `sol` is linear in `ξ` (energy identity and
ellipticity), hence so are its averages.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal

namespace AnomalousScaling.Model

variable {d : ℕ} {U : Set (Vec d)}

private theorem memLp_gradient_coord (w : ZeroTraceSobolev U) (i : Fin d) :
    MemLp (fun x => hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x i) 2
      (volume.restrict U) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp'
    (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)))

/-- The energy pairing `a(ξ + ∇w) · ∇v` is integrable on a set of finite measure. -/
private theorem integrable_energyPairing [IsFiniteMeasure (volume.restrict U)] {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) (ξ : Vec d)
    (w v : ZeroTraceSobolev U) :
    Integrable (fun x => vecDot
      (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) (volume.restrict U) := by
  refine integrable_finsetSum _ fun i _ => MemLp.integrable_mul (p := 2) (q := 2) ?_
    (memLp_gradient_coord v i)
  exact memLp_finsetSum _ fun j _ =>
    (ha i j).fun_mul ((memLp_const (ξ j)).add (memLp_gradient_coord w j))

/-- The gradient of the solution with zero right-hand side is linear in the boundary slope. -/
private theorem gradient_solution_linear [IsFiniteMeasure (volume.restrict U)] {a : CoeffField d}
    (ha : (∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) ∧
      ∃ lam > 0, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
    (sol : Vec d → ZeroTraceSobolev U)
    (hsol : ∀ ξ, ∀ v : ZeroTraceSobolev U,
      ∫ x in U, vecDot
          (matVecMul (a x)
            (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) =
        -∫ x in U, vecDot ((0 : VectorL2 U) x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x))
    (c : ℝ) (ξ η : Vec d) :
    ∀ᵐ x ∂volume.restrict U,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol (c • ξ + η))) x =
        c • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) x +
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol η)) x := by
  obtain ⟨haL, lam, hlam, hell⟩ := ha
  set G : ZeroTraceSobolev U → Vec d → Vec d :=
    fun w => hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) with hG
  set z : ZeroTraceSobolev U := sol (c • ξ + η) - (c • sol ξ + sol η) with hz
  have hGz : ∀ᵐ x ∂volume.restrict U,
      G z x = G (sol (c • ξ + η)) x - (c • G (sol ξ) x + G (sol η) x) := by
    have heq : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) =
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol (c • ξ + η))) -
          (c • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) +
            hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol η))) := by
      simp only [hz, map_sub, map_add, map_smul]
    simp only [hG, heq]
    filter_upwards [Lp.coeFn_sub
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol (c • ξ + η))))
        (c • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) +
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol η))),
      Lp.coeFn_add (c • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol η))),
      Lp.coeFn_smul c (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)))]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply]
  -- test the three equations with `z`
  have h0 : ∀ ζ : Vec d, ∫ x in U, vecDot (matVecMul (a x) (ζ + G (sol ζ) x)) (G z x) = 0 := by
    intro ζ
    refine (hsol ζ z).trans (neg_eq_zero.2 (integral_eq_zero_of_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx]
    simp [vecDot]
  have hI : ∀ ζ : Vec d,
      Integrable (fun x => vecDot (matVecMul (a x) (ζ + G (sol ζ) x)) (G z x))
        (volume.restrict U) :=
    fun ζ => integrable_energyPairing haL ζ (sol ζ) z
  have henergy : (fun x => vecDot (matVecMul (a x) (G z x)) (G z x)) =ᵐ[volume.restrict U]
      fun x => vecDot (matVecMul (a x) (c • ξ + η + G (sol (c • ξ + η)) x)) (G z x) -
        (c * vecDot (matVecMul (a x) (ξ + G (sol ξ) x)) (G z x) +
          vecDot (matVecMul (a x) (η + G (sol η) x)) (G z x)) := by
    filter_upwards [hGz] with x hx
    have hvec : G z x = (c • ξ + η + G (sol (c • ξ + η)) x) -
        (c • (ξ + G (sol ξ) x) + (η + G (sol η) x)) := by
      rw [hx, smul_add]
      abel
    have hlin : matVecMul (a x) (G z x) =
        matVecMul (a x) (c • ξ + η + G (sol (c • ξ + η)) x) -
          (c • matVecMul (a x) (ξ + G (sol ξ) x) + matVecMul (a x) (η + G (sol η) x)) := by
      change (a x).mulVec _ = (a x).mulVec _ - (c • (a x).mulVec _ + (a x).mulVec _)
      rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_add (a x) (c • _), Matrix.mulVec_smul]
    rw [hlin]
    change dotProduct (_ - (c • _ + _)) _ = _
    rw [sub_dotProduct, add_dotProduct, smul_dotProduct]
    rfl
  have hint : ∫ x in U, vecDot (matVecMul (a x) (G z x)) (G z x) = 0 := by
    have h12 : Integrable (fun x => c * vecDot (matVecMul (a x) (ξ + G (sol ξ) x)) (G z x) +
        vecDot (matVecMul (a x) (η + G (sol η) x)) (G z x)) (volume.restrict U) :=
      ((hI ξ).const_mul c).add (hI η)
    rw [integral_congr_ae henergy, integral_sub (hI _) h12,
      integral_add ((hI ξ).const_mul c) (hI η), integral_const_mul, h0, h0, h0]
    ring
  have hIz : Integrable (fun x => vecDot (matVecMul (a x) (G z x)) (G z x))
      (volume.restrict U) := by
    simpa only [zero_add] using integrable_energyPairing haL 0 z z
  have hsq : Integrable (fun x => lam * vecNormSq (G z x)) (volume.restrict U) := by
    refine Integrable.const_mul ?_ lam
    simp only [vecNormSq, vecDot]
    refine integrable_finsetSum _ fun i _ => ?_
    exact (memLp_gradient_coord z i).integrable_mul (memLp_gradient_coord z i)
  have hnn : ∀ x, 0 ≤ lam * vecNormSq (G z x) := fun x =>
    mul_nonneg hlam.le (vecNormSq_nonneg _)
  have hsqzero : ∫ x in U, lam * vecNormSq (G z x) = 0 := by
    refine le_antisymm (hint ▸ integral_mono_ae hsq hIz ?_) (integral_nonneg hnn)
    filter_upwards [hell] with x hx
    refine (hx (G z x)).trans_eq ?_
    exact dotProduct_comm _ _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hsq).1 hsqzero, hGz] with x hx hx'
  have hzero : G z x = 0 :=
    vecNormSq_eq_zero ((mul_eq_zero.1 hx).resolve_left hlam.ne')
  exact sub_eq_zero.1 (hx'.symm.trans hzero)

/-- **Linearity behind the inner and cell matrices.** For a family `sol` of solutions with zero
right-hand side and boundary slopes `ξ`, the average over `S ⊆ U` of the gradient is `Q ξ` for a
unique matrix `Q`. -/
theorem existsUnique_averageMatrix (hU : Bornology.IsBounded U) {a : CoeffField d}
    (ha : (∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) ∧
      ∃ lam > 0, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
    (sol : Vec d → ZeroTraceSobolev U)
    (hsol : ∀ ξ, ∀ v : ZeroTraceSobolev U,
      ∫ x in U, vecDot
          (matVecMul (a x)
            (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) =
        -∫ x in U, vecDot ((0 : VectorL2 U) x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x))
    {S : Set (Vec d)} (_hS : MeasurableSet S) (hSU : S ⊆ U) (_hS0 : 0 < volume S)
    (_hStop : volume S < ⊤) :
    ∃! Q : Mat d, ∀ ξ, matVecMul Q ξ = volumeAverageVec S
      (fun x => ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) x) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  set A : Vec d → Vec d := fun ξ => volumeAverageVec S
    (fun x => ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) x) with hA
  have hint : ∀ ξ i, Integrable
      (fun x => ξ i + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) x i)
      (volume.restrict S) := fun ξ i =>
    IntegrableOn.mono_set (((memLp_const (ξ i)).add
      (memLp_gradient_coord (sol ξ) i)).integrable one_le_two) hSU
  have hlin : ∀ (c : ℝ) (ξ η : Vec d), A (c • ξ + η) = c • A ξ + A η := by
    intro c ξ η
    funext i
    simp only [hA, volumeAverageVec, volumeAverage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hae : ∀ᵐ x ∂volume.restrict S,
        c * ξ i + η i +
            hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol (c • ξ + η))) x i =
          c * (ξ i + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol ξ)) x i) +
            (η i + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (sol η)) x i) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU
        (gradient_solution_linear ha sol hsol c ξ η)] with x hx
      simp only [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [integral_congr_ae hae, integral_add ((hint ξ i).const_mul c) (hint η i),
      integral_const_mul]
    ring
  have hA0 : A 0 = 0 := by
    have h := hlin 1 0 0
    simp only [one_smul, add_zero] at h
    exact left_eq_add.1 h
  let L : Vec d →ₗ[ℝ] Vec d :=
    { toFun := A
      map_add' := fun ξ η => by simpa only [one_smul] using hlin 1 ξ η
      map_smul' := fun c ξ => by simpa only [add_zero, hA0, RingHom.id_apply] using hlin c ξ 0 }
  have hQ : ∀ ξ, matVecMul (LinearMap.toMatrix' L) ξ = A ξ := fun ξ =>
    LinearMap.toMatrix'_mulVec L ξ
  refine ⟨LinearMap.toMatrix' L, hQ, fun Q hQ' => ?_⟩
  exact Matrix.ext_iff_mulVec.2 fun ξ => (hQ' ξ).trans (hQ ξ).symm

end AnomalousScaling.Model
