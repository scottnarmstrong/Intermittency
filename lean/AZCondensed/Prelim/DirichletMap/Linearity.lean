module

public import AZCondensed.Frozen.Defs.solutionFun
import AZCondensed.Frozen.eq_solution_iff


/-!
# Linearity of the zero-trace correction

The weak equation is preserved by linear combinations of the boundary slope and
forcing. Uniqueness identifies the resulting zero-trace correction.

Adapted from `AnomalousScaling/Model/BlockLinear/Linearity.lean`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed.DirichletMap

variable {d : ℕ} {U : Set (Vec d)}

private theorem gradient_memLp_coord (w : ZeroTraceSobolev U) (i : Fin d) :
    MemLp (fun x => hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x i) 2
      (volume.restrict U) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp'
    (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)))

/-- Lemma 2.3 (linearity). The affine Dirichlet solution is jointly linear in the slope and forcing,
expressed by equality of the zero-trace corrections and the corresponding function representatives. -/
theorem solution_smul_add [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (c : ℝ) (ξ η : Vec d) (f g : VectorL2 U) :
    solutionZeroTrace U hU a ha (c • ξ + η) (c • f + g) =
      c • solutionZeroTrace U hU a ha ξ f + solutionZeroTrace U hU a ha η g ∧
    solutionFun U hU a ha (c • ξ + η) (c • f + g) =ᵐ[volume.restrict U]
      fun x ↦ c * solutionFun U hU a ha ξ f x + solutionFun U hU a ha η g x := by
  let w := solutionZeroTrace U hU a ha ξ f
  let z := solutionZeroTrace U hU a ha η g
  have hlin : solutionZeroTrace U hU a ha (c • ξ + η) (c • f + g) = c • w + z := by
    symm
    apply (eq_solution_iff U hU a ha _ _ _).2
    intro v
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
    let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
    have flux_integrable (ζ : Vec d) (u : ZeroTraceSobolev U) :
        Integrable (fun x => vecDot (matVecMul (a x) (ζ + G u x)) (G v x))
          (volume.restrict U) := by
      refine integrable_finsetSum _ fun i _ => MemLp.integrable_mul (p := 2) (q := 2) ?_
        (gradient_memLp_coord v i)
      exact memLp_finsetSum _ fun j _ =>
        (ha.1 i j).fun_mul ((memLp_const (ζ j)).add (gradient_memLp_coord u j))
    have force_integrable (b : VectorL2 U) :
        Integrable (fun x => vecDot (b x) (G v x)) (volume.restrict U) := by
      refine integrable_finsetSum _ fun i _ => ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp'
        (Lp.memLp b)).integrable_mul (gradient_memLp_coord v i)
    have flux_ae : (fun x => vecDot (matVecMul (a x) (c • ξ + η + G (c • w + z) x)) (G v x))
        =ᵐ[volume.restrict U] fun x =>
          c * vecDot (matVecMul (a x) (ξ + G w x)) (G v x) +
            vecDot (matVecMul (a x) (η + G z x)) (G v x) := by
      simp only [map_add, map_smul]
      filter_upwards [Lp.coeFn_add (c • G w) (G z), Lp.coeFn_smul c (G w)] with x hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
      have h : c • ξ + η + (c • G w x + G z x) = c • (ξ + G w x) + (η + G z x) := by
        rw [smul_add]
        abel
      rw [h]
      change dotProduct ((a x).mulVec _) _ = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct]
      rfl
    have force_ae : (fun x => vecDot ((c • f + g) x) (G v x)) =ᵐ[volume.restrict U] fun x =>
        c * vecDot (f x) (G v x) + vecDot (g x) (G v x) := by
      filter_upwards [Lp.coeFn_add (c • f) g, Lp.coeFn_smul c f] with x hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
      change dotProduct (c • f x + g x) _ = _
      rw [add_dotProduct, smul_dotProduct]
      rfl
    change (∫ x in U, vecDot (matVecMul (a x) (c • ξ + η + G (c • w + z) x)) (G v x)) =
      -∫ x in U, vecDot ((c • f + g) x) (G v x)
    rw [integral_congr_ae flux_ae, integral_congr_ae force_ae,
      integral_add ((flux_integrable ξ w).const_mul c) (flux_integrable η z),
      integral_add ((force_integrable f).const_mul c) (force_integrable g),
      integral_const_mul, integral_const_mul]
    dsimp only [G, ContinuousLinearMap.comp_apply]
    rw [(eq_solution_iff U hU a ha ξ f w).1 rfl v,
      (eq_solution_iff U hU a ha η g z).1 rfl v]
    ring

  refine ⟨hlin, ?_⟩
  filter_upwards [Lp.coeFn_add (c • ZeroTraceSobolev.toL2 w) (ZeroTraceSobolev.toL2 z),
    Lp.coeFn_smul c (ZeroTraceSobolev.toL2 w)] with x hadd hsmul
  change vecDot (c • ξ + η) x +
      ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha (c • ξ + η) (c • f + g)) x =
    c * (vecDot ξ x + ZeroTraceSobolev.toL2 w x) +
      (vecDot η x + ZeroTraceSobolev.toL2 z x)
  rw [hlin, map_add, map_smul, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  change dotProduct (c • ξ + η) x + _ =
    c * (dotProduct ξ x + _) + (dotProduct η x + _)
  rw [add_dotProduct, smul_dotProduct]
  ring

end AZCondensed.DirichletMap
