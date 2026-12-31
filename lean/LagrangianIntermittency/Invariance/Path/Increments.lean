module

public import SpontaneousStochasticity.Brown.Path
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # The joint law of the increments of a Brownian path on a mesh

`sections/10-clt.tex:108`: for `√2 W` (the law `brownianPathLaw ⟨1, _⟩ 0`) the increments on a mesh
of step `h` are independent, each with independent centred Gaussian coordinates of variance `2h`,
i.e. they have the law of `√(2h) Z_1, …, √(2h) Z_N`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  SpontaneousStochasticity.Brown
open scoped NNReal

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- `√(2h) Z`, `Z` a standard Gaussian vector, has independent coordinates of variance `2h`. -/
theorem llclt3_map_sqrt_smul_gaussian (h : ℝ≥0) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun z : Vec d ↦ Real.sqrt (2 * h) • z) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * h) := by
  have hc : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (2 * h) * x) =
      gaussianReal 0 (2 * h) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt (mul_nonneg zero_le_two h.2))
  have := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
    (f := fun _ (x : ℝ) ↦ Real.sqrt (2 * h) * x) fun _ ↦ by fun_prop
  simp only [hc] at this
  exact this

/-- Exchanging the two indices of a finite array of independent variables of the same law. -/
private theorem llclt3_map_swap (g : Measure ℝ) [IsProbabilityMeasure g] (N : ℕ) :
    (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin N ↦ g).map
        (fun q (i : Fin N) (c : Fin d) ↦ q c i) =
      Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ g := by
  have h1 := Measure.infinitePi_map_curry (fun (_ : Fin d) (_ : Fin N) ↦ g)
  have h2 := Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Fin d) ↦ g)
  have h3 := Measure.infinitePi_map_piCongrLeft (fun _ : Fin d × Fin N ↦ g)
    (Equiv.prodComm (Fin N) (Fin d))
  simp only [Measure.infinitePi_eq_pi] at h1 h2 h3 ⊢
  have hs : Measurable fun (q : Fin d → Fin N → ℝ) (i : Fin N) (c : Fin d) ↦ q c i := by fun_prop
  rw [← h1, ← h3, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
    Measure.map_map hs ((MeasurableEquiv.measurable _).comp (MeasurableEquiv.measurable _))]
  refine Eq.trans (congrArg (fun f ↦ Measure.map f _) ?_) h2
  funext f i c
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d × Fin N ↦ ℝ)
    (Equiv.prodComm (Fin N) (Fin d)) f (i, c)

/-- The increments of a real Brownian motion on a mesh are independent centred Gaussians. -/
private theorem llclt3_map_increments_real (a : ℝ≥0) (N : ℕ) :
    (brownianMotion 0).map (fun p (i : Fin N) ↦ p (a * ((i : ℕ) + 1)) - p (a * (i : ℕ))) =
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 a := by
  have hB := isBrownianReal_brownianMotion 0
  set t : Fin (N + 1) → ℝ≥0 := fun i ↦ a * (i : ℕ) with ht
  have htm : Monotone t := fun i j hij ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 hij) zero_le
  have hm (i : Fin N) : AEMeasurable (fun p : ContinuousPath ℝ ↦ p (t i.succ) - p (t i.castSucc))
      (brownianMotion 0) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable
  have hind := hB.hasIndepIncrements N t htm
  simp only [sub_zero] at hind
  have h := (iIndepFun_iff_map_fun_eq_pi_map hm).1 hind
  have e (i : Fin N) : (brownianMotion 0).map
      (fun p : ContinuousPath ℝ ↦ p (t i.succ) - p (t i.castSucc)) = gaussianReal 0 a := by
    rw [brownianMotion_map_increment 0 _ _ (htm (Fin.castSucc_le_succ (i := i)))]
    congr 1
    simp only [ht, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_tsub_cancel_left]
  simp only [e] at h
  simpa only [ht, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using h

/-- **The increments of `√2 W` on a mesh of step `h`** are independent Gaussian vectors with
independent coordinates of variance `2h`. -/
theorem llclt3_map_increments (h : ℝ≥0) (N : ℕ) :
    (brownianPathLaw ⟨1, one_pos⟩ (0 : Vec d)).toMeasure.map
        (fun w (i : Fin N) ↦ w ((i : ℕ) * h + h) - w ((i : ℕ) * h)) =
      Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * h) := by
  have hrate : brownianVarianceRate ⟨1, one_pos⟩ = 2 :=
    NNReal.eq (show (2 : ℝ) * 1 = 2 from mul_one _)
  set Φ : ContinuousPath ℝ → Fin N → ℝ := fun p i ↦
    p (2 * h * ((i : ℕ) + 1)) - p (2 * h * (i : ℕ)) with hΦ
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun i ↦
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hI : Measurable fun (w : ContinuousPath (Vec d)) (i : Fin N) ↦
      w ((i : ℕ) * h + h) - w ((i : ℕ) * h) := measurable_pi_iff.2 fun i ↦
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hs : Measurable fun (q : Fin d → Fin N → ℝ) (i : Fin N) (c : Fin d) ↦ q c i := by fun_prop
  have hΦ' : Measurable fun (p : Fin d → ContinuousPath ℝ) (c : Fin d) ↦ Φ (p c) :=
    measurable_pi_iff.2 fun c ↦ hΦm.comp (measurable_pi_apply c)
  have hpi : (Measure.pi fun _ : Fin d ↦ brownianMotion 0).map
      (fun p (c : Fin d) ↦ Φ (p c)) =
        Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin N ↦ gaussianReal 0 (2 * h) := by
    have hsf : IsProbabilityMeasure ((brownianMotion 0).map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 inferInstance
    rw [Measure.pi_map_pi (μ := fun _ : Fin d ↦ brownianMotion 0) (f := fun _ ↦ Φ)
      fun _ ↦ hΦm.aemeasurable, hΦ, llclt3_map_increments_real]
  change ((Measure.pi fun _ : Fin d ↦ brownianMotion 0).map
    (brownianCoordinatePath ⟨1, one_pos⟩)).map _ = _
  rw [Measure.map_map hI (brownianCoordinatePath_continuous _).measurable,
    ← llclt3_map_swap, ← hpi, Measure.map_map hs hΦ']
  refine congrArg (fun f ↦ Measure.map f _) (funext fun p ↦ funext fun i ↦ funext fun c ↦ ?_)
  change p c (brownianVarianceRate ⟨1, one_pos⟩ * ((i : ℕ) * h + h)) -
    p c (brownianVarianceRate ⟨1, one_pos⟩ * ((i : ℕ) * h)) = _
  simp only [hrate, Function.comp_apply, hΦ]
  rw [show (2 : ℝ≥0) * ((i : ℕ) * h + h) = 2 * h * ((i : ℕ) + 1) by ring,
    show (2 : ℝ≥0) * ((i : ℕ) * h) = 2 * h * (i : ℕ) by ring]

end LagrangianIntermittency.Invariance
