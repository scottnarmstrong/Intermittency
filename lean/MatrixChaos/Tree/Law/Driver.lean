module

public import MatrixChaos.Tree.Law.Clock
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Instances.Matrix

/-! # The matrix Brownian driver along a path -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Tree

variable {E Ω : Type*} {d : ℕ} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Concatenated Brownian increments on a path, using independent copies on the product space.
The sum of the initial edge values is zero almost surely. -/
@[expose] noncomputable def pathDriver (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (len : E → ℝ≥0) (β : ℝ) (a : ℝ≥0) (es : List E) (t : ℝ≥0) (ω : E → Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((timedEdges len a es).map fun p => β • G (edgeClock len p t) (ω p.1)).sum

@[simp] theorem pathDriver_nil (len : E → ℝ≥0) (β : ℝ) (a t : ℝ≥0) (ω : E → Ω) :
    pathDriver G len β a [] t ω = 0 := rfl

theorem pathDriver_cons (len : E → ℝ≥0) (β : ℝ) (a t : ℝ≥0) (e : E) (es : List E)
    (ω : E → Ω) :
    pathDriver G len β a (e :: es) t ω =
      β • G (edgeClock len (e, a) t) (ω e) + pathDriver G len β (a + len e) es t ω := rfl

variable [MeasurableSpace Ω] {P : Measure Ω} {σS2 σΩ2 : ℝ}

theorem pathDriver_measurable (hG : IsSlBrownian P G σS2 σΩ2) (len : E → ℝ≥0) (β : ℝ)
    (a t : ℝ≥0) (es : List E) : Measurable (pathDriver G len β a es t) := by
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  induction es generalizing a with
  | nil => exact measurable_const
  | cons e es ih =>
    change Measurable (fun ω => pathDriver G len β a (e :: es) t ω)
    simp only [pathDriver_cons]
    exact (((hG.measurable _).comp (measurable_pi_apply e)).const_smul β).add (ih _)

theorem pathDriver_continuous (hG : IsSlBrownian P G σS2 σΩ2) (len : E → ℝ≥0) (β : ℝ)
    (a : ℝ≥0) (es : List E) (ω : E → Ω) :
    Continuous (fun t => pathDriver G len β a es t ω) := by
  induction es generalizing a with
  | nil => exact continuous_const
  | cons e es ih =>
    simp only [pathDriver_cons]
    exact (((hG.continuous (ω e)).comp
      (continuous_const.min (continuous_id.sub continuous_const))).const_smul β).add (ih _)

section Probability

variable [Fintype E] [IsProbabilityMeasure P]

theorem pathDriver_zero (hG : IsSlBrownian P G σS2 σΩ2) (len : E → ℝ≥0) (β : ℝ)
    (a : ℝ≥0) (es : List E) :
    ∀ᵐ ω ∂(Measure.pi fun _ : E => P), pathDriver G len β a es 0 ω = 0 := by
  have hz (e : E) : ∀ᵐ ω ∂(Measure.pi fun _ : E => P), G 0 (ω e) = 0 :=
    (measurePreserving_eval (fun _ : E => P) e).quasiMeasurePreserving.ae hG.zero
  filter_upwards [ae_all_iff.2 hz] with ω hω
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [pathDriver_cons, ih]
    simp [edgeClock, show G 0 (ω e) = 0 from hω e]

private theorem edgeCopies_gaussian (hG : IsSlBrownian P G σS2 σΩ2) :
    IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun (p : E × ℝ≥0) (ω : E → Ω) =>
      G p.2 (ω p.1)) (Measure.pi fun _ : E => P) := by
  classical
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  refine ⟨fun I => ?_⟩
  let J := I.image Prod.snd
  let X (ω : Ω) (j : J) : Fin d → Fin d → ℝ := G j ω
  have hm : Measurable X := Measurable.of_eval fun j => hG.measurable j
  have hX (e : E) : HasGaussianLaw (fun ω : E → Ω => X (ω e)) (Measure.pi fun _ : E => P) :=
    ⟨(hm.comp (measurable_pi_apply e)).aemeasurable, by
      change IsGaussian (Measure.map (X ∘ fun ω => ω e) (Measure.pi fun _ : E => P))
      rw [← Measure.map_map hm (measurable_pi_apply e), (measurePreserving_eval _ e).map_eq]
      exact (g.hasGaussianLaw J).isGaussian_map⟩
  let L : (E → J → Fin d → Fin d → ℝ) →L[ℝ] (I → Fin d → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun p =>
      (ContinuousLinearMap.proj (φ := fun _ : J => Fin d → Fin d → ℝ)
        (⟨p.val.2, Finset.mem_image_of_mem _ p.2⟩ : J)).comp
        (ContinuousLinearMap.proj (φ := fun _ : E => J → Fin d → Fin d → ℝ) p.val.1)
  exact ((iIndepFun_pi (fun _ : E => hm.aemeasurable)).hasGaussianLaw hX).map L

/-- All the drivers, indexed jointly by paths and times, are Gaussian. -/
theorem pathDriver_gaussian (hG : IsSlBrownian P G σS2 σΩ2) (len : E → ℝ≥0) (β : ℝ) :
    IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : List E × ℝ≥0 => pathDriver G len β 0 p.1 p.2)
      (Measure.pi fun _ : E => P) := by
  classical
  refine (edgeCopies_gaussian hG).of_isGaussianProcess fun (es, t) => ?_
  let f (p : E × ℝ≥0) := (p.1, edgeClock len p t)
  let l := (timedEdges len 0 es).map f
  let I := l.toFinset
  let L : (I → Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
    (l.attach.map fun j => β • ContinuousLinearMap.proj (⟨j.val, List.mem_toFinset.mpr j.2⟩ : I)).sum
  refine ⟨I, L, fun ω => ?_⟩
  let x (j : I) := Matrix.of.symm (G j.val.2 (ω j.val.1))
  change Matrix.of.symm (pathDriver G len β 0 es t ω) = L x
  dsimp only [L]
  rw [show ∀ (k : List ((I → Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ))) x,
      k.sum x = (k.map (fun v => v x)).sum from fun k x => by
        induction k with
        | nil => rfl
        | cons a k ih => simp only [List.sum_cons, List.map_cons, _root_.add_apply, ih]]
  simp only [List.map_map, Function.comp_def, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, x]
  rw [show (l.attach.map fun j => β • Matrix.of.symm (G j.val.2 (ω j.val.1))) =
      l.map (fun j => β • Matrix.of.symm (G j.2 (ω j.1))) from
      List.attach_map_val (f := fun j : E × ℝ≥0 => β • Matrix.of.symm (G j.2 (ω j.1)))]
  dsimp only [pathDriver, l]
  rw [List.map_map]
  generalize timedEdges len 0 es = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_def]
    change Matrix.of.symm (β • G (f p).2 (ω (f p).1)) +
      Matrix.of.symm (List.map (fun q => β • G (edgeClock len q t) (ω q.1)) ps).sum = _
    rw [ih]
    rfl

end Probability

end MatrixChaos.Tree
