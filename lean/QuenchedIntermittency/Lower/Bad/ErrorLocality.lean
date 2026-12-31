module

public import QuenchedIntermittency.Moments.Window.Resample.Defs
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Locality of the annular and far-window errors

The shared centring matrix and all error observables are determined by
the coefficients on the error cubes, as used in sections/05-lower.tex:32.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.Moments

namespace QuenchedIntermittency

/-- Agreement at the two cutoffs on the closed error cubes preserves the
replacement error, including its common centring matrix. -/
theorem qilowB_resampleZ_eq {d : ℕ} [NeZero d] (M : ABKModel d) (i m : ℤ)
    {N : ℕ} (x : Fin (N + 1) → Vec d) {S : Set (Vec d)}
    (hS : ∀ j, closure (rotCube 1 (x j) i) ⊆ S)
    {ω η : ℤ → ShellField d}
    (hm : Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m η) S)
    (hi : Set.EqOn (coeffField M.nu i ω) (coeffField M.nu i η) S) :
    qiresampleZ M i m x ω = qiresampleZ M i m x η := by
  let f (ξ : ℤ → ShellField d) : (S → Mat d) × (S → Mat d) :=
    (fun y ↦ coeffField M.nu m ξ y, fun y ↦ coeffField M.nu i ξ y)
  let g := MeasurableSpace.comap f inferInstance
  have hf : Measurable[g] f := Measurable.of_comap_le le_rfl
  have hm' (j : Fin (N + 1)) (y : Vec d) (hy : y ∈ closure (rotCube 1 (x j) i))
      (a b : Fin d) : Measurable[g] (fun ξ ↦ coeffField M.nu m ξ y a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      ((measurable_pi_apply (⟨y, hS j hy⟩ : S)).comp hf.fst))
  have hi' (y : Vec d) (hy : y ∈ closure (rotCube 1 (x 0) i))
      (a b : Fin d) : Measurable[g] (fun ξ ↦ coeffField M.nu i ξ y a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      ((measurable_pi_apply (⟨y, hS 0 hy⟩ : S)).comp hf.snd))
  exact (qiwinB5_measurable_error M i m x g hm' hi').factorsThrough
    (Prod.ext (funext fun y ↦ hm y.2) (funext fun y ↦ hi y.2))

end QuenchedIntermittency
