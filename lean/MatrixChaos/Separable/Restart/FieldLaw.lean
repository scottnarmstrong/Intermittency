module

public import MatrixChaos.Separable.Restart.Noise
public import MatrixChaos.Frozen.Defs.sepChaos
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Common.Gaussian.Law
import MatrixChaos.Common.Law.Distribution
import MatrixChaos.Frozen.sepChaos_spec
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Instances.Matrix

/-! # The law of the separable chaos field

Finite families of Euler products depend on finitely many jointly Gaussian noise values.
Their laws pass to the limits and determine the law on the product measurable space.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem sepNoise_finiteLaw {I : Type*} [Fintype I]
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hY : IsSepNoise P' Y σS2 σΩ2 k₀)
    (u : I → ℝ≥0) (x : I → EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω i => X (u i) ω (x i)) (fun ω i => Y (u i) ω (x i)) P P' := by
  classical
  let S : Finset I := Finset.univ
  let L : (S → Fin d → Fin d → ℝ) →L[ℝ] (I → Fin d → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i, Finset.mem_univ _⟩
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  have g' : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => Y p.1 ω p.2) P' := hY.gaussian
  refine Gaussian.identDistrib_pi_of_cov (X := fun i ω => X (u i) ω (x i))
    (Y := fun i ω => Y (u i) ω (x i))
    (((g.comp_right (fun i => (u i, x i))).hasGaussianLaw Finset.univ).map L)
    (((g'.comp_right (fun i => (u i, x i))).hasGaussianLaw Finset.univ).map L)
    (fun i => hX.centred _ _) (fun i => hY.centred _ _) ?_
  intro i j a b c e'
  rw [hX.cov, hY.cov]

private noncomputable def sepEuler_sample {I : Type*} (β : ℝ) (N : ℕ)
    (z : I × Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ) (i : I) :=
  ((List.range N).reverse.map fun j =>
    if hj : j < N then 1 + β • (z (i, ⟨j + 1, by omega⟩) - z (i, ⟨j, by omega⟩)) else 1).prod

private theorem sepEuler_sample_eq {I W : Type*} (β : ℝ) (N : ℕ) (u : I → ℝ≥0)
    (x : I → EuclideanSpace ℝ (Fin d)) (Z : ℝ≥0 → W → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ) (ω : W) (i : I) :
    sepEuler_sample β N (fun q => Z ((q.2.val : ℝ≥0) * u q.1 / N) ω (x q.1)) i =
      eulerProduct (fun t ω' => Z t ω' (x i)) β (u i) N ω := by
  simp only [sepEuler_sample, eulerProduct]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  simp only [dite_eq_left (List.mem_range.1 (List.mem_reverse.1 hj)), meshIncrement,
    Nat.cast_add, Nat.cast_one]

private theorem sepEuler_finiteLaw {I : Type*} [Fintype I]
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hY : IsSepNoise P' Y σS2 σΩ2 k₀)
    (β : ℝ) (u : I → ℝ≥0) (x : I → EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    IdentDistrib (fun ω i => eulerProduct (fun t ω' => X t ω' (x i)) β (u i) N ω)
      (fun ω i => eulerProduct (fun t ω' => Y t ω' (x i)) β (u i) N ω) P P' := by
  let τ (i : I) (j : ℕ) : ℝ≥0 := (j : ℝ≥0) * u i / N
  let U := I × Fin (N + 1)
  let A (ω : Ω) (q : U) := X (τ q.1 q.2) ω (x q.1)
  let B (ω : Ω') (q : U) := Y (τ q.1 q.2) ω (x q.1)
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hF : Measurable (sepEuler_sample (d := d) (I := I) β N) := by
    refine Measurable.of_eval fun i => ?_
    suffices h : Measurable fun z : U → Matrix (Fin d) (Fin d) ℝ =>
        (((List.range N).reverse.map fun j =>
          fun z => if hj : j < N then
            1 + β • (z (i, ⟨j + 1, by omega⟩) - z (i, ⟨j, by omega⟩)) else 1).map
          (fun f => f z)).prod by
      simpa only [sepEuler_sample, List.map_map, Function.comp_def] using h
    refine List.measurable_fun_prod _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    simp only [dite_eq_left (List.mem_range.1 (List.mem_reverse.1 hj))]
    exact ((measurable_pi_apply (X := fun _ : U => Matrix (Fin d) (Fin d) ℝ) _).sub
      (measurable_pi_apply _)).const_smul β |>.const_add 1
  have h : IdentDistrib A B P P' :=
    sepNoise_finiteLaw hX hY (fun q : U => τ q.1 q.2) (fun q => x q.1)
  convert h.comp hF using 1
  · funext ω i
    exact (sepEuler_sample_eq β N u x X ω i).symm
  · funext ω i
    exact (sepEuler_sample_eq β N u x Y ω i).symm

/-- Two separable noises with the same tensor and kernel give the same chaos field law,
jointly over all times and points with the product measurable space. -/
theorem identDistrib_sepChaos_field (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hY : IsSepNoise P' Y σS2 σΩ2 k₀) (β : ℝ) :
    IdentDistrib
      (fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) => sepChaos hX β p.1 p.2 ω)
      (fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) => sepChaos hY β p.1 p.2 ω) P P' := by
  classical
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let I := ℝ≥0 × EuclideanSpace ℝ (Fin d)
  let A (ω : Ω) (p : I) := sepChaos hX β p.1 p.2 ω
  let B (ω : Ω') (p : I) := sepChaos hY β p.1 p.2 ω
  have hA : Measurable A := Measurable.of_eval fun p => (sepChaos hX β p.1 p.2).measurable
  have hB : Measurable B := Measurable.of_eval fun p => (sepChaos hY β p.1 p.2).measurable
  refine ⟨hA.aemeasurable, hB.aemeasurable, ?_⟩
  let m (S : Finset I) := P.map fun ω => S.restrict (A ω)
  have hm (S : Finset I) : Measurable fun ω => S.restrict (A ω) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.1).comp hA
  have (S : Finset I) : IsFiniteMeasure (m S) := Measure.isFiniteMeasure_map _ _
  refine IsProjectiveLimit.unique (P := m) (fun S => ?_) (fun S => ?_)
  · exact Measure.map_map (Measurable.of_eval fun p => measurable_pi_apply p.1) hA
  · have hS : Measurable (S.restrict (π := fun _ => Matrix (Fin d) (Fin d) ℝ)) :=
      Measurable.of_eval fun p : S => measurable_pi_apply p.1
    change (P'.map B).map S.restrict = m S
    rw [Measure.map_map hS hB]
    have h := TendstoInL2.identDistrib_pi
      (fun p : S => (sepChaos_spec hX β p.1.1 p.1.2).1)
      (fun p : S => (sepChaos_spec hY β p.1.1 p.1.2).1) (fun n =>
        sepEuler_finiteLaw hX hY β (fun p : S => p.1.1) (fun p : S => p.1.2) (2 ^ n))
    exact h.map_eq.symm

/-- The restarted chaos field has the original field law after spatial scaling. -/
theorem identDistrib_sepChaos_band_field (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀ : SatisfiesK1 k₀) (β : ℝ) (s : ℝ≥0) :
    IdentDistrib
      (fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) =>
        sepChaos (isSepNoise_restart hX s hk₀.1) β p.1 (Real.exp (s : ℝ) • p.2) ω)
      (fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) =>
        sepChaos hX β p.1 (Real.exp (s : ℝ) • p.2) ω) P P :=
  by
    let I := ℝ≥0 × EuclideanSpace ℝ (Fin d)
    let f (z : I → Matrix (Fin d) (Fin d) ℝ) (p : I) := z (p.1, Real.exp (s : ℝ) • p.2)
    have hf : Measurable f := Measurable.of_eval fun p => measurable_pi_apply _
    exact (identDistrib_sepChaos_field (isSepNoise_restart hX s hk₀.1) hX β).comp hf

end MatrixChaos.Separable
