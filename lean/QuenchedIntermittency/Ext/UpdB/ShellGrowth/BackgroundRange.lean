module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldRange
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.RemoveNoise
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.Probability.Independence.InfinitePi

/-! # The range of dependence of the shells of the removed sample

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise.
The shells of the removed sample are independent, and the shell `k` has range of dependence `√d 3^k`: the
points of each scale outside the box are still a Poisson cloud. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions QuenchedIntermittency.OrderTilt
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The shells of the removed sample are independent. -/
theorem iIndepFun_removedSample (γ A amp : ℝ) (lam₂ : ℝ≥0) (I : Finset ℤ) :
    iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k)
      ((noiseSeq d lam₂).map (removedSample γ A amp I)) := by
  have (k : ℤ) : IsProbabilityMeasure ((shotNoise d lam₂).map (removedShell γ A amp I k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_removedShell γ A amp I k).aemeasurable).2
      inferInstance
  rw [map_removedSample]
  exact iIndepFun_infinitePi (X := fun _ j ↦ j) fun _ ↦ measurable_id

/-- The rescaled shell on `U` reads the shell on `3^{-k} U`. -/
private theorem comap_triadicScale_shellValues_le (γ : ℝ) (k : ℤ) (U : Set (Vec d)) :
    (shellValues U).comap (ShellField.triadicScale γ k) ≤
      shellValues {y | (3 : ℝ) ^ k • y ∈ U} := by
  simp only [shellValues, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun x hx ↦ ?_
  have hx' : (3 : ℝ) ^ k • ((3 : ℝ) ^ k)⁻¹ • x ∈ U := by
    rwa [smul_inv_smul₀ (zpow_ne_zero k three_ne_zero)]
  refine le_trans (measurable_iff_comap_le.1 ?_) (le_iSup₂ (f := fun y
    (_ : y ∈ {y : Vec d | (3 : ℝ) ^ k • y ∈ U}) ↦
      MeasurableSpace.comap (fun j : ShellField d ↦ j y) inferInstance) (((3 : ℝ) ^ k)⁻¹ • x) hx')
  exact (measurable_const_smul (α := Mat d) (Real.rpow 3 (γ * (k : ℝ)))).comp (comap_measurable _)

/-- The values of the shell `k` of the removed sample on two sets at distance at least `√d 3^k` are
independent. -/
theorem indep_shellValues_removedSample [NeZero d] (γ A amp : ℝ) (lam₂ : ℝ≥0) (I : Finset ℤ) (k : ℤ)
    {U V : Set (Vec d)} (hUV : ∀ x ∈ U, ∀ y ∈ V, √d * (3 : ℝ) ^ k ≤ ‖x - y‖) :
    Indep ((shellValues U).comap fun ω : ℤ → ShellField d ↦ ω k)
      ((shellValues V).comap fun ω : ℤ → ShellField d ↦ ω k)
      ((noiseSeq d lam₂).map (removedSample γ A amp I)) := by
  let S : Set (Fin 2 × (Fin d → ℤ)) := if k ∈ I then ↑(boxCells d) else ∅
  let Q := (shotNoise d lam₂).map fun η ↦ bumpShell A amp (removeCells S η)
  have h3 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos k
  have hind := indep_shellValues_removeCells A amp lam₂ S (U := {y | (3 : ℝ) ^ k • y ∈ U})
    (V := {y | (3 : ℝ) ^ k • y ∈ V}) fun x hx y hy ↦ by
      have h := hUV _ hx _ hy
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg h3.le, mul_comm] at h
      exact (le_of_mul_le_mul_left h h3).trans (ShellField.norm_vec_le_vecNorm _)
  have hΦ : Measurable fun η : ShotConfig d ↦ bumpShell A amp (removeCells S η) :=
    (measurable_bumpShell A amp).comp (measurable_removeCells S)
  have hP (s : Set (ShellField d)) (hs : MeasurableSet s) :
      (noiseSeq d lam₂).map (removedSample γ A amp I) ((fun ω ↦ ω k) ⁻¹' s) =
        Q (ShellField.triadicScale γ k ⁻¹' s) := by
    rw [Measure.map_apply (measurable_removedSample γ A amp I) (measurable_pi_apply k hs),
      Measure.map_apply hΦ (ShellField.measurable_triadicScale γ k hs)]
    have h : removedSample γ A amp I ⁻¹' ((fun ω ↦ ω k) ⁻¹' s) =
        (fun η : ℤ → ShotConfig d ↦ η k) ⁻¹' (removedShell γ A amp I k ⁻¹' s) := by
      ext η
      simp only [Set.mem_preimage, removedSample_eq]
    rw [h]
    exact (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ shotNoise d lam₂) k).measure_preimage
      (measurable_removedShell γ A amp I k hs).nullMeasurableSet
  rw [Indep_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hs' := shellValues_le U s hs
  have ht' := shellValues_le V t ht
  rw [← Set.preimage_inter, hP _ (hs'.inter ht'), hP _ hs', hP _ ht', Set.preimage_inter]
  exact (Indep_iff _ _ _).1 hind _ _ (comap_triadicScale_shellValues_le γ k U _ ⟨s, hs, rfl⟩)
    (comap_triadicScale_shellValues_le γ k V _ ⟨t, ht, rfl⟩)

end QuenchedIntermittency.ShellGrowth
