module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldMoment
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.RemoveNoise
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Exports.ABKCellP3
import Mathlib.Probability.Independence.InfinitePi
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldLaw
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldRange

/-! # The sequence of the shells made of independent noises: (J1), (J2), (J3)

`sampleLaw d γ A amp lam₂` is the law of the independent shells `3^{γk} 𝐣_k(3^{-k}·)`, where every
`𝐣_k` has the law `bumpLaw d A amp lam₂`. It satisfies the scaling and independence assumptions and
(J1)–(J3), and its range of dependence holds for the σ-algebras of the point values. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 AnomalousScaling QuenchedIntermittency.OrderTilt
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The law of the independent scaled shells. -/
@[expose] noncomputable def sampleLaw (d : ℕ) (γ A amp : ℝ) (lam₂ : ℝ≥0) :
    ProbabilityMeasure (ℤ → ShellField d) :=
  ⟨(noiseSeq d lam₂).map (noiseSample γ A amp),
    (Measure.isProbabilityMeasure_map_iff (measurable_noiseSample γ A amp).aemeasurable).2
      inferInstance⟩

/-- Every entry of the shell is bounded, almost surely. -/
theorem ae_abs_bumpLaw_le {A amp : ℝ} (hA : 0 ≤ A) (hamp : 0 ≤ amp) (lam₂ : ℝ≥0) :
    ∀ᵐ j ∂(bumpLaw d A amp lam₂).toMeasure, ∀ x a b,
      |j x a b| ≤ shellConst d * (A * (1 + amp)) := by
  have hm : MeasurableSet
      {j : ShellField d | ∀ x a b, |j x a b| ≤ shellConst d * (A * (1 + amp))} := by
    have hcl : IsClosed
        {j : ShellField d | ∀ x a b, |j x a b| ≤ shellConst d * (A * (1 + amp))} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        isClosed_le (Continuous.abs ?_) continuous_const
      exact (continuous_eval x).matrix_elem a b
    exact hcl.measurableSet
  exact (ae_map_iff (measurable_bumpShell A amp).aemeasurable hm).2
    (ae_of_all _ fun η x a b ↦ abs_bumpShell_apply_le hA hamp η x a b)

/-- The law of the sequence is the product of the laws of the scaled shells. -/
theorem sampleLaw_toMeasure (γ A amp : ℝ) (lam₂ : ℝ≥0) :
    (sampleLaw d γ A amp lam₂).toMeasure =
      Measure.infinitePi fun k ↦ (bumpLaw d A amp lam₂).toMeasure.map (triadicScale γ k) := by
  change (noiseSeq d lam₂).map (noiseSample γ A amp) = _
  rw [← removedSample_empty, map_removedSample]
  refine congrArg Measure.infinitePi (funext fun k ↦ ?_)
  refine Eq.trans ?_
    (Measure.map_map (measurable_triadicScale γ k) (measurable_bumpShell A amp)).symm
  refine congrArg (fun f ↦ Measure.map f _) (funext fun η ↦ ?_)
  simp only [Function.comp_apply, removedShell, Finset.notMem_empty, ite_false, removeCells_empty]

private theorem isProbabilityMeasure_marginal (γ A amp : ℝ) (lam₂ : ℝ≥0) (k : ℤ) :
    IsProbabilityMeasure ((bumpLaw d A amp lam₂).toMeasure.map (triadicScale γ k)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_triadicScale γ k).aemeasurable).2 inferInstance

private theorem marginal_sampleLaw (γ A amp : ℝ) (lam₂ : ℝ≥0) (k : ℤ) :
    (sampleLaw d γ A amp lam₂).toMeasure.map (fun F ↦ F k) =
      (bumpLaw d A amp lam₂).toMeasure.map (triadicScale γ k) := by
  have := isProbabilityMeasure_marginal (d := d) γ A amp lam₂
  rw [sampleLaw_toMeasure]
  exact (measurePreserving_eval_infinitePi _ k).map_eq

theorem zeroShellLaw_sampleLaw (γ A amp : ℝ) (lam₂ : ℝ≥0) :
    zeroShellLaw (sampleLaw d γ A amp lam₂) = bumpLaw d A amp lam₂ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [zeroShellLaw, ProbabilityMeasure.toMeasure_map, marginal_sampleLaw]
  refine Eq.trans (congrArg (fun f ↦ Measure.map f _) (funext fun j ↦ ShellField.ext fun x ↦ ?_))
    Measure.map_id
  rw [triadicScale_apply, Int.cast_zero, mul_zero, zpow_zero, inv_one, one_smul]
  exact (congrArg (· • j x) (Real.rpow_zero 3)).trans (one_smul ℝ _)

/-- The scaling and independence assumptions. -/
theorem shellLawPrefix_sampleLaw (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) (A amp : ℝ)
    (lam₂ : ℝ≥0) : ShellLawPrefix d γ (sampleLaw d γ A amp lam₂) := by
  have := isProbabilityMeasure_marginal (d := d) γ A amp lam₂
  refine ⟨hd, hγ, hγ', ?_, fun k ↦ ?_⟩
  · rw [sampleLaw_toMeasure]
    exact iIndepFun_infinitePi (X := fun _ j ↦ j) fun _ ↦ measurable_id
  · refine ProbabilityMeasure.toMeasure_injective ?_
    rw [zeroShellLaw_sampleLaw, ProbabilityMeasure.toMeasure_map]
    exact marginal_sampleLaw γ A amp lam₂ k

/-! ## (J3) -/

/-- The law of the shell is invariant under the signed permutations. -/
theorem map_rotate_bumpLaw (A amp : ℝ) (lam₂ : ℝ≥0) {R : Mat d}
    (hR : IsSignedPermutationMatrix R) :
    (bumpLaw d A amp lam₂).toMeasure.map (ShellField.rotate R hR) =
      (bumpLaw d A amp lam₂).toMeasure := by
  have h := map_conjShell_shellLaw A amp lam₂ (R := matTranspose R)
    ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 hR.transpose_mul_self)
  exact h

private theorem map_sequence_eq (γ A amp : ℝ) (lam₂ : ℝ≥0) {Θ : ShellField d → ShellField d}
    (hΘ : Measurable Θ) (hcomm : ∀ k j, Θ (triadicScale γ k j) = triadicScale γ k (Θ j))
    (hinv : (bumpLaw d A amp lam₂).toMeasure.map Θ = (bumpLaw d A amp lam₂).toMeasure) :
    (sampleLaw d γ A amp lam₂).toMeasure.map (fun F k ↦ Θ (F k)) =
      (sampleLaw d γ A amp lam₂).toMeasure := by
  have := isProbabilityMeasure_marginal (d := d) γ A amp lam₂
  rw [sampleLaw_toMeasure, Measure.infinitePi_map_pi _ fun _ ↦ hΘ]
  refine congrArg Measure.infinitePi (funext fun k ↦ ?_)
  have hk := measurable_triadicScale (d := d) γ k
  rw [Measure.map_map hΘ hk, show Θ ∘ triadicScale γ k = triadicScale γ k ∘ Θ from
    funext fun j ↦ hcomm k j, ← Measure.map_map hk hΘ, hinv]

theorem shellLawJ3_sampleLaw (γ A amp : ℝ) (lam₂ : ℝ≥0) :
    ShellLawJ3 d (sampleLaw d γ A amp lam₂) := by
  constructor
  · intro R hR
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_map]
    refine map_sequence_eq γ A amp lam₂ (measurable_rotate R hR) (fun k j ↦ ?_)
      (map_rotate_bumpLaw A amp lam₂ hR)
    refine ShellField.ext fun x ↦ ?_
    rw [rotate_apply, triadicScale_apply, triadicScale_apply, rotate_apply, Matrix.mul_smul,
      Matrix.smul_mul, show matVecMul R ((((3 : ℝ) ^ k)⁻¹) • x) =
        ((3 : ℝ) ^ k)⁻¹ • matVecMul R x from Matrix.mulVec_smul R _ x]
  · refine ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_map]
    refine map_sequence_eq γ A amp lam₂ measurable_negate (fun k j ↦ ?_)
      (map_negate_shellLaw A amp lam₂)
    refine ShellField.ext fun x ↦ ?_
    rw [negate_apply, triadicScale_apply, triadicScale_apply, negate_apply, smul_neg]

/-! ## (J1) and (J2) -/

private theorem stronglyMeasurable_eval (x : Vec d) :
    StronglyMeasurable fun j : ShellField d ↦ j x :=
  Measurable.stronglyMeasurable (β := Fin d → Fin d → ℝ) (measurable_eval x)

private theorem integrable_apply_bumpLaw {A amp : ℝ} (hA : 0 ≤ A) (hamp : 0 ≤ amp) (lam₂ : ℝ≥0)
    (x : Vec d) : Integrable (fun j : ShellField d ↦ j x) (bumpLaw d A amp lam₂).toMeasure := by
  have hC : 0 ≤ shellConst d * (A * (1 + amp)) := by
    have := one_le_shellConst d
    positivity
  refine .of_bound (stronglyMeasurable_eval x).aestronglyMeasurable
    (shellConst d * (A * (1 + amp))) ?_
  filter_upwards [ae_abs_bumpLaw_le hA hamp lam₂] with j hj
  exact (Matrix.norm_le_iff hC).2 fun a b ↦ hj x a b

theorem shellLawJ1_sampleLaw [NeZero d] (γ : ℝ) {A amp : ℝ} (hA : 0 ≤ A) (hamp : 0 ≤ amp)
    (lam₂ : ℝ≥0) : ShellLawJ1 d (sampleLaw d γ A amp lam₂) := by
  have hρ : (sampleLaw d γ A amp lam₂).toMeasure.map (fun F ↦ F 0) =
      (bumpLaw d A amp lam₂).toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (zeroShellLaw_sampleLaw γ A amp lam₂)
  have h0 := (measurable_zeroShellMap (d := d)).aemeasurable
    (μ := (sampleLaw d γ A amp lam₂).toMeasure)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun z ↦ ?_, fun U V hU hV hUV ↦ ?_⟩
  · have h := integrable_apply_bumpLaw hA hamp lam₂ x
    rw [← hρ] at h
    exact h.comp_aemeasurable h0
  · have hs : AEStronglyMeasurable (fun j : ShellField d ↦ j x)
        ((sampleLaw d γ A amp lam₂).toMeasure.map fun F ↦ F 0) :=
      (stronglyMeasurable_eval x).aestronglyMeasurable
    refine (integral_map h0 hs).symm.trans ?_
    rw [hρ]
    have h1 := integral_map (μ := (bumpLaw d A amp lam₂).toMeasure)
      (measurable_negate (d := d)).aemeasurable
      (f := fun j : ShellField d ↦ j x) (stronglyMeasurable_eval x).aestronglyMeasurable
    rw [map_negate_shellLaw] at h1
    simp only [negate_apply, integral_neg] at h1
    exact (self_eq_neg (G := Fin d → Fin d → ℝ)).1 h1
  · rw [zeroShellLaw_sampleLaw]
    exact map_translate_shellLaw A amp lam₂ z
  · rw [zeroShellLaw_sampleLaw]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indep_shellValues_shellLaw A amp lam₂ fun x hx y hy ↦ hUV hx hy)
      (OrderTiltEvent.lihLocalSigma_le_shellValues hV))
      (OrderTiltEvent.lihLocalSigma_le_shellValues hU)

theorem shellLawJ2_sampleLaw (γ : ℝ) {A amp : ℝ} {lam₂ : ℝ≥0} (hA0 : 0 ≤ A) (hA : A ≤ Amax d)
    (hamp : 0 ≤ amp) (hlam : 3 ^ d * (lam₂ : ℝ) ≤ Real.exp (-(1 + amp) ^ 2)) :
    ShellLawJ2 d (sampleLaw d γ A amp lam₂) := by
  refine ⟨fun t ht ↦ ?_⟩
  have h := j2_tail_shellLaw hA0 hA hamp hlam ht
  rw [← zeroShellLaw_sampleLaw γ, zeroShellLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_zeroShellMap
      (measurableSet_lt measurable_const (j2Observable_measurable d))] at h
  exact h

/-- The range of dependence for the σ-algebras of the point values of the zero shell. -/
theorem indep_eval_sampleLaw [NeZero d] (γ A amp : ℝ) (lam₂ : ℝ≥0) {U V : Set (Vec d)}
    (hUV : ∀ x ∈ U, ∀ y ∈ V, √d ≤ Book.Ch02.vecNorm (x - y)) :
    Indep (⨆ x ∈ U, MeasurableSpace.comap (fun F : ℤ → ShellField d ↦ F 0 x) inferInstance)
      (⨆ x ∈ V, MeasurableSpace.comap (fun F : ℤ → ShellField d ↦ F 0 x) inferInstance)
      (sampleLaw d γ A amp lam₂).toMeasure := by
  have h := indep_shellValues_shellLaw A amp lam₂ hUV
  rw [← zeroShellLaw_sampleLaw γ, zeroShellLaw, ProbabilityMeasure.toMeasure_map] at h
  have h1 := (Algsuperdiff.Probability.indep_comap_iff_indep_map
    (measurable_zeroShellMap (d := d)).aemeasurable (shellValues_le U) (shellValues_le V)).2 h
  simp only [shellValues, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp] at h1
  exact h1

end QuenchedIntermittency.ShellGrowth
