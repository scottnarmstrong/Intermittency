module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.RemoveSample
public import AnomalousScaling.Frozen.Defs.IsShellModel
import Mathlib.Probability.Independence.InfinitePi
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.NoisePattern

/-! # The law of the sample without the noise near the active cubes

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise.
`noiseSeq d lam₂` is the law of the independent noises of all scales.

* The law of a model whose zero shell has the law `bumpLaw d A amp lam₂` is the law of `noiseSample`
  (`modelLaw_eq_map_noise`).
* The removed sample is independent of the noise in the removed boxes
  (`indepFun_removedSample_boxNoise`).
* A box is empty with probability at least `exp (-2·4^d)` when `lam₂ ≤ 1` (`le_noiseSeq_emptyBox`).
* The law of the removed sample is absolutely continuous with respect to the law of the full one. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped NNReal ENNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The law of the independent noises of all scales. -/
@[expose] noncomputable def noiseSeq (d : ℕ) (lam₂ : ℝ≥0) : Measure (ℤ → ShotConfig d) :=
  Measure.infinitePi fun _ ↦ shotNoise d lam₂

instance (d : ℕ) (lam₂ : ℝ≥0) : IsProbabilityMeasure (noiseSeq d lam₂) := by
  unfold noiseSeq
  infer_instance

/-- The shell `k` of the removed sample as a function of the noise of the scale `k`. -/
@[expose] noncomputable def removedShell (γ A amp : ℝ) (I : Finset ℤ) (k : ℤ) (η : ShotConfig d) :
    ShellField d :=
  ShellField.triadicScale γ k
    (bumpShell A amp (removeCells (if k ∈ I then ↑(boxCells d) else ∅) η))

theorem measurable_removedShell (γ A amp : ℝ) (I : Finset ℤ) (k : ℤ) :
    Measurable (removedShell (d := d) γ A amp I k) :=
  (ShellField.measurable_triadicScale γ k).comp
    ((measurable_bumpShell A amp).comp (measurable_removeCells _))

theorem removedSample_eq (γ A amp : ℝ) (I : Finset ℤ) (η : ℤ → ShotConfig d) (k : ℤ) :
    removedSample γ A amp I η k = removedShell γ A amp I k (η k) := by
  by_cases hk : k ∈ I
  · simp only [removedSample, noiseSample, removeBoxes, removedShell, hk, ite_true, removeBox]
  · simp only [removedSample, noiseSample, removeBoxes, removedShell, hk, ite_false,
      removeCells_empty]

theorem measurable_removedSample (γ A amp : ℝ) (I : Finset ℤ) :
    Measurable (removedSample (d := d) γ A amp I) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  simp only [removedSample_eq]
  exact (measurable_removedShell γ A amp I k).comp (measurable_pi_apply k)

/-- Without scales in `I` nothing is removed. -/
@[simp] theorem removedSample_empty (γ A amp : ℝ) :
    removedSample (d := d) γ A amp ∅ = noiseSample γ A amp :=
  funext fun η ↦ funext fun k ↦ removedSample_of_notMem γ A amp (Finset.notMem_empty k) η

theorem measurable_noiseSample (γ A amp : ℝ) : Measurable (noiseSample (d := d) γ A amp) :=
  removedSample_empty (d := d) γ A amp ▸ measurable_removedSample γ A amp ∅

/-- The shells of the removed sample are independent. -/
theorem map_removedSample (γ A amp : ℝ) (lam₂ : ℝ≥0) (I : Finset ℤ) :
    (noiseSeq d lam₂).map (removedSample γ A amp I) =
      Measure.infinitePi fun k ↦ (shotNoise d lam₂).map (removedShell γ A amp I k) := by
  rw [noiseSeq, ← Measure.infinitePi_map_pi _ fun k ↦ measurable_removedShell γ A amp I k]
  exact congrArg (fun f ↦ Measure.map f _)
    (funext fun η ↦ funext fun k ↦ removedSample_eq γ A amp I η k)

/-- The law of a model whose zero shell has the law `bumpLaw d A amp lam₂` is the law of the sample
made of the independent noises. -/
theorem modelLaw_eq_map_noise (M : ABKModel d) {A amp : ℝ} {lam₂ : ℝ≥0}
    (hρ : ShellField.zeroShellLaw M.P = bumpLaw d A amp lam₂) :
    M.P.toMeasure = (noiseSeq d lam₂).map (noiseSample M.gamma A amp) := by
  have h := M.shellPrefix.independent.map_fun_eq_infinitePi_map fun k ↦ measurable_pi_apply k
  rw [show (fun (ω : ℤ → ShellField d) (k : ℤ) ↦ ω k) = id from rfl, Measure.map_id] at h
  rw [h, ← removedSample_empty, map_removedSample]
  refine congrArg Measure.infinitePi (funext fun k ↦ ?_)
  have hk := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
  rw [hρ, ProbabilityMeasure.toMeasure_map] at hk
  refine hk.trans ((Measure.map_map (ShellField.measurable_triadicScale _ _)
    (measurable_bumpShell A amp)).trans (congrArg (fun f ↦ Measure.map f _) (funext fun η ↦ ?_)))
  simp only [Function.comp_apply, removedShell, Finset.notMem_empty, ite_false, removeCells_empty]

/-! ## Independence of the removed noise -/

/-- The noise in the boxes `3^k [-2,2)^d`, `k ∈ I`. -/
@[expose] def boxNoise (I : Finset ℤ) (η : ℤ → ShotConfig d) :
    ↥(I ×ˢ boxCells d) → ℕ × (ℕ → (Fin d → ℝ) × Mat d) :=
  fun p ↦ η p.1.1 p.1.2

theorem measurable_boxNoise (I : Finset ℤ) : Measurable (boxNoise (d := d) I) :=
  measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)

/-- The noise off the boxes. -/
private def offNoise (I : Finset ℤ) (η : ℤ → ShotConfig d) :
    {p // p ∉ I ×ˢ boxCells d} → ℕ × (ℕ → (Fin d → ℝ) × Mat d) :=
  fun p ↦ η p.1.1 p.1.2

private theorem indepFun_offNoise_boxNoise (lam₂ : ℝ≥0) (I : Finset ℤ) :
    IndepFun (offNoise (d := d) I) (boxNoise I) (noiseSeq d lam₂) := by
  have hcell : iIndepFun (fun (p : ℤ × (Fin 2 × (Fin d → ℤ))) (η : ℤ → ShotConfig d) ↦ η p.1 p.2)
      (noiseSeq d lam₂) :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x ↦ x) _ fun _ _ ↦ measurable_id
  have hm (p : ℤ × (Fin 2 × (Fin d → ℤ))) : Measurable fun η : ℤ → ShotConfig d ↦ η p.1 p.2 :=
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have h := indep_iSup_of_disjoint (fun p ↦ (hm p).comap_le) hcell.iIndep
    (S := {p | p ∉ I ×ˢ boxCells d}) (T := {p | p ∈ I ×ˢ boxCells d})
    (Set.disjoint_left.2 fun _ h1 h2 ↦ h1 h2)
  rw [IndepFun_iff_Indep]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    iSup_subtype]
  exact h

open scoped Classical in
/-- **The removed sample is independent of the noise in the removed boxes.** -/
theorem indepFun_removedSample_boxNoise (γ A amp : ℝ) (lam₂ : ℝ≥0) (I : Finset ℤ) :
    IndepFun (removedSample γ A amp I) (boxNoise I) (noiseSeq d lam₂) := by
  let fill (u : {p // p ∉ I ×ˢ boxCells d} → ℕ × (ℕ → (Fin d → ℝ) × Mat d)) : ℤ → ShotConfig d :=
    fun k c ↦ if h : (k, c) ∉ I ×ˢ boxCells d then u ⟨(k, c), h⟩ else (0, fun _ ↦ 0)
  have hfill : Measurable fill := by
    refine measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun c ↦ ?_
    by_cases h : (k, c) ∉ I ×ˢ boxCells d
    · simp only [fill, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [fill, dite_eq_right h]
      exact measurable_const
  have heq : removedSample γ A amp I = (removedSample γ A amp I ∘ fill) ∘ offNoise (d := d) I := by
    funext η
    refine removedSample_congr γ A amp I fun k c hkc ↦ ?_
    have h : (k, c) ∉ I ×ˢ boxCells d := fun h ↦
      hkc (Finset.mem_product.1 h).1 (Finset.mem_product.1 h).2
    simp only [fill, dite_eq_left h, offNoise]
  rw [heq]
  exact (indepFun_offNoise_boxNoise lam₂ I).comp
    ((measurable_removedSample γ A amp I).comp hfill) measurable_id

/-! ## Empty boxes -/

/-- The noises whose box at the scale `k` is empty. -/
@[expose] def emptyBox (d : ℕ) (k : ℤ) : Set (ℤ → ShotConfig d) :=
  {η | ∀ c ∈ boxCells d, (η k c).1 = 0}

/-- The configurations of one scale with an empty box have probability at least `exp (-2·4^d)`. -/
private theorem le_shotNoise_empty {lam₂ : ℝ≥0} (hlam : lam₂ ≤ 1) :
    ENNReal.ofReal (Real.exp (-(2 * 4 ^ d))) ≤
      shotNoise d lam₂ {η | ∀ c ∈ boxCells d, (η c).1 = 0} := by
  rw [shotNoise, noise_empty]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
  have h : ∀ c ∈ boxCells d, ((![1, lam₂] c.1 : ℝ≥0) : ℝ) ≤ 1 := fun c _ ↦ by
    have hs : ∀ s : Fin 2, ![1, lam₂] s ≤ 1 := by
      rw [Fin.forall_fin_two]
      exact ⟨le_rfl, hlam⟩
    exact_mod_cast hs c.1
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [card_boxCells, nsmul_eq_mul, mul_one]
  push_cast
  rfl

private theorem measurableSet_empty_box :
    MeasurableSet {η : ShotConfig d | ∀ c ∈ boxCells d, (η c).1 = 0} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦
    (measurable_fst.comp (measurable_pi_apply c)) (measurableSet_singleton 0)

/-- `P[V_k] ≥ exp (-2·4^d)`: the box at the scale `k` is empty with a probability which is bounded
below in terms of the dimension, if the intensity of the heavy points is at most one. -/
theorem le_noiseSeq_emptyBox {lam₂ : ℝ≥0} (hlam : lam₂ ≤ 1) (k : ℤ) :
    ENNReal.ofReal (Real.exp (-(2 * 4 ^ d))) ≤ noiseSeq d lam₂ (emptyBox d k) := by
  refine (le_shotNoise_empty hlam).trans_eq ?_
  exact ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ shotNoise d lam₂) k).measure_preimage
    measurableSet_empty_box.nullMeasurableSet).symm

/-- All boxes at the scales `k ∈ I` are empty with positive probability. -/
private theorem noiseSeq_emptyBoxes_ne_zero {lam₂ : ℝ≥0} (hlam : lam₂ ≤ 1) (I : Finset ℤ) :
    noiseSeq d lam₂ {η | ∀ k ∈ I, η ∈ emptyBox d k} ≠ 0 := by
  have h : {η | ∀ k ∈ I, η ∈ emptyBox d k} =
      Set.pi I fun _ ↦ {η : ShotConfig d | ∀ c ∈ boxCells d, (η c).1 = 0} := rfl
  rw [h, noiseSeq, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_empty_box]
  exact Finset.prod_ne_zero_iff.2 fun _ _ ↦
    ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (le_shotNoise_empty hlam)).ne'

/-- The law of the removed sample is absolutely continuous with respect to the law of the sample. -/
theorem map_removedSample_absolutelyContinuous (γ A amp : ℝ) {lam₂ : ℝ≥0} (hlam : lam₂ ≤ 1)
    (I : Finset ℤ) :
    (noiseSeq d lam₂).map (removedSample γ A amp I) ≪
      (noiseSeq d lam₂).map (noiseSample γ A amp) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.map_apply (measurable_noiseSample γ A amp) hs] at h0
  rw [Measure.map_apply (measurable_removedSample γ A amp I) hs]
  let t : Set (↥(I ×ˢ boxCells d) → ℕ × (ℕ → (Fin d → ℝ) × Mat d)) := {u | ∀ p, (u p).1 = 0}
  have ht : MeasurableSet t := by
    simp only [t, Set.ofPred_forall]
    exact MeasurableSet.iInter fun p ↦
      (measurable_fst.comp (measurable_pi_apply p)) (measurableSet_singleton 0)
  have hV : {η | ∀ k ∈ I, η ∈ emptyBox d k} = boxNoise (d := d) I ⁻¹' t := by
    ext η
    exact ⟨fun h p ↦ h p.1.1 (Finset.mem_product.1 p.2).1 p.1.2 (Finset.mem_product.1 p.2).2,
      fun h k hk c hc ↦ h ⟨(k, c), Finset.mem_product.2 ⟨hk, hc⟩⟩⟩
  have hprod := (indepFun_removedSample_boxNoise (d := d) γ A amp lam₂ I).measure_inter_preimage_eq_mul
    s t hs ht
  have hzero : noiseSeq d lam₂ (removedSample γ A amp I ⁻¹' s ∩ boxNoise I ⁻¹' t) = 0 := by
    refine measure_mono_null (fun η hη ↦ ?_) h0
    have hη2 : ∀ k ∈ I, η ∈ emptyBox d k := (Set.ext_iff.1 hV η).2 hη.2
    have heq : removedSample γ A amp I η = noiseSample γ A amp η := funext fun k ↦ by
      by_cases hk : k ∈ I
      · exact removedSample_of_empty γ A amp I (hη2 k hk)
      · exact removedSample_of_notMem γ A amp hk η
    exact (congrArg (· ∈ s) heq).mp hη.1
  rw [hzero, ← hV] at hprod
  exact (mul_eq_zero.1 hprod.symm).resolve_right (noiseSeq_emptyBoxes_ne_zero hlam I)

end QuenchedIntermittency.ShellGrowth
