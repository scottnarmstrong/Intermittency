module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.Constancy.Dimensions
public import ScalarMultifractal.Constancy.Measures
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import Mathlib.Probability.Kernel.Basic
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Blocks.Symmetry
import ScalarMultifractal.SignedPerm.Action

/-! # The energy measures of all directions belong to the same classes (Section 10.3)

Source: `sections/10-typical.tex:106`. Let `V` be invariant under the signed permutations. The
directions `ξ` for which almost surely `μ_ξ|_V` is in a class form a linear space, invariant under the
signed permutations by the symmetry of the law. If it is nonzero, it contains all coordinate
directions, and the trace, the sum of the corresponding measures, is in the class. -/

public section

open MeasureTheory Set Homogenization AnomalousScaling IntermittentField QuenchedIntermittency
open QuenchedIntermittency.Flat
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.SignedPerm
open scoped ENNReal

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem norm_signed_le {R : Mat d} (hR : IsSignedPermutationMatrix R) (v : Vec d) :
    ‖matVecMul R v‖ ≤ ‖v‖ := by
  obtain ⟨πε, h⟩ := (signedPermEquiv d).surjective ⟨R, hR⟩
  rw [show R = (signedPermEquiv d πε).1 by rw [h], signedPermEquiv_mulVec]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ ?_
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm v (πε.1 i))
  dsimp only [signedPermVec]
  split <;> simp

private theorem mem_orthogonal {R : Mat d} (hR : IsSignedPermutationMatrix R) :
    R ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.mem_orthogonalGroup_iff _ _).2 hR.mul_transpose_self

/-- A signed permutation is an isometry of `ℝ^d` with the maximum norm. -/
private noncomputable def signedIsometry {R : Mat d} (hR : IsSignedPermutationMatrix R) : Vec d ≃ᵢ Vec d where
  toFun := matVecMul R
  invFun := matVecMul (matTranspose R)
  left_inv := matVecMul_transpose_matVecMul (mem_orthogonal hR)
  right_inv := matVecMul_matVecMul_transpose (mem_orthogonal hR)
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have hs : matVecMul R x - matVecMul R y = matVecMul R (x - y) := (Matrix.mulVec_sub R x y).symm
    rw [dist_eq_norm, dist_eq_norm, hs]
    refine le_antisymm (norm_signed_le hR _) ?_
    conv_lhs => rw [← matVecMul_transpose_matVecMul (mem_orthogonal hR) (x - y)]
    exact norm_signed_le hR.transpose _

/-- A direction does not charge a set exactly when it is in the kernel of the mass of the set. -/
private theorem scalarMeasure_eq_zero_iff {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (ξ : Vec d) {E : Set (Vec d)} (hE : MeasurableSet E) :
    scalarMeasure (some ξ) A hA E = 0 ↔ matVecMul (A E) ξ = 0 := by
  have h := (hA E hE).dotProduct_mulVec_zero_iff (x := ξ)
  have h0 := (hA E hE).dotProduct_mulVec_nonneg ξ
  rw [star_trivial] at h h0
  refine Iff.trans ?_ h
  rw [show scalarMeasure (some ξ) A hA E = _ from slopeEnergyMeasure_apply hA ξ hE, ENNReal.ofReal_eq_zero]
  exact ⟨fun h' ↦ le_antisymm h' h0, fun h' ↦ h'.le⟩

private theorem restrict_ac {ρ ρ' : Measure (Vec d)} (h : ∀ E, MeasurableSet E → ρ' E = 0 → ρ E = 0)
    (V : Set (Vec d)) : ρ.restrict V ≪ ρ'.restrict V :=
  (Measure.AbsolutelyContinuous.mk fun E hE h' ↦ h E hE h').restrict V

/-- The class of a direction is inherited by the combinations of directions. -/
private theorem class_comb {I : Measure (Vec d) → Prop} (hI : IsNullClass I) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (V : Set (Vec d)) {ξ η : Vec d}
    (hξ : I ((scalarMeasure (some ξ) A hA).restrict V)) (hη : I ((scalarMeasure (some η) A hA).restrict V))
    (a b : ℝ) : I ((scalarMeasure (some (a • ξ + b • η)) A hA).restrict V) := by
  have := fun ζ ↦ isFiniteMeasure_scalarMeasure (some ζ) hA
  have h := hI.add _ _ hξ hη
  rw [← Measure.restrict_add] at h
  refine hI.of_ac (restrict_ac (fun E hE h0 ↦ ?_) V) h
  rw [Measure.add_apply, add_eq_zero, scalarMeasure_eq_zero_iff hA _ hE, scalarMeasure_eq_zero_iff hA _ hE] at h0
  rw [scalarMeasure_eq_zero_iff hA _ hE]
  refine (Matrix.mulVec_add _ _ _).trans ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact (congrArg₂ (fun u v ↦ a • u + b • v) h0.1 h0.2).trans (by simp)

private theorem class_trace {I : Measure (Vec d) → Prop} (hI : IsNullClass I) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (V : Set (Vec d))
    (h : ∀ i, I ((scalarMeasure (some (basisVec i)) A hA).restrict V)) :
    I ((scalarMeasure none A hA).restrict V) := by
  have hs (S : Finset (Fin d)) : I ((∑ l ∈ S, scalarMeasure (some (basisVec l)) A hA).restrict V) := by
    induction S using Finset.cons_induction with
    | empty => simpa using hI.zero
    | cons l S hl ih =>
      rw [Finset.sum_cons, Measure.restrict_add]
      exact hI.add _ _ (h l) ih
  rw [scalarMeasure_none_eq_sum hA]
  exact hs _

private theorem class_of_trace {I : Measure (Vec d) → Prop} (hI : IsNullClass I) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (V : Set (Vec d)) (ξ : Vec d)
    (h : I ((scalarMeasure none A hA).restrict V)) : I ((scalarMeasure (some ξ) A hA).restrict V) := by
  have := fun s ↦ isFiniteMeasure_scalarMeasure s hA
  refine hI.of_ac (restrict_ac (fun E hE h0 ↦ ?_) V) h
  rw [show scalarMeasure none A hA E = _ from traceMeasure_apply hA hE, ENNReal.ofReal_eq_zero] at h0
  have hz : A E = 0 := (hA E hE).trace_eq_zero_iff.1 (le_antisymm h0 (hA E hE).trace_nonneg)
  rw [scalarMeasure_eq_zero_iff hA _ hE, hz]
  exact Matrix.zero_mulVec ξ

/-- Restriction to a measurable set keeps a family of measures measurable. -/
theorem measurable_restrict_family {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {V : Set X}
    (hV : MeasurableSet V) {κ : Ω → Measure X} (hκ : Measurable κ) : Measurable fun ω ↦ (κ ω).restrict V :=
  (ProbabilityTheory.Kernel.restrict ⟨κ, hκ⟩ hV).measurable

/-- The measure of the direction `ζ` for the conjugated matrix measure. -/
private theorem scalarMeasure_conj {R : Mat d} (hR : IsSignedPermutationMatrix R)
    {A A' : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hA' : ∀ E, MeasurableSet E → (A' E).PosSemidef) (h : A = One.Blocks.conjMeasure R A') (ζ : Vec d) :
    (scalarMeasure (some ζ) A hA).map (signedIsometry hR).symm =
      scalarMeasure (some (matVecMul (matTranspose R) ζ)) A' hA' := by
  have hφ' := (signedIsometry hR).symm.toHomeomorph.measurableEmbedding
  ext E hE
  have hE' : MeasurableSet ((signedIsometry hR).symm ⁻¹' E) := hφ'.measurable hE
  have hp : matVecMul R ⁻¹' ((signedIsometry hR).symm ⁻¹' E) = E := by
    ext x
    change (signedIsometry hR).symm (signedIsometry hR x) ∈ E ↔ _
    rw [IsometryEquiv.symm_apply_apply]
  refine (hφ'.map_apply _ E).trans ?_
  change scalarMeasure (some ζ) A hA ((signedIsometry hR).symm ⁻¹' E) = _
  rw [show scalarMeasure (some ζ) A hA _ = _ from slopeEnergyMeasure_apply hA ζ hE',
    show scalarMeasure (some _) A' hA' E = _ from slopeEnergyMeasure_apply hA' _ hE, h,
    One.Blocks.conjMeasure_apply R A' hE', hp]
  congr 1
  simp only [vecDot, matVecMul, matTranspose]
  change ζ ⬝ᵥ (R * A' E * R.transpose).mulVec ζ = R.transpose.mulVec ζ ⬝ᵥ (A' E).mulVec (R.transpose.mulVec ζ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **All directions belong to the same classes.** For a set `V` invariant under the signed permutations,
a direction is almost surely in an admissible class on `V` exactly when the trace is. -/
theorem ae_class_iff (M : ABKModel d) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    {κ : Option (Vec d) → (ℤ → ShellField d) → Measure (Vec d)} (hκ : ∀ s ω, IsFiniteMeasure (κ s ω))
    (hκm : ∀ s, Measurable (κ s)) (hκ0 : ∀ s ω, κ s ω (qiholder_Dbar d)ᶜ = 0)
    (hκA : ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ s, κ s ω = scalarMeasure s (μ ω) hA)
    {I : Measure (Vec d) → Prop} (hI : IsAdmissible I) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVR : ∀ R : Mat d, IsSignedPermutationMatrix R → ∀ x, matVecMul R x ∈ V ↔ x ∈ V) {ξ : Vec d} (hξ : ξ ≠ 0) :
    (∀ᵐ ω ∂M.P.toMeasure, I ((κ (some ξ) ω).restrict V)) ↔ ∀ᵐ ω ∂M.P.toMeasure, I ((κ none ω).restrict V) := by
  have hK : Bornology.IsBounded (qiholder_Dbar d) := Metric.isBounded_closedBall
  have hr0 (s ω) : (κ s ω).restrict V (qiholder_Dbar d)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (hκ0 s ω).le) bot_le
  have hIm (s : Option (Vec d)) : MeasurableSet {ω | I ((κ s ω).restrict V)} :=
    hI.meas (fun ω ↦ inferInstance) (measurable_restrict_family hV (hκm s)) hK (hr0 s)
  let Q (ζ : Vec d) : Prop := ∀ᵐ ω ∂M.P.toMeasure, I ((κ (some ζ) ω).restrict V)
  have hcomb {ζ η : Vec d} (hζ : Q ζ) (hη : Q η) (a b : ℝ) : Q (a • ζ + b • η) := by
    filter_upwards [hζ, hη, hκA] with ω h₁ h₂ ⟨hA, h⟩
    rw [h] at h₁ h₂ ⊢
    exact class_comb hI.toIsNullClass hA V h₁ h₂ a b
  have hsig {R : Mat d} (hR : IsSignedPermutationMatrix R) {ζ : Vec d} (hζ : Q ζ) :
      Q (matVecMul (matTranspose R) ζ) := by
    have hlaw : MeasurePreserving (envPull (d := d) R 0) M.P.toMeasure M.P.toMeasure :=
      ⟨measurable_envPull R 0, map_envPull M hrot (mem_orthogonal hR) 0⟩
    change ∀ᵐ ω ∂M.P.toMeasure, _
    rw [← hlaw.map_eq, ae_map_iff hlaw.measurable.aemeasurable (hIm _)]
    filter_upwards [hζ, hκA, hlaw.quasiMeasurePreserving.ae hκA, One.Blocks.ae_eq_conj_map M hrot hμ hR]
      with ω h₁ ⟨hA, h⟩ ⟨hA', h'⟩ hω
    have h₂ := hI.symm inferInstance hK (hr0 (some ζ) ω) (signedIsometry hR).symm h₁
    have hφ' := (signedIsometry hR).symm.toHomeomorph.measurableEmbedding
    have hpre : (signedIsometry hR).symm ⁻¹' V = V := by
      ext x
      exact (hVR _ hR.transpose x)
    have he : ((κ (some ζ) ω).restrict V).map (signedIsometry hR).symm =
        ((κ (some ζ) ω).map (signedIsometry hR).symm).restrict V := by
      conv_lhs => rw [← hpre]
      exact (Measure.restrict_map hφ'.measurable hV).symm
    rw [he, h, scalarMeasure_conj hR hA hA' hω, ← h'] at h₂
    exact h₂
  have hperm (πε : Equiv.Perm (Fin d) × (Fin d → Bool)) {ζ : Vec d} (hζ : Q ζ) : Q (signedPermVec πε ζ) := by
    have h := hsig (signedPermEquiv d πε).2.transpose hζ
    rwa [show matTranspose (matTranspose (signedPermEquiv d πε).1) = (signedPermEquiv d πε).1 from
      Matrix.transpose_transpose _, signedPermEquiv_mulVec] at h
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
    have hbi : Q (basisVec i) := by
      have h' := hcomb h (hperm (1, fun k ↦ decide (k = i)) h) (2 * ξ i)⁻¹ (-(2 * ξ i)⁻¹)
      convert h' using 1
      funext k
      have hi' : ξ i ≠ 0 := hi
      by_cases hk : k = i
      · subst hk
        simp [basisVec, signedPermVec]
        field_simp
        norm_num
      · simp [basisVec, signedPermVec, hk]
    have hb (j : Fin d) : Q (basisVec j) := by
      have h' := hperm (Equiv.swap i j, fun _ ↦ false) hbi
      convert h' using 1
      funext k
      simp [basisVec, signedPermVec, Pi.single_apply, Equiv.swap_apply_eq_iff]
    filter_upwards [ae_all_iff.2 hb, hκA] with ω hω ⟨hA, h'⟩
    simp only [h'] at hω ⊢
    exact class_trace hI.toIsNullClass hA V hω
  · intro h
    filter_upwards [h, hκA] with ω hω ⟨hA, h'⟩
    rw [h'] at hω ⊢
    exact class_of_trace hI.toIsNullClass hA V ξ hω

end ScalarMultifractal.Constancy
