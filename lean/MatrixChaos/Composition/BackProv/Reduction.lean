module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.compEulerBack
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Composition.BackProv.Null
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import MatrixChaos.Composition.BackProv.Measurable
import MatrixChaos.Composition.Driver.Euler
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # From the a.s. identification `Y_{s,t} = ψ̄_{s,t}` to the two statements on the backward flow

Let `F` be a `C¹` version of the backward flow, with derivative `J`, whose Euler compositions
converge in `L²`. If `φ_{s,t}⁻¹ = F` almost surely, then the `L²` statements of
`tendsto_compEulerBack` and the `compSigma`-measurability of `measurable_compSigma_compE` follow:
`L²` limits do not see null sets, and `compSigma` contains the measurable null sets
(`Null.lean`), while `Y_{s,t}(x)` and `E_{s,t}(x)` are measurable for every `ω`
(`Measurable.lean`).
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {J : Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}

/-- If `φ_{s,t}∘F = id` almost surely at each point and `F` is continuous, then `φ_{s,t}⁻¹ = F`
for almost every `ω`, as maps. -/
theorem compInvFlow_ae_eq_of_rightInverse (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (hFc : ∀ ω, Continuous (F ω)) (hinv : ∀ y, ∀ᵐ ω ∂P, φ s t ω (F ω y) = y) :
    ∀ᵐ ω ∂P, compInvFlow φ s t ω = F ω := by
  let D := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  filter_upwards [ae_all_iff.2 fun k => hinv (D k)] with ω hω
  have hid : φ s t ω ∘ F ω = id :=
    hD.equalizer ((hφ.diffeo s t hst ω).1.continuous.comp (hFc ω)) continuous_id
      (funext hω)
  funext y
  have := Function.leftInverse_invFun (hφ.diffeo s t hst ω).2.1.1 (F ω y)
  have h2 : φ s t ω (F ω y) = y := congrFun hid y
  rw [h2] at this
  exact this

private theorem jacobian_transpose_apply (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (jacobian (fun y => (f y : Fin d → ℝ)) x)ᵀ i j = fderiv ℝ f x (EuclideanSpace.single i 1) j := by
  simp [jacobian_eq_toMatrix_fderiv, LinearMap.toMatrix_apply]

/-- The `(i, j)` entry of the matrix of a linear map `M`, as a continuous linear functional. -/
private noncomputable abbrev backProvEntry (i j : Fin d) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))

private theorem entry_norm_le (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : ‖M (EuclideanSpace.single i 1) j‖ ≤ ‖M‖ :=
  (PiLp.norm_apply_le _ j).trans <| (M.le_opNorm _).trans (by simp)

/-- The `L²` statements of `tendsto_compEulerBack`, for a `C¹` version `F` of the backward flow
(with derivative `J`) that equals `φ_{s,t}⁻¹` almost surely. -/
theorem tendsto_compEulerBack_of_ae_eq {s t : ℝ≥0}
    (hFd : ∀ ω y, HasFDerivAt (F ω) (J ω y) y)
    (hae : ∀ᵐ ω ∂P, compInvFlow φ s t ω = F ω) (x : EuclideanSpace ℝ (Fin d))
    (hF : MemLp (fun ω => F ω x) 2 P ∧ Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - F ω x) 2 P) atTop (𝓝 0))
    (hJ : MemLp (fun ω => J ω x) 2 P ∧ Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω x) 2 P) atTop (𝓝 0)) :
    (MemLp (fun ω => compInvFlow φ s t ω x) 2 P ∧
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - compInvFlow φ s t ω x) 2 P)
        atTop (𝓝 0)) ∧
    TendstoInL2 P
      (fun (n : ℕ) ω => (jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ)
      atTop (fun ω => compE φ s t ω x) := by
  have hx : (fun ω => compInvFlow φ s t ω x) =ᵐ[P] fun ω => F ω x :=
    hae.mono fun ω h => congrFun h x
  have hE (i j : Fin d) : (fun ω => compE φ s t ω x i j) =ᵐ[P]
      fun ω => J ω x (EuclideanSpace.single i 1) j := by
    filter_upwards [hae] with ω h
    simp only [compE, jacobian_transpose_apply, compInvFlow] at h ⊢
    rw [h, (hFd ω x).fderiv]
  refine ⟨⟨hF.1.ae_eq hx.symm, hF.2.congr fun n =>
    eLpNorm_congr_ae (hx.mono fun ω h => by simp [h])⟩, fun i j => ?_, fun i j => ?_⟩
  · exact (backProvEntry i j).comp_memLp' hJ.1 |>.ae_eq (hE i j).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJ.2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hJ.2.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn
    have hm : AEStronglyMeasurable
        (fun ω => backProvEntry i j (fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω x)) P :=
      (backProvEntry i j).continuous.comp_aestronglyMeasurable (aestronglyMeasurable_of_eLpNorm_ne_top hn.ne)
    have heq : (fun ω => (jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ i j
        - compE φ s t ω x i j) =ᵐ[P]
        fun ω => backProvEntry i j (fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω x) := by
      filter_upwards [hE i j] with ω h
      rw [jacobian_transpose_apply, h]
      simp [backProvEntry]
    rw [eLpNorm_congr_ae heq]
    refine eLpNorm_mono_ae hm (Eventually.of_forall fun ω => ?_)
    simpa [backProvEntry] using entry_norm_le (fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω x) i j

private theorem measurable_entry {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {A : Ω' → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (h : Measurable A)
    (i j : Fin d) : Measurable fun ω => A ω (EuclideanSpace.single i 1) j :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable.comp
    ((ContinuousLinearMap.measurable_apply _).comp h)

/-- The `compSigma`-measurability statements of `measurable_compSigma_compE`, for a version `F`
of the backward flow that is `compSigma`-measurable with derivative `J`, if `φ_{s,t}⁻¹ = F`
almost surely. -/
theorem measurable_compSigma_compE_of_ae_eq (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (hFd : ∀ ω y, HasFDerivAt (F ω) (J ω y) y)
    (hae : ∀ᵐ ω ∂P, compInvFlow φ s t ω = F ω) (x : EuclideanSpace ℝ (Fin d))
    (hFm : Measurable[compSigma P W s t] fun ω => F ω x)
    (hJm : Measurable[compSigma P W s t] fun ω => J ω x) :
    Measurable[compSigma P W s t] (fun ω => compInvFlow φ s t ω x) ∧
      Measurable[compSigma P W s t] (fun ω => compE φ s t ω x) := by
  refine ⟨measurable_compSigma_of_ae_eq (hφ.measurable_compInvFlow hst x) hFm
    (hae.mono fun ω h => (congrFun h x).symm), ?_⟩
  refine measurable_compSigma_of_ae_eq (hφ.measurable_compE hst x)
    (f := fun ω => Matrix.of fun i j => J ω x (EuclideanSpace.single i 1) j)
    (@Matrix.measurable_iff _ _ ℝ _ Ω (compSigma P W s t) _ |>.2 fun i j =>
      measurable_entry hJm i j) ?_
  filter_upwards [hae] with ω h
  ext i j
  simp only [compE, compInvFlow] at h ⊢
  rw [jacobian_transpose_apply, h, (hFd ω x).fderiv]
  rfl

end MatrixChaos
