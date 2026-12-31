module

public import AnomalousScaling.Frozen.Defs.rotCube
public import AnomalousScaling.Prelim.Defs.Response
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Root.Defs.Stability

/-!
# Measurability of suprema of `𝔍`

`𝔍(Q;·,σ)` is continuous in the uniform topology on fields with symmetric part `ν Id`
(`AnomalousScaling.continuous_coarseJ_skewExt`), so suprema of `𝔍` over any family of skew perturbations are
measurable: the measurability convention of AZ §5.1 (`sections/05-preliminaries.tex:29`) for the
quantities of `sections/07-root.tex:43-50`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- **The measurability convention for `𝔍`** (`05:29`). Let `A ω` be fields with symmetric part
`ν Id`, continuous on the closure of the rotated cube `Q`, whose values there are
`mΩ`-measurable. Then the supremum of `𝔍(Q; A ω + κ k, σ)` over any family of continuous skew
perturbations `κ k` is `mΩ`-measurable. -/
theorem measurable_iSup_coarseJ {Ω ι : Type*} [MeasurableSpace Ω] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {ν σ : ℝ} (hν : 0 < ν)
    (_hσ : 0 < σ) {A : Ω → CoeffField d}
    (hAc : ∀ ω, ContinuousOn (A ω) (closure (rotCube R x l)))
    (hAs : ∀ ω, ∀ y ∈ closure (rotCube R x l), symmPart (A ω y) = ν • (1 : Mat d))
    (hAm : ∀ y ∈ closure (rotCube R x l), ∀ i j, Measurable fun ω ↦ A ω y i j)
    (κ : ι → CoeffField d) (S : Set ι) (hκc : ∀ k ∈ S, ContinuousOn (κ k) (closure (rotCube R x l)))
    (hκs : ∀ k ∈ S, ∀ y ∈ closure (rotCube R x l), symmPart (κ k y) = 0) :
    Measurable fun ω ↦ ⨆ k ∈ S,
      ENNReal.ofReal (coarseJ (rotCube R x l) (fun y ↦ A ω y + κ k y) σ) := by
  rcases eq_zero_or_neZero d with rfl | _
  · -- there are no unit vectors in dimension zero
    have h : ∀ a : CoeffField 0, coarseJ (rotCube R x l) a σ = 0 := fun a ↦ by
      have h0 : coarseJValueSet (rotCube R x l) a σ = ∅ :=
        Set.eq_empty_of_forall_notMem fun m ⟨e, he, _⟩ ↦ by
          rw [show e = 0 from Subsingleton.elim _ _, Book.Ch02.vecNorm, WithLp.toLp_zero,
            norm_zero] at he
          exact zero_ne_one he
      rw [coarseJ, h0, Real.sSup_empty]
    simp only [h]
    exact measurable_const
  set Q := rotCube R x l
  have hQ := rotCube_isDomain hR x l
  have : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 hQ.2.1.isCompact_closure
  borelize C(closure Q, Fin d → Fin d → ℝ)
  let r : ∀ a : CoeffField d, ContinuousOn a (closure Q) → C(closure Q, Fin d → Fin d → ℝ) :=
    fun a ha ↦ ⟨fun y i j ↦ a y i j, continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_id.matrix_elem i j).comp ha.domRestrict⟩
  let G : Ω → SkewField ν (closure Q) := fun ω ↦
    ⟨r (A ω) (hAc ω), fun y ↦ rootAdd_swap_of_symmPart (hAs ω y y.2)⟩
  have hG : Measurable G := Measurable.subtype_mk <| ContinuousMap.measurable_iff_eval.2 fun y ↦
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hAm y.1 y.2 i j
  -- adding the perturbation `κ k`
  let T : S → SkewField ν (closure Q) → SkewField ν (closure Q) := fun k b ↦
    ⟨b.1 + r (κ k) (hκc k k.2), fun y i j ↦ by
      have h := rootAdd_swap_of_symmPart (ν := 0)
        ((hκs k k.2 y y.2).trans (zero_smul ℝ (1 : Mat d)).symm) i j
      rw [mul_zero, zero_mul] at h
      change (b.1 y i j + κ k y i j) + (b.1 y j i + κ k y j i) = _
      rw [add_add_add_comm, h, add_zero]
      exact b.2 y i j⟩
  have hlsc : LowerSemicontinuous fun b : SkewField ν (closure Q) ↦
      ⨆ k : S, ENNReal.ofReal (coarseJ Q (skewExt (T k b)) σ) :=
    lowerSemicontinuous_iSup fun k ↦ (ENNReal.continuous_ofReal.comp
      ((continuous_coarseJ_skewExt (isOpenBoundedConvexDomain_rotCube hR x l) hQ.2.2 hν σ).comp
        ((continuous_subtype_val.add continuous_const).subtype_mk _))).lowerSemicontinuous
  convert hlsc.measurable.comp hG using 1
  funext ω
  rw [iSup_subtype']
  refine iSup_congr fun k ↦ congrArg _ (coarseJ_congr_ae ?_ σ)
  filter_upwards [ae_restrict_mem hQ.1.measurableSet] with y hy
  simp only [skewExt, dite_eq_left (subset_closure hy : y ∈ closure Q)]
  rfl

end AnomalousScaling.Root
