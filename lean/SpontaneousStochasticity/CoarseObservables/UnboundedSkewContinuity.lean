module

public import SpontaneousStochasticity.CoarseObservables.TranslatedContinuity
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Translation
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # Multiscale continuity on the full skew subspace of L-infinity -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization (Vec Mat TriadicCube volumeMeasureOn matTranspose translateCube
  descendantTranslationShift openCubeSet descendantsAtScale openCubeSet_subset_of_mem_descendantsAtScale
  translateSet measurePreserving_addRight_restrict_translateSet)
open Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The a.e. skew subspace on an open cube, with its L-infinity topology. -/
abbrev CutoffSkewLp (U : Set (Vec d)) :=
  {k : Lp (Mat d) ∞ (volumeMeasureOn U) //
    ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x}

/-- Use the field's own norm as its pointwise ellipticity budget. -/
noncomputable def cutoffLinfFullTriadicFamily (Q : TriadicCube d)
    [NeZero d]
    (nu : {r : ℝ // 0 < r}) (k : CutoffSkewLp (openCubeSet Q)) : TriadicCoeffFamily d :=
  cutoffLinfTriadicFamily Q nu ‖k.1‖ ⟨k.1, le_rfl, k.2⟩

private theorem cutoff_translateCube_zero (Q : TriadicCube d) :
    translateCube (0 : Fin d → ℤ) Q = Q := by
  cases Q
  simp [translateCube]

private theorem cutoff_descendantTranslationShift_zero_vector (n : ℕ) :
    descendantTranslationShift n (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [descendantTranslationShift]

variable [NeZero d]

private theorem cutoff_multiscale_eq_of_descendant_aeeq (Q : TriadicCube d)
    (a b : TriadicCoeffFamily d)
    (he : ∀ R, openCubeSet R ⊆ openCubeSet Q → CoeffOn.AEEq (a.coeffOn R) (b.coeffOn R))
    (s : ℝ) (p q : MultiscaleExponent) (a₀ : Mat d) :
    LambdaSq Q s q a = LambdaSq Q s q b ∧
      lambdaSq Q s q a = lambdaSq Q s q b ∧
      HomogenizationErrorOnCube Q s p q a a₀ = HomogenizationErrorOnCube Q s p q b a₀ := by
  have hdesc (n : ℕ) (R : TriadicCube d) (hR : R ∈ descendantsAtScale Q (Q.scale - (n : ℤ))) :
      CoeffOn.AEEq (a.coeffOn R) (b.coeffOn R) :=
    he R (openCubeSet_subset_of_mem_descendantsAtScale
      (sub_le_self _ (by exact_mod_cast Nat.zero_le n)) hR)
  refine ⟨?_, ?_, ?_⟩
  · have h := LambdaSq_translateCube_of_coarseBMatrixNorm a b 0 Q s q (fun n R hR => by
      rw [cutoff_descendantTranslationShift_zero_vector, cutoff_translateCube_zero]
      unfold coarseBMatrixNorm
      rw [bCoarse_eq_ofAEEq (hdesc n R hR)])
    simpa only [cutoff_translateCube_zero] using h
  · have h := lambdaSq_translateCube_of_coarseSigmaStarInvMatrixNorm a b 0 Q s q (fun n R hR => by
      rw [cutoff_descendantTranslationShift_zero_vector, cutoff_translateCube_zero]
      unfold coarseSigmaStarInvMatrixNorm
      rw [sigmaStarInvCoarse_eq_ofAEEq (hdesc n R hR)])
    simpa only [cutoff_translateCube_zero] using h
  · have h := HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
      a b 0 Q s p q a₀ (fun n R hR => by
        rw [cutoff_descendantTranslationShift_zero_vector, cutoff_translateCube_zero]
        unfold normalizedBlockResponseMax normalizedBlockResponseValueSet
        simp only [doubledResponseJ_eq_ofAEEq (hdesc n R hR)])
    simpa only [cutoff_translateCube_zero] using h

/-- The multiscale quantities depend continuously on the full a.e. skew
subspace. Each point has a neighborhood with one common depth-tail bound. -/
theorem continuous_cutoffLinfFull_multiscale (Q : TriadicCube d)
    (nu : {r : ℝ // 0 < r}) {s : ℝ} (hs : 0 < s) (a₀ : Mat d)
    (p q : MultiscaleExponent) (hp : p.IsAdmissible) (hq : q.IsAdmissible) :
    let a := cutoffLinfFullTriadicFamily Q nu
    Continuous (fun k => LambdaSq Q s q (a k)) ∧
      Continuous (fun k => lambdaSq Q s q (a k)) ∧
      Continuous (fun k => HomogenizationErrorOnCube Q s p q (a k) a₀) := by
  let S := CutoffSkewLp (openCubeSet Q)
  let obs := fun a : TriadicCoeffFamily d =>
    (LambdaSq Q s q a, lambdaSq Q s q a, HomogenizationErrorOnCube Q s p q a a₀)
  have h : Continuous (fun k : S => obs (cutoffLinfFullTriadicFamily Q nu k)) := by
    rw [continuous_iff_continuousAt]
    intro k
    let K := ‖k.1‖ + 1
    let B : Set S := {v | ‖v.1‖ ≤ K}
    have hB : B ∈ 𝓝 k := (continuous_subtype_val.norm.continuousAt).eventually
      (eventually_le_nhds (show ‖k.1‖ < K by dsimp [K]; linarith))
    let g : B → CutoffSkewBall Q K := fun v => ⟨v.1.1, v.2, v.1.2⟩
    have hg : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hball : Continuous (fun v : CutoffSkewBall Q K => obs (cutoffLinfTriadicFamily Q nu K v)) :=
      (continuous_cutoffLinf_ellipticity Q nu K hs q hq).1.prodMk
        ((continuous_cutoffLinf_ellipticity Q nu K hs q hq).2.prodMk
          (continuous_cutoffLinf_defect Q nu K hs a₀ p q hp hq))
    have hcomp := hball.comp hg
    have he (v : B) : obs (cutoffLinfFullTriadicFamily Q nu v.1) =
        obs (cutoffLinfTriadicFamily Q nu K (g v)) := by
      obtain ⟨h₁, h₂, h₃⟩ := cutoff_multiscale_eq_of_descendant_aeeq Q _ _ (fun R hR =>
        (cutoffLinfTriadicFamily_ae_eq_on_descendant Q R hR nu ‖v.1.1‖
          ⟨v.1.1, le_rfl, v.1.2⟩).trans
          (cutoffLinfTriadicFamily_ae_eq_on_descendant Q R hR nu K (g v)).symm) s p q a₀
      exact Prod.ext h₁ (Prod.ext h₂ h₃)
    have hOn : ContinuousOn (fun v : S => obs (cutoffLinfFullTriadicFamily Q nu v)) B := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hcomp using 1
      exact funext he
    exact (hOn k (mem_of_mem_nhds hB)).continuousAt hB
  exact ⟨h.fst, h.snd.fst, h.snd.snd⟩

/-- On the translated cube, pull back both its coefficient and the lattice.
The multiscale observables are continuous on the full translated skew subspace. -/
theorem continuous_translatedCutoffLinfFull_multiscale (Q : TriadicCube d) (v : Vec d)
    (nu : {r : ℝ // 0 < r}) {s : ℝ} (hs : 0 < s) (a₀ : Mat d)
    (p q : MultiscaleExponent) (hp : p.IsAdmissible) (hq : q.IsAdmissible) :
    let hm := measurePreserving_addRight_restrict_translateSet v (openCubeSet Q)
    let a := fun k : CutoffSkewLp (translateSet v (openCubeSet Q)) =>
      cutoffLinfFullTriadicFamily Q nu
        ⟨Lp.compMeasurePreserving _ hm k.1, by
          filter_upwards [Lp.coeFn_compMeasurePreserving k.1 hm,
            hm.quasiMeasurePreserving.ae k.2] with x hx hskew
          rw [hx]
          exact hskew⟩
    Continuous (fun k => LambdaSq Q s q (a k)) ∧
      Continuous (fun k => lambdaSq Q s q (a k)) ∧
      Continuous (fun k => HomogenizationErrorOnCube Q s p q (a k) a₀) := by
  intro hm a
  have hg (h : ∀ k : CutoffSkewLp (translateSet v (openCubeSet Q)),
      ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
        matTranspose (Lp.compMeasurePreserving _ hm k.1 x) = -Lp.compMeasurePreserving _ hm k.1 x) :
      Continuous (fun k : CutoffSkewLp (translateSet v (openCubeSet Q)) =>
        (⟨Lp.compMeasurePreserving _ hm k.1, h k⟩ : CutoffSkewLp (openCubeSet Q))) :=
    ((Lp.isometry_compMeasurePreserving (E := Mat d) (p := ∞) hm).continuous.comp
      continuous_subtype_val).subtype_mk _
  obtain ⟨h₁, h₂, h₃⟩ := continuous_cutoffLinfFull_multiscale Q nu hs a₀ p q hp hq
  exact ⟨h₁.comp (hg _), h₂.comp (hg _), h₃.comp (hg _)⟩

end SpontaneousStochasticity.CoarseObservables
