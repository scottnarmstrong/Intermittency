module

public import AZCondensed.Model.Meas.Fields
public import AZCondensed.Frozen.Defs.PointRangeDependence
public import AZCondensed.Prelim.DirichletMap.Rotation
public import AZCondensed.Frozen.neZero_of_model
import AZCondensed.Model.Basic.Domains
import AZCondensed.Model.Measurability.ShellRange

/-! The restriction and rotation lemma. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Model

variable {d : ℕ}

/-- Lemma 3.4. Separated restrictions are independent through the specified cutoff. The solution,
atom and multiscale error have the local and joint measurability properties of clause (b). A rigid
motion transforms the affine solution by the stated additive constant, and the pulled-back shells
have the same law. -/
theorem restriction_and_rotation (M : ABKModel d) (hrange : PointRangeDependence M)
    (hI : IsRotationInvariant M) :
    letI : NeZero d := neZero_of_model M
    (∀ (l : ℤ) {U V : Set (Vec d)}, MeasurableSet U → MeasurableSet V →
      (∀ x ∈ U, ∀ y ∈ V, Real.sqrt d * (3 : ℝ) ^ l ≤ Book.Ch02.vecNorm (x - y)) →
      Indep (⨆ k ≤ l, ⨆ x ∈ U, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance)
        (⨆ k ≤ l, ⨆ y ∈ V, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k y) inferInstance) M.P.toMeasure) ∧
    (∀ (z : Vec d) (j L : ℤ) (b : Bool) (ξ : Vec d) {σ s : ℝ}, 0 < σ → 0 < s →
      ∀ (y : Vec d) (m : ℤ), cube y m ⊆ cube z j →
      let Q := cube z j
      let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨(cube_isDomain z j).1, (cube_isDomain z j).2.1⟩
      let a := localCoefficient M.nu z j L b
      let A (ω : ℤ → ShellField d) :=
        (continuous_memLp_cube (localCoefficient_continuous M z j L b ω) z j).toLp (a ω)
      let ha (ω : ℤ → ShellField d) : IsUniformlyElliptic Q (A ω) := uniformlyElliptic_of_ae_eq
        (continuous_memLp_cube (localCoefficient_continuous M z j L b ω) z j).coeFn_toLp.symm
        (uniformlyElliptic_of_continuous_scalar_symm hQ.2 M.nu_pos
          (localCoefficient_continuous M z j L b ω) (symmPart_localCoefficient M z j L b ω))
      let S (ω : ℤ → ShellField d) := solutionH1Graph hQ (ξ, 0, ⟨A ω, ha ω⟩)
      let J (ω : ℤ → ShellField d) := homogenizationAtom (cube y m) (a ω) σ
      let E (ω : ℤ → ShellField d) := homogenizationError y m s (a ω) σ
      let P (p : (ℤ → ShellField d) × Vec d × Matrix.orthogonalGroup (Fin d) ℝ) :=
        pullbackShells p.2.2.val p.2.1 p.1
      (@Measurable _ (h1GraphClosedSubmodule (U := Q)) _ (borel _) S ∧ Measurable J ∧ Measurable E) ∧
      (@Measurable _ (h1GraphClosedSubmodule (U := Q)) (localShellSigma M L Q) (borel _) S ∧
        @Measurable _ _ (localShellSigma M L Q) _ J ∧ @Measurable _ _ (localShellSigma M L Q) _ E) ∧
      (@Measurable _ (h1GraphClosedSubmodule (U := Q)) _ (borel _) (S ∘ P) ∧
        Measurable (J ∘ P) ∧ Measurable (E ∘ P))) ∧
    (∀ (R : Mat d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) (j : ℤ)
      (a : CoeffField d) (ha : IsUniformlyElliptic (rotCube R y j) a) (ξ : Vec d),
      let V := cube (0 : Vec d) j
      let hC : IsOpen V ∧ Bornology.IsBounded V :=
        ⟨(cube_isDomain 0 j).1, (cube_isDomain 0 j).2.1⟩
      let b := DirichletMap.rigidPull R y a
      let hb := DirichletMap.isUniformlyElliptic_rigidPull hR
        (DirichletMap.cube_zero_eq_preimage_rotCube hR y j) ha
      (fun x ↦ solutionFun (rotCube R y j) (AZCondensed.rotCube_isDomain hR y j) a ha ξ 0
        (matVecMul R (x + y))) =ᵐ[volume.restrict V]
        fun x ↦ solutionFun V hC b hb (matVecMul (matTranspose R) ξ) 0 x +
          vecDot ξ (matVecMul R y)) ∧
    (∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ y : Vec d,
      MeasurePreserving (pullbackShells R y) M.P.toMeasure M.P.toMeasure) := by
  let : NeZero d := neZero_of_model M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l U V hU hV hd
    exact indep_lowerShellPoints M hrange l hU hV hd
  · intro z j L b ξ σ s hσ hs y m hsub
    exact measurable_restricted_fields M z j L b ξ hσ hs y m hsub
  · intro R hR y j a ha ξ
    exact DirichletMap.solutionFun_rigidPull hR y j (a := a) ha ξ
  · intro R hR y
    obtain ⟨ht, hR', _, _⟩ := shellLaw_invariant M hI y R hR
    exact ht.comp hR'

end AZCondensed.Model
