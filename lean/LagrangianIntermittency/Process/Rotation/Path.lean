module

public import LagrangianIntermittency.Paths.RotationBind.Transfer
public import Mathlib.Probability.Martingale.Basic

/-!
# Transfer from an axis-parallel set `V` to the rotated set `U = RV` (07:32)

For `R` orthogonal and `U = matVecMul R '' V`: change of variables on `U`, its closure and
frontier, the exit time of `U` along `p` as the exit time of `V` along `rotPath R p = Rᵗ ∘ p`, and
the transfer of integrals and of martingales from the law of `rotPath R` back to the law of the
path. Together with `Paths.cutoffDiffusion_rotation` these move Proposition 4.4(b),(c) from `V` to
`U`.
-/

public section

open MeasureTheory Homogenization MarkovProcess AnomalousScaling LagrangianIntermittency.Paths
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Process

variable {d : ℕ} {R : Mat d}

/-- `∫⁻_{RV} F = ∫⁻_V F(R·)`, for every `F`. -/
theorem ljrot_lintegral_image (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (V : Set (Vec d))
    (F : Vec d → ℝ≥0∞) :
    ∫⁻ y in matVecMul R '' V, F y = ∫⁻ x in V, F (matVecMul R x) :=
  ((lirot_measurePreserving hR V).lintegral_comp_emb
    ((Matrix.mulVecLin R).continuous_of_finiteDimensional.measurableEmbedding
      (Function.LeftInverse.injective (matVecMul_transpose_matVecMul hR))) F).symm

/-- A property holds a.e. on `RV` if and only if it holds at `Rx` for a.e. `x ∈ V`. -/
theorem ljrot_ae_image (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (V : Set (Vec d))
    (P : Vec d → Prop) :
    (∀ᵐ y ∂volume.restrict (matVecMul R '' V), P y) ↔
      ∀ᵐ x ∂volume.restrict V, P (matVecMul R x) := by
  rw [← (lirot_measurePreserving hR V).map_eq]
  exact ((Matrix.mulVecLin R).continuous_of_finiteDimensional.measurableEmbedding
    (Function.LeftInverse.injective (matVecMul_transpose_matVecMul hR))).ae_map_iff


/-- The frontier of `RV` is `R` of the frontier of `V`. -/
theorem ljrot_frontier_image (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (V : Set (Vec d)) :
    frontier (matVecMul R '' V) = matVecMul R '' frontier V :=
  ((Matrix.UnitaryGroup.toLinearEquiv ⟨R, hR⟩).toContinuousLinearEquiv.toHomeomorph.image_frontier
    V).symm

/-- `rotPath Rᵗ` inverts `rotPath R`. -/
theorem ljrot_rotPath_transpose_rotPath (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (p : ContinuousPath (Vec d)) : rotPath (matTranspose R) (rotPath R p) = p :=
  (lirot_pathEquiv hR).apply_symm_apply p

/-- `T(RV)` along `p` is `T(V)` along `Rᵗ ∘ p`. -/
theorem ljrot_exitTime (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (V : Set (Vec d))
    (p : ContinuousPath (Vec d)) :
    ContinuousPath.exitTime (matVecMul R '' V) p = ContinuousPath.exitTime V (rotPath R p) := by
  rw [← lirot_exitTime_rotPath hR V (rotPath R p), ljrot_rotPath_transpose_rotPath hR]

/-- Integrals of functionals of `Rᵗ ∘ p` are integrals against the law of `Rᵗ ∘ p`; no
measurability of the functional is needed. -/
theorem ljrot_lintegral_comp_rotPath (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (μ : Measure (ContinuousPath (Vec d))) (G : ContinuousPath (Vec d) → ℝ≥0∞) :
    ∫⁻ p, G (rotPath R p) ∂μ = ∫⁻ q, G q ∂μ.map (rotPath R) :=
  (lintegral_map_equiv G (lirot_pathEquiv hR).symm).symm

/-- `rotPath R` maps the canonical filtration at time `t` into itself (any matrix `R`). -/
theorem ljrot_measurable_rotPath_canonicalFiltration (R : Mat d) (t : ℝ≥0) :
    Measurable[ContinuousPath.canonicalFiltration t, ContinuousPath.canonicalFiltration t]
      (rotPath (d := d) R) := by
  refine Measurable.of_comap_le ?_
  change MeasurableSpace.comap (rotPath R) (⨆ s : Set.Iic t, MeasurableSpace.comap
    (ContinuousPath.coordinateProcess (alpha := Vec d) s) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ le_iSup_of_le s ?_
  rw [MeasurableSpace.comap_comp, show ContinuousPath.coordinateProcess s.1 ∘ rotPath R =
    matVecMul (matTranspose R) ∘ ContinuousPath.coordinateProcess (alpha := Vec d) s.1 from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional.measurable.comap_le

/-- A martingale of the canonical filtration under the law of `Rᵗ ∘ p` gives, composed with
`rotPath R`, a martingale under the law of `p`. -/
theorem ljrot_martingale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {μ : Measure (ContinuousPath (Vec d))}
    [IsFiniteMeasure μ] {Y : ℝ≥0 → ContinuousPath (Vec d) → E}
    (hY : Martingale Y ContinuousPath.canonicalFiltration (μ.map (rotPath R))) :
    Martingale (fun t p ↦ Y t (rotPath R p)) ContinuousPath.canonicalFiltration μ := by
  have had : StronglyAdapted ContinuousPath.canonicalFiltration
      (fun t p ↦ Y t (rotPath R p)) := fun t ↦
    (hY.stronglyAdapted t).comp_measurable (ljrot_measurable_rotPath_canonicalFiltration R t)
  have hint : ∀ t, Integrable (fun p ↦ Y t (rotPath R p)) μ := fun t ↦
    (integrable_map_measure (hY.integrable t).aestronglyMeasurable
      (measurable_rotPath R).aemeasurable).1 (hY.integrable t)
  refine ⟨had, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq
    (ContinuousPath.canonicalFiltration.le s) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_) (had s).aestronglyMeasurable).symm⟩
  obtain ⟨B, hB, rfl⟩ : ∃ B, MeasurableSet[ContinuousPath.canonicalFiltration s] B ∧
      A = rotPath R ⁻¹' B :=
    ⟨rotPath (matTranspose R) ⁻¹' A,
      ljrot_measurable_rotPath_canonicalFiltration (matTranspose R) s hA, by
        ext p
        simp only [Set.mem_preimage, ljrot_rotPath_transpose_rotPath hR]⟩
  have hB' := ContinuousPath.canonicalFiltration.le s B hB
  rw [← setIntegral_map hB' (hY.integrable s).aestronglyMeasurable
      (measurable_rotPath R).aemeasurable,
    ← setIntegral_map hB' (hY.integrable t).aestronglyMeasurable
      (measurable_rotPath R).aemeasurable]
  exact hY.setIntegral_eq hst hB

end LagrangianIntermittency.Process
