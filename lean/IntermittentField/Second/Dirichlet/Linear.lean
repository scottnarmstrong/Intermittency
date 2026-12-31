module

public import IntermittentField.Second.Dirichlet.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # `∇𝓡` on functions: datum, linearity, energy bound

`sections/10-second.tex:3-9`. For `F ∈ L²(D; ℝ^d)` the datum `l2OnUnitCube F` is `F` itself (`sodir_ae_eq`); a
bounded measurable `F` is in `L²(D)` (`sodir_memLp`), so the junk value `0` of `l2OnUnitCube` never occurs for
the fields of §13. `shellResponseGrad` is linear and contractive in `L²`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling
open scoped RealInnerProductSpace

namespace IntermittentField

noncomputable section

variable {d : ℕ} {F G : Vec d → Vec d}

instance sodir_isFiniteMeasure : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (compare_cube_domain (0 : Vec d) 0).2.2.1.lt_top⟩

/-- The datum of an `L²(D)` field is the field itself. -/
theorem sodir_l2OnUnitCube_eq (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    l2OnUnitCube F = hF.toLp F := by
  simp [l2OnUnitCube, hF]

/-- The datum of an `L²(D)` field agrees with the field a.e. in `D`. -/
theorem sodir_ae_eq (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    ⇑(l2OnUnitCube F) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] F := by
  rw [sodir_l2OnUnitCube_eq hF]
  exact hF.coeFn_toLp

/-- `l2OnUnitCube F` is not the junk value `0`: a measurable field bounded on `D` is in `L²(D)`,
so `⇑(l2OnUnitCube F) =ᵐ F` by `sodir_ae_eq`. -/
theorem sodir_memLp {E : Type*} [NormedAddCommGroup E] {F : Vec d → E}
    (hF : AEStronglyMeasurable F (volume.restrict (cube (0 : Vec d) 0)))
    {C : ℝ} (hC : ∀ x ∈ cube (0 : Vec d) 0, ‖F x‖ ≤ C) :
    MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)) :=
  MemLp.of_bound hF C ((ae_restrict_iff' (compare_cube_domain (0 : Vec d) 0).1.isOpen.measurableSet).2 (Filter.Eventually.of_forall hC))

section Linear

private theorem sodir_coeFn_add (u v : VectorL2 (cube (0 : Vec d) 0)) :
    ⇑(u + v) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ u x + v x := Lp.coeFn_add u v

private theorem sodir_coeFn_smul (c : ℝ) (u : VectorL2 (cube (0 : Vec d) 0)) :
    ⇑(c • u) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ c • u x := Lp.coeFn_smul c u

variable [NeZero d]

/-- `∇𝓡F` is an `L²(D)` field. -/
theorem sodir_memLp_grad (F : Vec d → Vec d) :
    MemLp (shellResponseGrad F) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  rw [sodir_eq_grad]
  exact Lp.memLp _

omit [NeZero d] in
/-- The datum is additive on `L²(D)` fields. -/
theorem sodir_l2_add (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0))) :
    l2OnUnitCube (fun x ↦ F x + G x) = l2OnUnitCube F + l2OnUnitCube G := by
  have hFG : MemLp (fun x ↦ F x + G x) 2 (volume.restrict (cube (0 : Vec d) 0)) := hF.add hG
  rw [sodir_l2OnUnitCube_eq hF, sodir_l2OnUnitCube_eq hG, sodir_l2OnUnitCube_eq hFG]
  exact MemLp.toLp_add hF hG

omit [NeZero d] in
/-- The datum is homogeneous on `L²(D)` fields. -/
theorem sodir_l2_smul (c : ℝ) (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    l2OnUnitCube (fun x ↦ c • F x) = c • l2OnUnitCube F := by
  have hcF : MemLp (fun x ↦ c • F x) 2 (volume.restrict (cube (0 : Vec d) 0)) := hF.const_smul c
  rw [sodir_l2OnUnitCube_eq hF, sodir_l2OnUnitCube_eq hcF]
  exact MemLp.toLp_const_smul c hF

/-- Linearity of `∇𝓡` (additivity), a.e. in `D`. -/
theorem sodir_add (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0))) :
    shellResponseGrad (fun x ↦ F x + G x) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ shellResponseGrad F x + shellResponseGrad G x := by
  rw [sodir_eq_grad, sodir_eq_grad, sodir_eq_grad, sodir_l2_add hF hG, sodirSol_add]
  simpa only [sodirGrad, map_add] using sodir_coeFn_add _ _

/-- Linearity of `∇𝓡` (homogeneity), a.e. in `D`. -/
theorem sodir_smul (c : ℝ) (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    shellResponseGrad (fun x ↦ c • F x) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ c • shellResponseGrad F x := by
  rw [sodir_eq_grad, sodir_eq_grad, sodir_l2_smul c hF, sodirSol_smul]
  simpa only [sodirGrad, map_smul] using sodir_coeFn_smul _ _

/-- Energy bound: `‖∇𝓡F‖_{L²(D)} ≤ ‖F‖_{L²(D)}` (Euclidean norms). -/
theorem sodir_energy (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad F x) ≤
      ∫ x in cube (0 : Vec d) 0, vecNormSq (F x) := by
  have h := sodir_norm_gradient_le (l2OnUnitCube F)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sodir_inner, sodir_inner,
    hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2] at h2
  rw [sodir_eq_grad]
  refine h2.trans_eq (integral_congr_ae ?_)
  filter_upwards [sodir_ae_eq hF] with x hx
  simp only [vecNormSq, hx]


end Linear

/-- A continuous field is in `L²(D)` (`D` is bounded): this covers the shell fields of §13. -/
theorem sodir_memLp_of_continuous {E : Type*} [NormedAddCommGroup E] {F : Vec d → E}
    (hF : Continuous F) : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  obtain ⟨C, hC⟩ := (((cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure).image hF).isBounded.exists_norm_le
  exact sodir_memLp hF.aestronglyMeasurable fun x hx ↦ hC _ ⟨x, subset_closure hx, rfl⟩

end

end IntermittentField
