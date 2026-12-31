module

public import IntermittentField.Frozen.Defs.rotCubeMatrix
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.neZero_of_model
public import Mathlib.Probability.IdentDistrib
import IntermittentField.Frozen.identDistrib_rotCubeMatrix
import IntermittentField.Frozen.eq_cubeMatrix_iff
import IntermittentField.Frozen.eq_rotCubeMatrix_iff
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Compare.OffGrid

/-! # Stationarity of the cube matrices (Lemma 6.1(2), `06:8`)

For every `v ∈ ℝ^d` the family `(𝔹_{v+V,v+Q})_{V,Q}` has the law of `(𝔹_{V,Q})_{V,Q}`: the case `R = 1` of
`identDistrib_rotCubeMatrix`, stated for `cubeMatrix`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Pointwise ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem gndesc_cube_add_subset {v a b : Vec d} {k l : ℤ} (h : cube a k ⊆ cube b l) :
    cube (v + a) k ⊆ cube (v + b) l := by
  unfold cube at h ⊢
  rw [← vadd_eq_add, ← vadd_eq_add, vadd_assoc, vadd_assoc]
  exact Set.vadd_set_mono h

private theorem gndesc_rotCubeMatrix_one [NeZero d] {ν : ℝ} (hν : 0 < ν) (v : Vec d)
    (c : CubePair d) (ω : ℤ → ShellField d) :
    rotCubeMatrix hν (Submonoid.one_mem _) v c ω =
      cubeMatrix hν c.1.1.2 (v + c.1.1.1) (cube (v + c.1.2.1) c.1.2.2) ω := by
  refine (eq_cubeMatrix_iff hν _ _ _ (cube_isDomain _ _) (gndesc_cube_add_subset c.2) ω _).2
    fun ξ ↦ ?_
  rw [(eq_rotCubeMatrix_iff hν (Submonoid.one_mem _) v c ω _).1 rfl ξ]
  have key : ∀ (U V : Set (Vec d)) (hUV : U = V) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
      (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (a : CoeffField d)
      (ha : IsUniformlyElliptic U a) (hb : IsUniformlyElliptic V a),
      solutionGrad U hU a ha ξ 0 = solutionGrad V hV a hb ξ 0 := by
    rintro U V rfl _ _ a _ _
    rfl
  unfold AnomalousScaling.cubeAverage
  rw [compare_rotCube_one, key _ _ (compare_rotCube_one _ _)]

/-- Stationarity: the family `(𝔹_{v+V,v+Q})` of cube matrices, indexed by the cube pairs `(V, Q)`, has the
law of the family `(𝔹_{V,Q})`. -/
theorem gndesc_identDistrib_translate (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (v : Vec d) :
    haveI := neZero_of_model M
    IdentDistrib
      (fun ω (c : CubePair d) ↦ cubeMatrix M.nu_pos c.1.1.2 (v + c.1.1.1)
        (cube (v + c.1.2.1) c.1.2.2) ω)
      (fun ω (c : CubePair d) ↦ cubeMatrix M.nu_pos c.1.1.2 c.1.1.1 (cube c.1.2.1 c.1.2.2) ω)
      M.P.toMeasure M.P.toMeasure := by
  have := identDistrib_rotCubeMatrix d hd cstar hcstar γ M hM hRot 1 (Submonoid.one_mem _) v
  simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, gndesc_rotCubeMatrix_one]
    using this

/-- Stationarity for expectations of a measurable function of two cube matrices of the same cell `Q`:
translating the cubes and the cell by `v` does not change the expectation. -/
theorem gndesc_lintegral_translate (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) (v x₁ x₂ q : Vec d) {s₁ s₂ k : ℤ}
    (h₁ : cube q k ⊆ cube x₁ s₁) (h₂ : cube q k ⊆ cube x₂ s₂) {G : Mat d × Mat d → ℝ≥0∞}
    (hG : Measurable G) :
    haveI := neZero_of_model M
    ∫⁻ ω, G (cubeMatrix M.nu_pos s₁ (v + x₁) (cube (v + q) k) ω,
        cubeMatrix M.nu_pos s₂ (v + x₂) (cube (v + q) k) ω) ∂M.P.toMeasure =
      ∫⁻ ω, G (cubeMatrix M.nu_pos s₁ x₁ (cube q k) ω,
        cubeMatrix M.nu_pos s₂ x₂ (cube q k) ω) ∂M.P.toMeasure := by
  have hid := gndesc_identDistrib_translate d hd cstar γ hcstar M hM hRot v
  have hΨ : Measurable fun F : CubePair d → Mat d ↦
      G (F ⟨((x₁, s₁), (q, k)), h₁⟩, F ⟨((x₂, s₂), (q, k)), h₂⟩) :=
    hG.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  exact (hid.comp hΨ).lintegral_eq

end IntermittentField
