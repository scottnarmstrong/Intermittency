module

public import IntermittentField.Signed.Top.Pairing
public import IntermittentField.Signed.Lift.Local
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
import IntermittentField.Inviscid.MeasureProps.Pos.Main
import IntermittentField.Signed.Dual.VecMulVec
import IntermittentField.Signed.Rep.Linear

/-!
# `𝟙_D J⁰₀ ξ ∉ H^{−γ/2}`: the pathwise argument

`sections/07-inviscid.tex:246-247`. Suppose the dual norm of `Φ ↦ ⟨𝟙_D J⁰₀, (Φξ)ξᵀ⟩` is finite, and `ξ_j ≠ 0`. This
functional is `−∫ ξ_j u_ξ ∇·` on tests supported in `D`, so `ξ_j u_ξ = u⁰₀[ξ_j ξ] ∈ H^{1−γ/2}_loc(D)`
(`sglift_memLocalSobolev`), against the failure of that regularity on `D` for the non-constant `u⁰₀[ξ_j ξ]`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization Matrix Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ} [NeZero d]

/-- The matrix-test functional `Φ ↦ ⟨𝟙_D J⁰₀, (Φξ)ξᵀ⟩` is linear. -/
theorem sgtop_isLinearMap (ω : ℤ → ShellField d) (ξ : Vec d) :
    IsLinearMap ℝ (fun Φ : Fin d → Fin d → TF d ↦ signedGradientPairing ω
      (fun x ↦ Matrix.vecMulVec (MatrixChaos.testMatrix Φ x *ᵥ ξ) ξ)) := by
  let T : (Fin d → Fin d → TF d) → (Fin d → Fin d → TF d) := fun Φ i k ↦ ∑ l, (ξ l * ξ k) • Φ i l
  have hT : IsLinearMap ℝ T := by
    refine ⟨fun Φ Ψ ↦ ?_, fun c Φ ↦ ?_⟩
    · funext i k; simp only [T, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    · funext i k; simp only [T, Pi.smul_apply, Finset.smul_sum, smul_comm c]
  have e : ∀ Φ : Fin d → Fin d → TF d, (fun x ↦ Matrix.vecMulVec (MatrixChaos.testMatrix Φ x *ᵥ ξ) ξ) =
      MatrixChaos.testMatrix (T Φ) := fun Φ ↦ by
    funext x i k
    simp only [T, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, MatrixChaos.testMatrix, Matrix.of_apply,
      sgdual_testFun_sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [e]
  exact ⟨fun Φ Ψ ↦ by rw [hT.map_add, (sgrep_isLinearMap ω).map_add],
    fun c Φ ↦ by rw [hT.map_smul, (sgrep_isLinearMap ω).map_smul]⟩

/-- Linearity of `ξ ↦ u⁰₀[ξ]` (a finite combination of coordinate vectors). -/
theorem sgtop_sum {ω : ℤ → ShellField d}
    (hlin : ∀ (a b : ℝ) (ξ η : Vec d),
      inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    (ξ : Vec d) :
    inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω := by
  let T : Vec d →ₗ[ℝ] (Vec d → ℝ) :=
    { toFun := fun ξ ↦ inviscidSolution 0 ξ ω
      map_add' := fun ξ η ↦ by simpa using hlin 1 1 ξ η
      map_smul' := fun a ξ ↦ by simpa using hlin a 0 ξ 0 }
  have h : ξ = ∑ k, ξ k • (Pi.single k 1 : Vec d) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  exact (map_sum T _ _).trans (Finset.sum_congr rfl fun k _ ↦ T.map_smul _ _)

/-- **The pathwise argument** (07:246-247): `𝟙_D J⁰₀ ξ ∉ H^{−γ/2}` for `ξ ≠ 0`, given linearity of
`ξ ↦ u⁰₀[ξ]`, the inviscid limits, and the failure of `H^{1−γ/2}_loc(D)` for non-constant `u⁰₀[ξ]`. -/
theorem sgtop_eq_top {γ : ℝ} (hγ : 0 < γ) {ω : ℤ → ShellField d}
    (hlin : ∀ (a b : ℝ) (ξ η : Vec d),
      inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    (hlim : ∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω))
    (hsob : ∀ ξ : Vec d, ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)) ⊆ cube 0 0 →
      IsConnected (V : Set (Vec d)) → (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution 0 ξ ω x = a) →
      ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution 0 ξ ω))
    {ξ : Vec d} (hξ : ξ ≠ 0) :
    MatrixChaos.sobolevNegNorm (γ / 2) (fun Φ : Fin d → Fin d → TF d ↦ signedGradientPairing ω
      (fun x ↦ Matrix.vecMulVec (MatrixChaos.testMatrix Φ x *ᵥ ξ) ξ)) = ⊤ := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, ξ j ≠ 0 := Function.ne_iff.1 hξ
  have hD := cube_isDomain (d := d) 0 0
  let V : TopologicalSpace.Opens (Vec d) := ⟨cube 0 0, hD.1⟩
  have hξ' : ξ j • ξ ≠ 0 := smul_ne_zero hj hξ
  have hsc : inviscidSolution 0 (ξ j • ξ) ω = ξ j • inviscidSolution 0 ξ ω := by
    simpa using hlin (ξ j) 0 ξ ξ
  have hcont : Continuous (inviscidSolution 0 (ξ j • ξ) ω) := (sgrep_inviscidSolution_spec 0 _ ω).1
  have hVc : IsConnected (V : Set (Vec d)) := by
    show IsConnected (cube (0 : Vec d) 0)
    rw [ivmeasA_cube_zero]; exact (convex_ball _ _).isConnected (Metric.nonempty_ball.2 (by norm_num))
  refine hsob (ξ j • ξ) V subset_rfl hVc (ivpos_not_const hξ' (hlim _)) ?_
  refine sglift_memLocalSobolev (half_pos hγ) (j := fun _ ↦ j) (sgtop_isLinearMap ω ξ) hne V ?_
    hcont.aestronglyMeasurable.restrict ?_
  · obtain ⟨C, hC⟩ := hD.2.1.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun y hy ↦ (hC y (subset_closure hy))⟩
  · intro i φ hφ
    rw [sgtop_pairing ω ξ (sgtop_sum hlin ξ) i j φ hφ, hsc, ← integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, neg_inj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)

end IntermittentField
