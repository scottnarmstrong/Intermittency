module

public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Tree.Reduction.Defs
import LagrangianIntermittency.Paths.Measurable.Kernel
import LagrangianIntermittency.Tree.Reduction.Measurable

/-! # Theorem 3.21: the law of `(𝔹_j, Δ_j)_j`

`sections/01-statements.tex:424-446`. The vector `(𝔹(X_{t_j}), Δ_j)_j` (`lltree_obs`; the increments
are stopped at `T(□_k)`) has a law under the joint law of the shells, the start and the path: a
probability measure which computes both the lower integrals `𝔼[F(…)]` of the statement and the
iterated Bochner integrals of Lemma 16.2 (`lltree_exists_law`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ} [NeZero d]

/-- `(𝔹(X_{t_j}), Δ_j)_j`, with the increments stopped at `T(□_k)`. -/
@[expose] def lltree_obs (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (k : ℤ) (t : Fin r → ℝ)
    (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) : Fin r → Mat d × ℝ :=
  fun j ↦ (treeB M m n ω (w (t j).toNNReal), treeInc M m n ξ k ω (t j) w)

/-- The law of `lltree_obs`. -/
theorem lltree_exists_law (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {m n : ℤ} (hn : n ≤ m - 2) (ξ : Vec d) (k : ℤ) (t : Fin r → ℝ) :
    ∃ ρ : Measure (Fin r → Mat d × ℝ), IsProbabilityMeasure ρ ∧
      (∀ F : (Fin r → Mat d × ℝ) → ℝ≥0∞, Measurable F →
        lagExpect M hd hγ m (fun ω w ↦ F (lltree_obs M m n ξ k t ω w)) = ∫⁻ y, F y ∂ρ) ∧
      ∀ F : (Fin r → Mat d × ℝ) → ℝ, Measurable F → ∀ C : ℝ, (∀ y, |F y| ≤ C) →
        ∫ y, F y ∂ρ = ∫ p, ∫ w, F (lltree_obs M m n ξ k t p.1 w)
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure ∂treeStart M m := by
  obtain ⟨B, hB, hBe⟩ := lltree2_exists_measurable_treeB M hn
  let κ : Kernel ((ℤ → ShellField d) × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure,
      Paths.measurable_cutoffDiffusion_omegaReg hd hγ _ m⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).2⟩
  let V : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → Fin r → Mat d × ℝ :=
    fun q j ↦ (B (q.1.1, q.2 (t j).toNNReal), treeInc M m n ξ k q.1.1 (t j) q.2)
  have hVm : Measurable V := by
    refine Measurable.of_eval fun j ↦ Measurable.prodMk ?_ ?_
    · have h1 : Measurable fun q : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) ↦
          (q.1.1, q.2 (t j).toNNReal) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((ContinuousPath.measurable_coordinateProcess _).comp measurable_snd)
      exact Measurable.comp (g := B) hB h1
    · have h1 : Measurable fun q : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) ↦
          (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact (Measurable.comp (g := fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
        treeInc M m n ξ k p.1 (t j) p.2) (lltree2_measurable_treeInc M m n ξ k (t j)) h1 :)
  have hobs : ∀ᵐ ω ∂M.P.toMeasure, ∀ x w, lltree_obs M m n ξ k t ω w = V ((ω, x), w) := by
    filter_upwards [hBe] with ω hω x w
    funext j
    exact Prod.ext (hω _) rfl
  refine ⟨(treeStart M m ⊗ₘ κ).map V, (Measure.isProbabilityMeasure_map_iff hVm.aemeasurable).2 inferInstance,
    fun F hF ↦ ?_, fun F hF C hC ↦ ?_⟩
  · have hFV : Measurable fun q ↦ F (V q) := hF.comp hVm
    have hg : Measurable fun p ↦ ∫⁻ w, F (V (p, w)) ∂κ p := hFV.lintegral_kernel_prod_right'
    rw [lintegral_map hF hVm, Measure.lintegral_compProd hFV]
    unfold treeStart at hg ⊢
    rw [lintegral_prod _ hg.aemeasurable]
    unfold lagExpect startAverage
    refine lintegral_congr_ae ?_
    filter_upwards [hobs] with ω hω
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_congr fun x ↦ lintegral_congr fun w ↦ congrArg F (hω x w)
  · have hFV : Measurable fun q ↦ F (V q) := hF.comp hVm
    have hi : Integrable (fun q ↦ F (V q)) (treeStart M m ⊗ₘ κ) :=
      Integrable.of_bound hFV.aestronglyMeasurable C (ae_of_all _ fun q ↦ hC _)
    rw [integral_map hVm.aemeasurable hF.aestronglyMeasurable, Measure.integral_compProd hi]
    refine integral_congr_ae ?_
    have h : ∀ᵐ p ∂treeStart M m, ∀ x w,
        lltree_obs M m n ξ k t p.1 w = V ((p.1, x), w) :=
      Measure.quasiMeasurePreserving_fst.ae hobs
    filter_upwards [h] with p hp
    exact integral_congr_ae (ae_of_all _ fun w ↦ congrArg F (hp p.2 w).symm)

end

end LagrangianIntermittency.Tree
