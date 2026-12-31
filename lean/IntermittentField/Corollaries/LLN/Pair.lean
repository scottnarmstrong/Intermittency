module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Frozen.tendsto_cell_uniform
import IntermittentField.Frozen.tendsto_cells_hierarchical
public import IntermittentField.Corollaries.LLN.Avg
import IntermittentField.Corollaries.LLN.Branch
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Corollaries.LLN.Law
import IntermittentField.Corollaries.LLN.Star
import IntermittentField.Corollaries.LLN.Prod
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Frozen.SamplingTree_exists_isSamplingLaw
import IntermittentField.Genealogy.Config.Glue
import IntermittentField.Propagation.Step.Taylor

/-! # The cells of scale `n < m - 2` (Corollary 3.12(a), `06:154`)

`Q` and `Q'` independent and uniform in `𝒞_n(□_{m-2})` are the sampled cells of the two children of the
sampling tree `llnTree` (a root of scale `m - 2` and height `0`, two uniform children of scale `n`). In its marked
tree, the star, the paths to the two children separate at the root. Theorem 3.6(b) for the function
`(g(x₁) - ḡ)(g(x₂) - ḡ)` gives `E|⨍ g - ḡ|² → 0` (`lln_core_lt`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Corollaries.LLN

noncomputable section

/-- The pair `(𝔹_Q, 𝕐_Q)` of the cell `y` of scale `n`. -/
abbrev llnX {d : ℕ} [NeZero d] (M : ABKModel d) (m n : ℤ) (y : Fin d → ℤ) (ω : ℤ → ShellField d) :
    Mat d × Mat d :=
  (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω, energyTensor M m (cube (latticePt n y) n) ω)

/-- **The case `n < m - 2` of Corollary 3.12(a)** (`06:154`). -/
theorem lln_core_lt (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (hlt : ∀ N, n N < m N - 2)
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (g : Mat d × Mat d → ℝ) (hg : Continuous g) (Cg q : ℝ) (hq : 0 ≤ q)
    (hCg : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦
          g (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
            energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω)) -
          ∫ ω₀, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀, Real.exp (-lam) •
            ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀).transpose *
              MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀)) ∂P₀) 2 (M N).P.toMeasure)
        atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hmeasU, -, hpolyU⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 M hM hRot m n
      hn hϱ lam hlam hlim
    Ω₀ P₀ G₀ hG₀
  obtain ⟨-, hYint, -⟩ := hpolyU g hg ⟨Cg, q, hCg⟩
  beta_reduce at hmeasU hYint
  set c := ∫ ω₀, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀, Real.exp (-lam) •
      ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀).transpose *
        MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀)) ∂P₀ with hc
  choose π hπ using fun N ↦ (llnTree d (m N) (n N) (hlt N)).exists_isSamplingLaw
  have hH' := IntermittentField.tendsto_cells_hierarchical d hd cstar hcstar 3 R 0 γ hγ hγ0 M hM hRot (fun N ↦
      llnTree d (m N) (n N) (hlt N))
    (fun N ↦ rfl) (fun N ↦ rfl) (fun N v ↦ rfl) (fun N ↦ (llnTree_buffer (hlt N)).le) ?_
    (fun v ↦ if v = 0 then 0 else lam) ?_ π hπ
  · obtain ⟨-, hmain⟩ := hH'
    obtain ⟨h0', Ω₁, _, P₁, _, Ξ, hΞ, hpair⟩ := exists_star_edgeFamily hG₀ hlam
    have hpoly := hmain Ω₀ P₀ G₀ hG₀ (starTree (fun j : Fin 3 ↦ if j = 0 then 0 else lam) h0')
      starTree_height ?_ Ω₁ P₁ Ξ hΞ
    · obtain ⟨-, -, hP, -⟩ := hpoly
      have hG1 : Continuous fun x : Fin 3 → Mat d × Mat d ↦ g (x 1) - c :=
        (hg.comp (continuous_apply 1)).sub continuous_const
      have hG2 : Continuous fun x : Fin 3 → Mat d × Mat d ↦ g (x 2) - c :=
        (hg.comp (continuous_apply 2)).sub continuous_const
      obtain ⟨hevG, -, htendG⟩ := hP (fun x ↦ (g (x 1) - c) * (g (x 2) - c)) (hG1.mul hG2)
        ⟨(|Cg| + |c|) ^ 2 * 2, 2 * q, fun x ↦ growth_pair hq c hCg x⟩
      beta_reduce at hevG htendG
      have hφ0 : Continuous fun M' : Mat d ↦ (M', Real.exp (-lam) • (M'.transpose * M')) :=
        continuous_id.prodMk
          ((continuous_id.matrix_transpose.matrix_mul continuous_id).const_smul (Real.exp (-lam)))
      have hφ : Continuous fun M' : Mat d ↦ g (M', Real.exp (-lam) • (M'.transpose * M')) - c :=
        (hg.comp hφ0).sub continuous_const
      have h0 : ∫ ω, (g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
          ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
            MatrixChaos.brownianSL hG₀ lam.toNNReal ω)) - c) ∂P₀ = 0 := by
        rw [integral_sub hYint (integrable_const c), ← hc]
        simp
      have h2 := hpair _ hφ
      rw [h0, zero_pow two_ne_zero] at h2
      have key : ∀ {F : ℕ → ℝ} {L : ℝ}, Tendsto F atTop (𝓝 L) → L = 0 → Tendsto F atTop (𝓝 0) :=
        fun h e ↦ e ▸ h
      have hlim0 : Tendsto (fun N ↦ ∫ p, (g (llnX (M N) (m N) (n N) (p.1 1) p.2) - c) *
          (g (llnX (M N) (m N) (n N) (p.1 2) p.2) - c) ∂((π N).toMeasure.prod (M N).P.toMeasure))
          atTop (𝓝 0) := key htendG h2
      have hev' : ∀ᶠ N in atTop, Integrable (fun p : (Fin 3 → Fin d → ℤ) × (ℤ → ShellField d) ↦
          (g (llnX (M N) (m N) (n N) (p.1 1) p.2) - c) *
            (g (llnX (M N) (m N) (n N) (p.1 2) p.2) - c))
          ((π N).toMeasure.prod (M N).P.toMeasure) := hevG
      -- the clauses are used at the cells `y ∈ cellIndex` only
      have hcard : ∀ N, ((finite_cellIndex d (n N) (m N - 2)).toFinset.card : ℝ) ≠ 0 := fun N ↦ by
        rw [card_toFinset_cellIndex (hlt N).le]; positivity
      have hS : ∀ N ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ g (llnX (M N) (m N) (n N) y ω)) - c =
          (∑ y ∈ (finite_cellIndex d (n N) (m N - 2)).toFinset,
            (g (llnX (M N) (m N) (n N) y ω) - c)) /
              (finite_cellIndex d (n N) (m N - 2)).toFinset.card := fun N ω ↦ by
        rw [cellAvg_eq_sum (finite_cellIndex d _ _) (fun y ↦ g (llnX (M N) (m N) (n N) y ω)),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ (hcard N)]
      refine tendsto_eLpNorm_two (P := fun N ↦ (M N).P.toMeasure)
        (f := fun N ω ↦ cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ g (llnX (M N) (m N) (n N) y ω)) - c) (Eventually.of_forall fun N ↦ ?_) ?_ ?_
      · simp only [hS N]
        refine AEMeasurable.aestronglyMeasurable (AEMeasurable.div_const
          (Finset.aemeasurable_fun_sum _ fun y hy ↦ ?_) _)
        exact (hg.measurable.comp_aemeasurable (hmeasU N y ((Set.Finite.mem_toFinset _).1 hy))).sub_const c
      · filter_upwards [hev'] with N hN
        have := (integral_sq_avg _ _ (integral_prod_llnPi (hlt N) (hπ N)
          (fun y ω ↦ g (llnX (M N) (m N) (n N) y ω) - c) hN).1).1
        simpa only [hS N] using this
      · refine hlim0.congr' ?_
        filter_upwards [hev'] with N hN
        obtain ⟨hsl, hval⟩ := integral_prod_llnPi (hlt N) (hπ N)
          (fun y ω ↦ g (llnX (M N) (m N) (n N) y ω) - c) hN
        simp only [hS N]
        rw [hval]
        exact ((integral_sq_avg _ _ hsl).2).symm
    · funext v w
      rw [starTree_branchHeight]
      exact (iSup_ancestors_star _ (fun _ ↦ rfl) _ (by simp) h0' v w).symm
  · intro N v
    by_cases hv : v = 0
    · simp only [llnTree, hv, ite_true]
      exact (molecularRatio_anti (hγ N) hcstar.1 (by have := hn N; omega)).trans (hϱ N)
    · simpa only [llnTree, hv, ite_false] using hϱ N
  · intro v
    by_cases hv : v = 0
    · simp only [llnTree, hv, ite_true, height_sub_two]
      exact tendsto_const_nhds
    · simpa only [llnTree, hv, ite_false] using hlim

end

end IntermittentField.Corollaries.LLN
