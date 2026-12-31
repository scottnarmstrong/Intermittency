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
import IntermittentField.Corollaries.Separated.Law
import IntermittentField.Corollaries.Separated.Tree
import IntermittentField.Corollaries.Separated.Abstract
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Frozen.SamplingTree_exists_isSamplingLaw
import IntermittentField.Limits.Convergence.PolyGrowth
import IntermittentField.Frozen.tendsto_cells_hierarchical

/-! # Proof of `IntermittentField.tendsto_cells_separated`

Corollary 3.7(c) (separated cells) at `ν > 0` (`sections/06-genealogy.tex:127`), from Theorem 3.6(b) for the tree
`sepST` with one root and two children, averaged against `sepBeta ≤ 25 ×` its sampling law.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

open IntermittentField.Corollaries.Separated

noncomputable section

variable {d : ℕ}

private instance sepBorel (d : ℕ) : BorelSpace ((Mat d × Mat d) × (Mat d × Mat d)) :=
  inferInstanceAs (BorelSpace (((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) ×
    ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))))

private instance sepBorel3 (d : ℕ) : BorelSpace (Mat d × Mat d × Mat d) :=
  inferInstanceAs (BorelSpace ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))

/-- The measurable space of the limit space is Borel for the norm topology. -/
private instance sepBorelNorm (d : ℕ) :
    @BorelSpace ((Mat d × Mat d) × (Mat d × Mat d)) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))) inferInstance :=
  inferInstanceAs (BorelSpace (((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) ×
    ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))))

/-- The supremum over the common ancestors in the tree with all parents equal to `0`. -/
private theorem sep_iSup (lam : Fin 3 → ℝ) (h0 : ∀ u, lam 0 ≤ lam u) (v w : Fin 3) :
    (⨆ u : {u : Fin 3 // (∃ k : ℕ, (fun _ : Fin 3 ↦ (0 : Fin 3))^[k] v = u) ∧
      ∃ k : ℕ, (fun _ : Fin 3 ↦ (0 : Fin 3))^[k] w = u}, lam u) = if v = w then lam v else lam 0 := by
  have hP : ∀ v x : Fin 3, (∃ k : ℕ, (fun _ : Fin 3 ↦ (0 : Fin 3))^[k] v = x) ↔ x = v ∨ x = 0 := by
    intro v x
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact Or.inl hk.symm
      | succ k => exact Or.inr (by rw [Function.iterate_succ_apply'] at hk; exact hk.symm)
    · rintro (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  by_cases hvw : v = w
  · subst hvw
    simp only [↓reduceIte]
    rw [← sSup_range]
    refine IsGreatest.csSup_eq ⟨⟨⟨v, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨u, hu, -⟩, rfl⟩
    rcases (hP v u).1 hu with rfl | rfl
    exacts [le_rfl, h0 _]
  · simp only [hvw, ↓reduceIte]
    rw [← sSup_range]
    refine IsGreatest.csSup_eq ⟨⟨⟨0, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨u, hu1, hu2⟩, rfl⟩
    rcases (hP v u).1 hu1 with rfl | rfl
    · rcases (hP w u).1 hu2 with rfl | rfl
      · exact absurd rfl hvw
      · exact le_rfl
    · exact le_rfl

theorem tendsto_cells_separated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n₂ N + 2) ≤ R) (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂)) :
    haveI : NeZero d := ⟨by omega⟩
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let X : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) → (Mat d × Mat d) × (Mat d × Mat d) :=
      fun N c ω ↦
        ((cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n₂ N) c.1) (n₂ N)) ω,
            energyTensor (M N) (m N) (cube (latticePt (n₂ N) c.1) (n₂ N)) ω),
          (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n₂ N) c.2) (n₂ N)) ω,
            energyTensor (M N) (m N) (cube (latticePt (n₂ N) c.2) (n₂ N)) ω))
    let E : ℕ → ((Mat d × Mat d) × (Mat d × Mat d) → ℝ) → (ℤ → ShellField d) → ℝ := fun N g ω ↦
      cellAvg (cellIndex d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, g (X N c ω)) / Nat.card (Pairs N p)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin 3 → Ω₁ → Mat d), iIndepFun Xl P₁ →
      IdentDistrib (Xl 0) (MatrixChaos.brownianSL hG₀ lam₁.toNNReal) P₁ P₀ →
      IdentDistrib (Xl 1) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      IdentDistrib (Xl 2) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      let Y : Ω₁ → (Mat d × Mat d) × (Mat d × Mat d) := fun ω ↦
        ((Xl 1 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 1 ω * Xl 0 ω).transpose * (Xl 1 ω * Xl 0 ω))),
          (Xl 2 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 2 ω * Xl 0 ω).transpose * (Xl 2 ω * Xl 0 ω))))
      (∀ N, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
        AEMeasurable (X N c) (M N).P.toMeasure) ∧
      (∀ g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
          Integrable (fun ω ↦ g (X N c ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) :=
  by
  have hNZ : NeZero d := ⟨by omega⟩
  intro Pairs X E Ω₀ _ P₀ _ G₀ hG₀ Ω₁ _ P₁ _ Xl hind h0 h1 h2 Y
  have hmono : 0 ≤ lam₁ ∧ lam₁ ≤ lam₂ := ⟨hlam.1, hlam.2.le⟩
  let S : ℕ → SamplingTree d 3 := fun N ↦ sepST d (m N) (n₁ N) (n₂ N) (hn N)
  choose π hπ using fun N ↦ SamplingTree.exists_isSamplingLaw (S N)
  let lam : Fin 3 → ℝ := ![lam₁, lam₂, lam₂]
  have hϱ' : ∀ N v, molecularRatio (M N).nu (γ N) cstar ((S N).scale v + 2) ≤ R := by
    intro N v
    refine le_trans ?_ (hϱ N)
    have hs : n₂ N ≤ (S N).scale v := by
      fin_cases v <;> simp [S, sepST]
      linarith [(hn N).1]
    exact Corollaries.LLN.molecularRatio_anti (hγ N) hcstar.1 (by linarith)
  have hlim' : ∀ v, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (S N).outer ((S N).scale v)) atTop
      (𝓝 (lam v)) := by
    intro v; fin_cases v
    exacts [hlim₁, hlim₂, hlim₂]
  have key := IntermittentField.tendsto_cells_hierarchical d hd cstar hcstar 3 R 0 γ hγ hγ0 M hM hRot S (fun _ ↦
      rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun N ↦ (sepST_buffer (hn N)).le) hϱ' lam hlim' π hπ
  obtain ⟨-, key⟩ := key
  have hlam0 : ∀ u, lam 0 ≤ lam u := fun u ↦ by
    fin_cases u <;> simp [lam]
    all_goals linarith [hlam.2]
  have hTree := key Ω₀ P₀ G₀ hG₀ (sepTree lam₁ lam₂ hmono) sepTree_height
    (funext fun v ↦ funext fun w ↦ by
      rw [sepTree_branchHeight]; exact (sep_iSup lam hlam0 v w).symm) Ω₁ P₁
    (fun E ω ↦ Xl (sepIdx E) ω) (sepTree_isEdgeFamily hG₀ Xl hind h0 h1 h2)
  obtain ⟨hmeas, -, hpoly, hL2⟩ := hTree
  -- the objects of the hierarchical theorem
  let Xh : ℕ → (Fin 3 → Fin d → ℤ) × (ℤ → ShellField d) → Fin 3 → Mat d × Mat d := fun N p v ↦
    (cubeMatrix (M N).nu_pos (S N).outer 0
        (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2,
      energyTensor (M N) (S N).outer (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2)
  let Yh : Ω₁ → Fin 3 → Mat d × Mat d := fun ω v ↦
    ((sepTree lam₁ lam₂ hmono).edgeProduct (fun E ↦ Xl (sepIdx E) ω) ((sepTree lam₁ lam₂ hmono).mark v),
      Real.exp (-lam v) • (((sepTree lam₁ lam₂ hmono).edgeProduct (fun E ↦ Xl (sepIdx E) ω)
          ((sepTree lam₁ lam₂ hmono).mark v)).transpose *
        (sepTree lam₁ lam₂ hmono).edgeProduct (fun E ↦ Xl (sepIdx E) ω)
          ((sepTree lam₁ lam₂ hmono).mark v)))
  have hYh : ∀ ω, (Yh ω 1, Yh ω 2) = Y ω := fun ω ↦ by
    simp [Yh, Y, lam, sepTree_edgeProduct]
  have hmeas' : ∀ N, AEMeasurable (Xh N) ((π N).toMeasure.prod (M N).P.toMeasure) := hmeas
  have hL2' : ∀ g' : (Fin 3 → Mat d × Mat d) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ q, (∫ ω, g' (Xh N (q, ω)) ∂(M N).P.toMeasure - ∫ ω, g' (Yh ω) ∂P₁) ^ 2
        ∂(π N).toMeasure) atTop (𝓝 0) := hL2
  -- the averaging measures and the cell matrices of the two children
  let β : ℕ → Measure (Fin 3 → Fin d → ℤ) := fun N ↦ sepBeta d (hn N).1.le (hn N).2 α
  have hβp : ∀ N, IsProbabilityMeasure (β N) := fun N ↦ sepBeta_isProb (hn N).1 (hn N).2 hα.2
  have hβle : ∀ N, β N ≤ (25 : ℝ≥0∞) • (π N).toMeasure := fun N ↦ sepBeta_le (hn N) hα.2 (hπ N)
  let Xt : ℕ → (Fin 3 → Fin d → ℤ) × (ℤ → ShellField d) → (Mat d × Mat d) × (Mat d × Mat d) :=
    fun N z ↦ X N (z.1 1, z.1 2) z.2
  have hXtπ : ∀ N, AEMeasurable (Xt N) ((π N).toMeasure.prod (M N).P.toMeasure) := fun N ↦
    ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)).comp_aemeasurable (hmeas' N)
  have hprod : ∀ N, (β N).prod (M N).P.toMeasure ≤
      (25 : ℝ≥0∞) • (π N).toMeasure.prod (M N).P.toMeasure := fun N ↦ by
    rw [← Measure.prod_smul_left]; exact Measure.prod_mono (hβle N) le_rfl
  have hXtβ : ∀ N, AEMeasurable (Xt N) ((β N).prod (M N).P.toMeasure) := fun N ↦
    ((hXtπ N).smul_measure _).mono_measure (hprod N)
  have hEβ : ∀ N (g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ) ω,
      E N g ω = ∫ q, g (X N (q 1, q 2) ω) ∂β N := fun N g ω ↦
    (sepBeta_integral (hn N).1 (hn N).2 hα.2 (fun c ↦ g (X N c ω))).symm
  have hE : ∀ N (g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ),
      Integrable (fun z ↦ g (Xt N z)) ((β N).prod (M N).P.toMeasure) →
      ∫ ω, E N g ω ∂(M N).P.toMeasure = ∫ z, g (Xt N z) ∂(β N).prod (M N).P.toMeasure :=
    fun N g hg ↦ by
      rw [integral_prod_symm _ hg]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ hEβ N g ω)
  have hbd : ∀ g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ z, g (Xt N z) ∂(β N).prod (M N).P.toMeasure) atTop
        (𝓝 (∫ ω, g (Y ω) ∂P₁)) := fun g ↦ by
    let g' : (Fin 3 → Mat d × Mat d) →ᵇ ℝ := g.compContinuous
      (⟨fun x : Fin 3 → Mat d × Mat d ↦ (x 1, x 2), by fun_prop⟩ :
        C(Fin 3 → Mat d × Mat d, (Mat d × Mat d) × (Mat d × Mat d)))
    have h1 : ∫ ω, g (Y ω) ∂P₁ = ∫ ω, g' (Yh ω) ∂P₁ :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by show _ = g (Yh ω 1, Yh ω 2); rw [hYh ω])
    refine sep_tendsto_of_L2 (fun N ↦ (π N).toMeasure) β (fun N ↦ (M N).P.toMeasure) hβle Xt hXtπ g
      (∫ ω, g (Y ω) ∂P₁) ?_
    rw [h1]
    exact hL2' g'
  have hπq : ∀ N, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
      β N {sepQ p c} ≠ 0 := by
    intro N p hp c hc
    show sepBeta d (hn N).1.le (hn N).2 α {sepQ p c} ≠ 0
    rw [sepBeta_singleton (hn N).1 (hn N).2]
    have hx : sepQ p c 0 ∈ cellIndex d (n₁ N) (m N - 2) ∧
        (sepQ p c 1, sepQ p c 2) ∈ sepPairs d (n₁ N) (n₂ N) α (sepQ p c 0) := ⟨hp, hc⟩
    simp only [hx, and_self, ↓reduceIte]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have hππ : ∀ N, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
      (π N).toMeasure {sepQ p c} ≠ 0 := by
    intro N p hp c hc h0
    have := hβle N {sepQ p c}
    rw [Measure.smul_apply, h0, smul_zero] at this
    exact hπq N p hp c hc (le_zero_iff.1 this)
  have hc1 : ∀ N, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
      AEMeasurable (X N c) (M N).P.toMeasure := fun N p hp c hc ↦ by
    have h := sep_fiber_aemeasurable (f := Xt N) (hXtπ N) (hππ N p hp c hc)
    have e : (fun ω ↦ Xt N (sepQ p c, ω)) = X N c := by
      funext ω
      simp only [Xt]
      rw [show ((sepQ p c) 1, (sepQ p c) 2) = c from rfl]
    rwa [e] at h
  have hbint : ∀ N (g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ),
      Integrable (fun z ↦ g (Xt N z)) ((β N).prod (M N).P.toMeasure) := fun N g ↦
    Integrable.of_bound (g.continuous.measurable.comp_aemeasurable (hXtβ N)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)
  refine ⟨hc1, fun g ↦ (hbd g).congr fun N ↦ (hE N g (hbint N g)).symm, ?_⟩
  rintro g hgc ⟨Cg, q, hgq⟩
  have hXX : ∀ N z, Xt N z = (Xh N z 1, Xh N z 2) := fun N z ↦ rfl
  have hfib : ∀ N (p : Fin d → ℤ) (c : (Fin d → ℤ) × (Fin d → ℤ)) ω, Xt N (sepQ p c, ω) = X N c ω :=
    fun N p c ω ↦ rfl
  -- the moment bound
  have hcs : Continuous fun x : Fin 3 → Mat d × Mat d ↦ ‖(x 1, x 2)‖ ^ (max q 0 + 1) :=
    (continuous_norm.comp (by fun_prop)).rpow_const fun _ ↦ Or.inr (by positivity)
  have hgs : ∀ x : Fin 3 → Mat d × Mat d, |‖(x 1, x 2)‖ ^ (max q 0 + 1)| ≤ 1 * (1 + ‖x‖ ^ (max q 0 + 1)) := by
    intro x
    rw [abs_of_nonneg (by positivity), one_mul]
    have : ‖(x 1, x 2)‖ ≤ ‖x‖ := by
      rw [Prod.norm_def]
      exact max_le (norm_le_pi_norm x 1) (norm_le_pi_norm x 2)
    have := Real.rpow_le_rpow (norm_nonneg _) this (by positivity : 0 ≤ max q 0 + 1)
    linarith
  obtain ⟨hI, -, hT⟩ := hpoly _ hcs ⟨1, max q 0 + 1, hgs⟩
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun N ↦ ∫ p, ‖(Xh N p 1, Xh N p 2)‖ ^ (max q 0 + 1)
      ∂(π N).toMeasure.prod (M N).P.toMeasure) atTop (𝓝 L) := ⟨_, hT⟩
  have hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ z, ENNReal.ofReal (‖Xt N z‖ ^ (max q 0 + 1))
      ∂(π N).toMeasure.prod (M N).P.toMeasure ≤ ENNReal.ofReal C := by
    refine ⟨L + 1, ?_⟩
    filter_upwards [hI, hL.eventually (Iio_mem_nhds (lt_add_one L))] with N hN hN'
    have h := ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun _ ↦ by positivity)
    calc ∫⁻ z, ENNReal.ofReal (‖Xt N z‖ ^ (max q 0 + 1)) ∂(π N).toMeasure.prod (M N).P.toMeasure
        = ENNReal.ofReal (∫ p, ‖(Xh N p 1, Xh N p 2)‖ ^ (max q 0 + 1)
            ∂(π N).toMeasure.prod (M N).P.toMeasure) := by
          rw [h]; rfl
      _ ≤ ENNReal.ofReal (L + 1) := ENNReal.ofReal_le_ofReal (le_of_lt hN')
  -- the limit law
  have hYm : AEMeasurable Y P₁ := by
    have h3 : AEMeasurable (fun ω ↦ (Xl 0 ω, Xl 1 ω, Xl 2 ω)) P₁ :=
      (h0.aemeasurable_fst).prodMk ((h1.aemeasurable_fst).prodMk h2.aemeasurable_fst)
    have hc : Continuous fun x : Mat d × Mat d × Mat d ↦
        ((x.2.1 * x.1, Real.exp (-lam₂) • ((x.2.1 * x.1).transpose * (x.2.1 * x.1))),
          (x.2.2 * x.1, Real.exp (-lam₂) • ((x.2.2 * x.1).transpose * (x.2.2 * x.1)))) := by
      fun_prop
    exact hc.measurable.comp_aemeasurable h3
  have hν : IsProbabilityMeasure (P₁.map Y) := (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  have hmap : ∀ f : (Mat d × Mat d) × (Mat d × Mat d) → ℝ, Continuous f →
      ∫ x, f x ∂P₁.map Y = ∫ ω, f (Y ω) ∂P₁ := fun f hf ↦ integral_map hYm hf.aestronglyMeasurable
  obtain ⟨hev, hgν, hlim⟩ := sep_poly (fun N ↦ (π N).toMeasure) β (fun N ↦ (M N).P.toMeasure) hβle Xt hXtπ
    (P₁.map Y) (fun f ↦ by rw [hmap f f.continuous]; exact hbd f) g hgc Cg q hgq hmom
  rw [hmap g hgc] at hlim
  refine ⟨?_, (integrable_map_measure hgc.aestronglyMeasurable hYm).1 hgν, ?_⟩
  · filter_upwards [hev] with N hN p hp c hc
    have h := hN.prod_right_ae
    have h' := sep_ae_atom h (hπq N p hp c hc)
    simpa only [hfib] using h'
  · refine hlim.congr' ?_
    filter_upwards [hev] with N hN
    exact (hE N g hN).symm

end

end IntermittentField.Provider
