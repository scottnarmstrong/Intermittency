module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
import LagrangianIntermittency.Laws.Joint.Weak
import LagrangianIntermittency.PathLaw.Mixture.Beta
import LagrangianIntermittency.PathLaw.Mixture.Cell
import LagrangianIntermittency.PathLaw.Mixture.Ratio
import LagrangianIntermittency.PathLaw.SimilarityBind.Converge
import LagrangianIntermittency.PathLaw.SimilarityBind.Data
import LagrangianIntermittency.PathLaw.Triple.Start
import MatrixChaos.Angular.Semigroup.Restart

/-!
# Corollary 3.20 from the law along the path (`01-statements.tex:414–420`, `11-law.tex:85`)

`llsim_of_lawPath` is Corollary 3.20, refined similarity along the path in law, with the joint law of
`(M̃, Ã)` in `e.L.law` of Theorem 3.18 (the marginal of the last conclusion of `tendsto_law_path`,
at every `t₀`) as premise.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

noncomputable section

open scoped Classical in
/-- **Corollary 3.20** (`01-statements.tex:414–420`), conditional on the law of `(M̃, Ã)` in
`e.L.law` of Theorem 3.18 (`hlaw`): the conclusion is that of `tendsto_refined_similarity_law`. -/
theorem llsim_of_lawPath (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) (lam : ℝ)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (hlaw : ∀ t₁ : ℝ, 0 < t₁ →
      haveI : NeZero d := ⟨by omega⟩
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
        (h : (C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ)) →ᵇ ℝ≥0),
        Tendsto (fun N ↦ lagExpect (M N) hd (hγ N) (m N) fun ω w ↦
            h (windowOf 0 t₁ (diffusiveTime (M N) (n N)) (fun t ↦ (3 : ℝ) ^ (-n N) *
                pathIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω) t w),
              windowOf 0 t₁ (diffusiveTime (M N) (n N)) (fun t ↦ (3 : ℝ) ^ (-(2 * n N)) *
                (pathDissipation (cube 0 (m N)) (M N).nu (solutionGrad (cube 0 (m N))
                  (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
                  (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω
                    (cube_isDomain 0 (m N)).2.1) ξ 0) t w).toReal))) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w,
            h (windowOf 0 t₁ 1 (fun t ↦ vecDot (matVecMul
                  (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀) ξ) (w t)),
              windowOf 0 t₁ 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul
                  (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀) ξ)))
            ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure ∂P₀)))
    (ε t₀ : ℝ) (hε : 0 < ε) (hεt : ε < t₀) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let A : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ≥0∞ := fun N ω w t ↦
      pathDissipation (U N) (M N).nu (g N ω) t w
    let θf : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      pathIncrement (U N) (u N ω) t w / Real.sqrt (A N ω w t).toReal
    let Df : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      (A N ω w t).toReal / (2 * (t : ℝ) * sigmaBar (M N) (m N))
    let Θ : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      if 0 < A N ω w (ε * τ N).toNNReal then windowOf ε t₀ (τ N) (θf N ω w) else 0
    let D : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      windowOf ε t₀ (τ N) (Df N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
      (∀ N, E N (fun ω w ↦
          if Continuous (fun s : Set.Icc ε t₀ ↦ Df N ω w ((s : ℝ) * τ N).toNNReal) ∧
            (0 < A N ω w (ε * τ N).toNNReal →
              Continuous (fun s : Set.Icc ε t₀ ↦ θf N ω w ((s : ℝ) * τ N).toNNReal))
          then 1 else 0) = 1) ∧
      Tendsto (fun N ↦ E N fun ω w ↦ if A N ω w (ε * τ N).toNNReal = 0 then 1 else 0) atTop
        (𝓝 0) ∧
      (∀ f : (C(Set.Icc ε t₀, ℝ) × C(Set.Icc ε t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (Θ N ω w, D N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (windowOf ε t₀ 1 (fun t ↦ w t / Real.sqrt t),
              windowOf ε t₀ 1 (fun _ ↦ Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ)))
            ∂brownianMotion 0 ∂P₀))) ∧
      ∀ f : (ℝ × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f (if A N ω w (τ N).toNNReal = 0 then 0 else θf N ω w (τ N).toNNReal,
              Df N ω w (τ N).toNNReal)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ z, f (z, Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ))
            ∂gaussianReal 0 1 ∂P₀)) := by
  have : NeZero d := ⟨by omega⟩
  intro E τ U u g A θf Df Θ D Ω₀ _ P₀ _ G₀ hG₀ F
  have hc := hcstar.1
  -- the vector `v = F_λ ξ` and its norm `ρ`
  obtain ⟨v, hv⟩ : ∃ v : Ω₀ → Vec d, v = fun ω₀ ↦ matVecMul (F ω₀) ξ := ⟨_, rfl⟩
  have hvm : Measurable v := hv ▸ llmix_measurable_matVecMul hG₀ lam.toNNReal ξ
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hξ
  have hv0 : ∀ᵐ ω₀ ∂P₀, v ω₀ ≠ 0 := by
    rw [hv]
    exact MatrixChaos.ae_mulVec_ne_zero_brownianSL hd hG₀ lam.toNNReal hξ0
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ω₀ → ℝ, ρ = fun ω₀ ↦ Book.Ch02.vecNorm (v ω₀) := ⟨_, rfl⟩
  have hρsq (ω₀ : Ω₀) : vecNormSq (v ω₀) = ρ ω₀ ^ 2 := by
    rw [hρ, Book.Ch02.vecNorm_sq_eq_vecNormSq]
  have hρm : Measurable ρ := by
    have e : ρ = fun ω₀ ↦ Real.sqrt (∑ i, v ω₀ i * v ω₀ i) := by
      funext ω₀
      have h0 : 0 ≤ ρ ω₀ := by
        rw [hρ]
        exact Book.Ch02.vecNorm_nonneg _
      rw [← Real.sqrt_sq h0, ← hρsq]
      rfl
    rw [e]
    exact (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hvm).mul
      ((measurable_pi_apply i).comp hvm)).sqrt
  have hρ0 : ∀ᵐ ω₀ ∂P₀, 0 < ρ ω₀ := hv0.mono fun ω₀ h ↦ by
    rw [hρ]
    exact (Book.Ch02.vecNorm_nonneg _).lt_of_ne' (Brownian.llgauss_vecNorm_ne_zero h)
  have hFρ (ω₀ : Ω₀) : vecNormSq (matVecMul (F ω₀) ξ) = ρ ω₀ ^ 2 := by rw [← hρsq, hv]
  -- the jointly Borel representative of `∇u` and the joint law
  choose g' hg'm hg' using fun N ↦
    llsim_exists_grad (M N) hd (hγ N) (m N) (hM N) hc ξ hξ
  have hgood (N : ℕ) : llsim_Quenched (M N) hd (hγ N) (m N) fun ω w ↦
      (∀ t, pathDissipation (cube 0 (m N)) (M N).nu (g' N ω) t w < ⊤) ∧
        ∀ t, A N ω w t = pathDissipation (cube 0 (m N)) (M N).nu (g' N ω) t w :=
    (hg' N).mono fun ω h ↦ h.mono fun x h ↦ h.mono fun w h ↦
      ⟨fun t ↦ (h t).2, fun t ↦ (h t).1.symm⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)),
      μ = fun N ↦ Laws.lljoint_law (M N) hd (hγ N) (m N) := ⟨_, rfl⟩
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ by
    rw [hμ]
    exact Laws.lljoint_isProbabilityMeasure _ (hM N) hc hd (hγ N) _
  obtain ⟨c, hcd⟩ : ∃ c : ℕ → ℝ, c = fun N ↦ sigmaBar (M N) (n N) / sigmaBar (M N) (m N) :=
    ⟨_, rfl⟩
  have hclim : Tendsto c atTop (𝓝 (Real.exp (-lam))) := by
    have h := (llmix_tendsto_sigmaBar_div d hd cstar hcstar γ (fun N ↦ (hγ N).1) hγ0 M hM hRot
      m n hmn lam hlim).inv₀ (Real.exp_ne_zero _)
    simp only [inv_div, ← Real.exp_neg] at h
    rw [hcd]
    exact h
  have hX (t₁ : ℝ) (N : ℕ) : AEMeasurable (fun p ↦
      (llsim_winM (M N) (m N) (n N) ξ t₁ p.1 p.2,
        llsim_winA (M N) (m N) (n N) (g' N) t₁ p.1 p.2)) (μ N) := by
    refine (llsim_aemeasurable_winM (M N) (m N) (n N) ξ t₁ (μ N)).prodMk ?_
    rw [hμ]
    exact llsim_aemeasurable_winA (M N) (m N) (n N) (hg'm N) (hM N) hc hd (hγ N)
      ((hgood N).mono fun ω h ↦ h.mono fun x h ↦ h.mono fun w h ↦ h.1) t₁
  have hXc (t₁ a : ℝ) (N : ℕ) : AEMeasurable (fun p ↦
      (a, llsim_winM (M N) (m N) (n N) ξ t₁ p.1 p.2,
        llsim_winA (M N) (m N) (n N) (g' N) t₁ p.1 p.2)) (μ N) :=
    aemeasurable_const.prodMk (hX t₁ N)
  -- passing to the joint law
  have hE (N : ℕ) (G H : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞)
      (h : ∀ ω w, (∀ t, pathDissipation (cube 0 (m N)) (M N).nu (g' N ω) t w < ⊤) →
        (∀ t, A N ω w t = pathDissipation (cube 0 (m N)) (M N).nu (g' N ω) t w) → G ω w = H ω w)
      (hH : AEMeasurable (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ H p.1 p.2)
        (μ N)) : E N G = ∫⁻ p, H p.1 p.2 ∂μ N := by
    rw [hμ] at hH ⊢
    exact (llsim_lagExpect_congr (M N) hd (hγ N) (m N) ((hgood N).mono fun ω h' ↦
      h'.mono fun x h' ↦ h'.mono fun w h' ↦ h ω w h'.1 h'.2)).trans
      (llpath1_lagExpect_eq (M N) (hM N) hc hd (hγ N) (m N) hH)
  -- the limit of `(e^{-λ}, M̃, Ã)`, then of `(σ̄_n/σ̄_m, M̃, Ã)`
  have hkey (t₁ : ℝ) (ht₁ : 0 < t₁)
      (h : (ℝ × C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ)) →ᵇ ℝ≥0) :
      Tendsto (fun N ↦ ∫⁻ p, h (c N, llsim_winM (M N) (m N) (n N) ξ t₁ p.1 p.2,
          llsim_winA (M N) (m N) (n N) (g' N) t₁ p.1 p.2) ∂μ N) atTop
        (𝓝 (∫⁻ x, h x ∂(llsim_law P₀ ρ lam t₁))) := by
    have := llsim_isProbabilityMeasure_law P₀ hρm lam t₁
    refine Laws.lljoint_tendsto_of_dist (hXc t₁ (Real.exp (-lam))) (fun N ↦ hXc t₁ (c N) N)
      (fun h ↦ ?_) (fun δ hδ ↦ ?_) h
    swap
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.tendsto_nhds.1 hclim δ hδ] with N hN
      refine (measure_mono_null (fun p hp ↦ ?_) (measure_empty (μ := μ N))).symm
      rw [Set.mem_ofPred_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] at hp
      exact (lt_asymm hp hN).elim
    obtain ⟨h', hh'⟩ : ∃ h' : (C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ)) →ᵇ ℝ≥0,
        ∀ y, h' y = h (Real.exp (-lam), y) :=
      ⟨h.compContinuous ⟨fun y ↦ (Real.exp (-lam), y), by fun_prop⟩, fun _ ↦ rfl⟩
    have hh'm : Measurable fun y ↦ (h' y : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp h'.continuous.measurable
    have hhm : Measurable fun x ↦ (h x : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp h.continuous.measurable
    have hlimit : ∫⁻ x, h x ∂(llsim_law P₀ ρ lam t₁) =
        ∫⁻ ω₀, ∫⁻ w, h' (windowOf 0 t₁ 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
          windowOf 0 t₁ 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ)))
          ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure ∂P₀ := by
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : Ω₀ × ContinuousPath ℝ → ℝ≥0∞, Φ = fun q ↦
          (h (Real.exp (-lam), llsim_limM t₁ (ρ q.1) q.2, llsim_limA t₁ (ρ q.1)) : ℝ≥0∞) :=
        ⟨_, rfl⟩
      have hΦm : Measurable Φ := by
        rw [hΦ]
        exact hhm.comp (measurable_const.prodMk (llsim_measurable_lim hρm t₁))
      have e (ω₀ : Ω₀) (w : ContinuousPath (Vec d)) :
          (h' (windowOf 0 t₁ 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
            windowOf 0 t₁ 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ))) : ℝ≥0∞) =
            Φ (ω₀, llmixBeta (v ω₀) w) := by
        have e0 : matVecMul (F ω₀) ξ = v ω₀ := by rw [hv]
        have e1 : (fun t ↦ vecDot (v ω₀) (w t)) =
            fun t ↦ Real.sqrt 2 * ρ ω₀ * llmixBeta (v ω₀) w t := by
          funext t
          rw [hρ]
          exact llmix_vecDot_eq _ _ _
        rw [hh', hΦ, e0, e1, hρsq]
        rfl
      simp only [e]
      rw [llsim_lintegral_law P₀ hρm lam t₁ hhm, llmix_lintegral_beta P₀ hv0 hΦm, hΦ]
    rw [hlimit]
    refine (hlaw t₁ ht₁ Ω₀ P₀ G₀ hG₀ h').congr fun N ↦ ?_
    refine (hE N _ (fun ω w ↦ h' (llsim_winM (M N) (m N) (n N) ξ t₁ ω w,
      llsim_winA (M N) (m N) (n N) (g' N) t₁ ω w)) (fun ω w _ hAA ↦ ?_)
      (hh'm.comp_aemeasurable (hX t₁ N))).trans
      (lintegral_congr fun p ↦ congrArg _ (hh' _))
    have e : llsim_winA (M N) (m N) (n N) (g' N) t₁ ω w =
        windowOf 0 t₁ (diffusiveTime (M N) (n N))
          fun t ↦ (3 : ℝ) ^ (-(2 * n N)) * (A N ω w t).toReal := by
      rw [funext hAA]
      rfl
    rw [e]
    rfl
  -- the conclusions
  have ht₀ : 0 < t₀ := hε.trans hεt
  have hid (N : ℕ) (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d))
      (hfin : ∀ t, pathDissipation (cube 0 (m N)) (M N).nu (g' N ω) t w < ⊤) :=
    llsim_identities (M N) (m N) (n N) (hg'm N) ξ hε hεt hfin
  refine ⟨fun N ↦ ?_, ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [hE N _ (fun _ _ ↦ 1) (fun ω w hfin hAA ↦ ?_) aemeasurable_const, lintegral_one,
      measure_univ]
    refine ite_eq_left ?_
    simp only [Df, θf, funext hAA]
    exact (hid N ω w hfin).1
  · have h := llsim_tendsto_zero P₀ hρm lam (μ := μ) hρ0 ⟨ε, hε.le, hεt.le⟩ hε
      (fun N ↦ hXc t₀ (c N) N) (hkey t₀ ht₀)
    refine h.congr fun N ↦ (hE N _ (fun ω w ↦
      {x : ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ) |
        x.2.2 ⟨ε, hε.le, hεt.le⟩ = 0}.indicator 1
        (c N, llsim_winM (M N) (m N) (n N) ξ t₀ ω w,
          llsim_winA (M N) (m N) (n N) (g' N) t₀ ω w)) (fun ω w hfin hAA ↦ ?_) ?_).symm
    · have hiff := (hid N ω w hfin).2.2.2
      rw [hAA, Set.indicator_apply]
      exact if_congr hiff rfl rfl
    · exact (measurable_one.indicator (isClosed_eq ((ContinuousEvalConst.continuous_eval_const
        _).comp continuous_snd.snd) continuous_const).measurableSet).comp_aemeasurable
        (hXc t₀ (c N) N)
  · refine (llsim_tendsto_window P₀ hρm lam hρ0 hε (fun N ↦ hXc t₀ (c N) N) (hkey t₀ ht₀)
      f).congr (fun N ↦ (hE N _ (fun ω w ↦ f (llsim_map hε
        (c N, llsim_winM (M N) (m N) (n N) ξ t₀ ω w,
          llsim_winA (M N) (m N) (n N) (g' N) t₀ ω w))) (fun ω w hfin hAA ↦ ?_)
        ((measurable_coe_nnreal_ennreal.comp (f.continuous.measurable.comp
          (llsim_measurable_map hε))).comp_aemeasurable (hXc t₀ (c N) N))).symm) |>.trans ?_
    · have h := hid N ω w hfin
      refine congrArg (fun y ↦ (f y : ℝ≥0∞)) (Prod.ext ?_ ?_)
      · simp only [Θ, θf, funext hAA, hcd]
        exact h.2.1
      · simp only [D, Df, funext hAA, hcd]
        exact h.2.2.1
    · simp only [hFρ, le_refl]
  · have h := llsim_tendsto_one P₀ hρm lam (μ := μ) hρ0 (fun N ↦ hXc 1 (c N) N)
      (hkey 1 one_pos) ⟨1, zero_le_one, le_rfl⟩ rfl f
    simp only [hFρ]
    refine h.congr fun N ↦ (hE N _ (fun ω w ↦
      f (llsim_winM (M N) (m N) (n N) ξ 1 ω w ⟨1, zero_le_one, le_rfl⟩ /
          Real.sqrt (llsim_winA (M N) (m N) (n N) (g' N) 1 ω w ⟨1, zero_le_one, le_rfl⟩),
        c N * llsim_winA (M N) (m N) (n N) (g' N) 1 ω w ⟨1, zero_le_one, le_rfl⟩ / 2))
      (fun ω w hfin hAA ↦ ?_) ?_).symm
    · have h1 := llsim_identities_one (M N) (m N) (n N) (hg'm N) ξ hfin
        ⟨1, zero_le_one, le_rfl⟩ rfl
      refine congrArg (fun y ↦ (f y : ℝ≥0∞)) (Prod.ext ?_ ?_)
      · simp only [θf, hAA]
        exact h1.1
      · simp only [Df, hAA, hcd]
        exact h1.2
    · have h1 : Continuous fun x : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) ↦
          x.2.1 ⟨1, zero_le_one, le_rfl⟩ :=
        (ContinuousEvalConst.continuous_eval_const _).comp continuous_snd.fst
      have h2 : Continuous fun x : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) ↦
          x.2.2 ⟨1, zero_le_one, le_rfl⟩ :=
        (ContinuousEvalConst.continuous_eval_const _).comp continuous_snd.snd
      exact (measurable_coe_nnreal_ennreal.comp (f.continuous.measurable.comp
        ((h1.measurable.div h2.measurable.sqrt).prodMk
          ((measurable_fst.mul h2.measurable).div_const 2)))).comp_aemeasurable (hXc 1 (c N) N)

end

end LagrangianIntermittency.PathLaw
