module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
import LagrangianIntermittency.Brownian.Gauss.Moment
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.PathLaw.Mixture.Beta
import LagrangianIntermittency.PathLaw.Mixture.Cell
import LagrangianIntermittency.PathLaw.Mixture.Moments
import LagrangianIntermittency.PathLaw.MixtureBind.Window
import LagrangianIntermittency.PathLaw.Moments.Main
import LagrangianIntermittency.PathLaw.MomentsBind.Observables
import MatrixChaos.Angular.Semigroup.Restart
import MatrixChaos.Frozen.exists_isSlBrownian

/-!
# Corollary 3.19(b): the moments of the path observables, given Theorem 3.18

`sections/11-law.tex:81`: the `p`th powers of `3^{−n}𝖬_{τ_n}`, `3^{−n}𝖬*_{τ_n}` and
`(3^{−2n}A_{τ_n})^{1/2}` are uniformly integrable by Lemma 14.1(a), so their expectations converge
to the moments of the limits `√2|F_λξ|Z`, `√2|F_λξ|β*`, `√2|F_λξ|`. The theorem here takes as its
premise the convergence in law (the last conclusion of Theorem 3.18, at `t₀ = 1`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

private theorem llcmom_continuous_vecDot (v : Vec d) (w : ContinuousPath (Vec d)) :
    Continuous fun t : ℝ≥0 ↦ vecDot v (w t) := by
  unfold vecDot
  fun_prop

/-- The window `s ↦ v · w_s`, `s ∈ [0,1]`, of the limit. -/
private theorem llcmom_window_vecDot (v : Vec d) (w : ContinuousPath (Vec d))
    (s : Set.Icc (0 : ℝ) 1) :
    windowOf 0 1 1 (fun t ↦ vecDot v (w t)) s = vecDot v (w (s : ℝ).toNNReal) := by
  have h : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦
      (fun t ↦ vecDot v (w t)) ((s : ℝ) * 1).toNNReal :=
    (llcmom_continuous_vecDot v w).comp (continuous_real_toNNReal.comp
      (continuous_subtype_val.mul continuous_const))
  rw [windowOf_apply h, mul_one]

private theorem llcmom_window_variance (a : ℝ) :
    windowOf 0 1 1 (fun t ↦ 2 * (t : ℝ) * a) ⟨1, Set.right_mem_Icc.2 zero_le_one⟩ = 2 * a := by
  have h : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦
      (fun t : ℝ≥0 ↦ 2 * (t : ℝ) * a) ((s : ℝ) * 1).toNNReal :=
    (continuous_const.mul (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
      (continuous_subtype_val.mul continuous_const)))).mul continuous_const
  rw [windowOf_apply h, mul_one, Real.toNNReal_one, NNReal.coe_one, mul_one]

/-- `𝔤_p = 2^{p/2} 𝔼|Z|^p`. -/
theorem llcmom_gaussAbsMoment_eq (p : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) * ∫⁻ z, ENNReal.ofReal |z| ^ p ∂gaussianReal 0 1 =
      ENNReal.ofReal (gaussAbsMoment p) := by
  obtain ⟨hi, he⟩ := Brownian.llgauss_abs_moment p (by linarith)
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  rw [abs_mul, abs_of_nonneg h2, Real.mul_rpow h2 (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg h2 _), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) hp,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_eq_div]

/-- Integrating `(√2|F_λξ|)^p Φ(β)` against `P₀ ⊗ W`: the moments `𝔼|F_λξ|^p = e^{A_d(p)λ}` and the
independence of `β` and `F_λ` (`11-law.tex:77–81`). -/
private theorem llcmom_lintegral_limit (hd : 2 ≤ d) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {lam : ℝ} (hlam : 0 ≤ lam)
    {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1) {p : ℝ} (hp : 0 ≤ p)
    {Φ : ContinuousPath ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    let v : Ω₀ → Vec d := fun ω₀ ↦ matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀) ξ
    ∫⁻ ω₀, ∫⁻ w, ENNReal.ofReal (Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀)) ^ p *
        Φ (llmixBeta (v ω₀) w) ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure ∂P₀ =
      ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
        ENNReal.ofReal (Real.exp (growthExponent d p * lam)) * ∫⁻ b, Φ b ∂brownianMotion 0 := by
  intro v
  have hv : Measurable v := llmix_measurable_matVecMul hG₀ _ ξ
  have hv0 : ∀ᵐ ω₀ ∂P₀, v ω₀ ≠ 0 := by
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      simp [Book.Ch02.vecNorm] at hξ
    exact MatrixChaos.ae_mulVec_ne_zero_brownianSL hd hG₀ lam.toNNReal hξ0
  set a : Ω₀ → ℝ≥0∞ := fun ω₀ ↦
    ENNReal.ofReal (Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀)) ^ p with ha
  have ham : Measurable a := (ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Brownian.llgauss_continuous_vecNorm.measurable.comp hv))).pow_const p
  rw [llmix_lintegral_beta P₀ hv0 (g := fun q ↦ a q.1 * Φ q.2)
    ((ham.comp measurable_fst).mul (hΦ.comp measurable_snd)),
    lintegral_congr fun ω₀ ↦ lintegral_const_mul (a ω₀) hΦ, lintegral_mul_const _ ham]
  congr 1
  have h2 : ENNReal.ofReal (Real.sqrt 2) ^ p = ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_eq_div]
  have e : ∀ ω₀, a ω₀ = ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
      ENNReal.ofReal (Book.Ch02.vecNorm (v ω₀)) ^ p := fun ω₀ ↦ by
    simp only [ha]
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hp, h2]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    llmix_lintegral_vecNorm_rpow hd hG₀ lam.toNNReal hξ p, Real.coe_toNNReal _ hlam]

/-- **Corollary 3.19(b)** (`01-statements.tex:394–401`), `e.L.moments`, conditional on the last
conclusion of Theorem 3.18 at `t₀ = 1`: the statement of `tendsto_lagMoments` with that premise. -/
theorem llcmom_lagMoments_of_lawPath (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (hlaw : haveI : NeZero d := ⟨by omega⟩
      let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
        lagExpect (M N) hd (hγ N) (m N) G
      let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
      let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
      let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
      let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
        solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
          (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
      let Q : ℕ → ContinuousPath (Vec d) → Set (Vec d) := fun N w ↦
        cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
      let B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
        cubeMatrix (M N).nu_pos (m N) 0 (Q N w) ω
      let Y : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
        energyTensor (M N) (m N) (Q N w) ω
      let Xt : ℕ → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, Vec d) := fun N w ↦
        windowOf 0 1 (τ N) fun t ↦ (3 : ℝ) ^ (-n N) • (w (stoppedTime (U N) t w) - w 0)
      let Mt : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
        fun N ω w ↦ windowOf 0 1 (τ N) fun t ↦ (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w
      let Af : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
        (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (g N ω) t w).toReal
      let At : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
        fun N ω w ↦ windowOf 0 1 (τ N) (Af N ω w)
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
        let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
        let BW : Measure (ContinuousPath (Vec d)) :=
          (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure
        let W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) 1, Vec d) := fun w ↦
          windowOf 0 1 1 fun t ↦ w t
        ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) 1, Vec d) × C(Set.Icc (0 : ℝ) 1, ℝ) ×
            C(Set.Icc (0 : ℝ) 1, ℝ)) →ᵇ ℝ≥0,
          Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w, Mt N ω w, At N ω w)) atTop
            (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
                windowOf 0 1 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
                windowOf 0 1 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ))) ∂BW
              ∂P₀))) :
    ∀ p : ℝ, 0 < p →
      let s : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p))
      let G : ℝ := Real.exp (growthExponent d p * lam)
      let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
        ∂brownianMotion 0
      Tendsto (fun N ↦ s N * lagStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagDissipationFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) := by
  have : NeZero d := ⟨by omega⟩
  intro p hp s G βstar
  obtain ⟨Ω₀, _, P₀, G₀, _, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  set BW : Measure (ContinuousPath (Vec d)) :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure with hBW
  set v : Ω₀ → Vec d := fun ω₀ ↦ matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀) ξ with hv
  have hvm : Measurable v := llmix_measurable_matVecMul hG₀ _ ξ
  choose X Y V hX hY hV hXY hlX hlY hlV hmX hmY hmV using fun N ↦
    llcmom_observables (M N) (hM N) hcstar.1 hd (hγ N) (m N) (n N) ξ hξ
  have hμ : ∀ N, IsProbabilityMeasure (Laws.lljoint_law (M N) hd (hγ N) (m N)) := fun N ↦
    Laws.lljoint_isProbabilityMeasure (M N) (hM N) hcstar.1 hd (hγ N) (m N)
  set s1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩ with hs1
  -- the three convergences in law
  have lawX : ∀ h : ℝ →ᵇ ℝ≥0, Tendsto
      (fun N ↦ ∫⁻ q, h (X N q) ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))) atTop
      (𝓝 (∫⁻ q, h (vecDot (v q.1) (q.2 1)) ∂(P₀.prod BW))) := by
    intro h
    have h1 := hlaw Ω₀ P₀ G₀ hG₀ (h.compContinuous ⟨fun z ↦ z.2.2.2.1 s1,
      (continuous_eval_const s1).comp (continuous_fst.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))⟩)
    have hm : Measurable fun q : Ω₀ × ContinuousPath (Vec d) ↦
        (h (vecDot (v q.1) (q.2 1)) : ℝ≥0∞) := by
      have hc : Continuous fun z : Vec d × ContinuousPath (Vec d) ↦ vecDot z.1 (z.2 1) := by
        have he : Continuous fun z : Vec d × ContinuousPath (Vec d) ↦ z.2 1 :=
          (continuous_eval_const (1 : ℝ≥0)).comp continuous_snd
        unfold vecDot
        fun_prop
      exact h.continuous.measurable.coe_nnreal_ennreal.comp
        (hc.measurable.comp ((hvm.comp measurable_fst).prodMk measurable_snd))
    have hr : ∫⁻ q, h (vecDot (v q.1) (q.2 1)) ∂(P₀.prod BW) =
        ∫⁻ ω₀, ∫⁻ w, h (windowOf 0 1 1 (fun t ↦ vecDot (v ω₀) (w t)) s1) ∂BW ∂P₀ := by
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun ω₀ ↦ lintegral_congr fun w ↦ ?_
      rw [llcmom_window_vecDot]
      simp only [hs1, Real.toNNReal_one]
    rw [hr]
    exact h1.congr fun N ↦ hlX N h
  have lawY : ∀ h : ℝ →ᵇ ℝ≥0, Tendsto
      (fun N ↦ ∫⁻ q, h (Y N q) ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))) atTop
      (𝓝 (∫⁻ q, h (Real.sqrt 2 * Book.Ch02.vecNorm (v q.1) *
        (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v q.1) q.2 t|)) ∂(P₀.prod BW))) := by
    intro h
    have h1 := hlaw Ω₀ P₀ G₀ hG₀ (h.compContinuous ⟨fun z ↦ ‖z.2.2.2.1‖,
      continuous_norm.comp (continuous_fst.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))⟩)
    have hm : Measurable fun q : Ω₀ × ContinuousPath (Vec d) ↦
        (h (Real.sqrt 2 * Book.Ch02.vecNorm (v q.1) *
          (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v q.1) q.2 t|)) : ℝ≥0∞) := by
      have hn : Measurable fun q : Ω₀ × ContinuousPath (Vec d) ↦ Book.Ch02.vecNorm (v q.1) :=
        Brownian.llgauss_continuous_vecNorm.measurable.comp (hvm.comp measurable_fst)
      have hβ : Measurable fun q : Ω₀ × ContinuousPath (Vec d) ↦ llmixBeta (v q.1) q.2 :=
        Brownian.measurable_projPath.comp
          ((hn.inv.smul (hvm.comp measurable_fst)).prodMk measurable_snd)
      exact h.continuous.measurable.coe_nnreal_ennreal.comp
        ((measurable_const.mul hn).mul (llcmix_measurable_sup.comp hβ))
    have hr : ∫⁻ q, h (Real.sqrt 2 * Book.Ch02.vecNorm (v q.1) *
          (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v q.1) q.2 t|)) ∂(P₀.prod BW) =
        ∫⁻ ω₀, ∫⁻ w, h ‖windowOf 0 1 1 (fun t ↦ vecDot (v ω₀) (w t))‖ ∂BW ∂P₀ := by
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun ω₀ ↦ lintegral_congr fun w ↦ ?_
      rw [llcmix_norm_window_vecDot]
    rw [hr]
    exact h1.congr fun N ↦ hlY N h
  have lawV : ∀ h : ℝ →ᵇ ℝ≥0, Tendsto
      (fun N ↦ ∫⁻ q, h (V N q) ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))) atTop
      (𝓝 (∫⁻ ω₀, h (2 * vecNormSq (v ω₀)) ∂P₀)) := by
    intro h
    have h1 := hlaw Ω₀ P₀ G₀ hG₀ (h.compContinuous ⟨fun z ↦ z.2.2.2.2 s1,
      (continuous_eval_const s1).comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))⟩)
    have hr : ∫⁻ ω₀, h (2 * vecNormSq (v ω₀)) ∂P₀ = ∫⁻ ω₀, ∫⁻ _w,
        h (windowOf 0 1 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (v ω₀)) s1) ∂BW ∂P₀ := by
      refine lintegral_congr fun ω₀ ↦ ?_
      rw [lintegral_const, hBW, measure_univ, mul_one, hs1, llcmom_window_variance]
    rw [hr]
    exact h1.congr fun N ↦ hlV N h
  -- uniform integrability from Lemma 14.1(a)
  set q : ℝ := max 2 (2 * p) with hq
  have hq2 : 2 ≤ q := le_max_left _ _
  have hpq : p < q := lt_of_lt_of_le (by linarith) (le_max_right 2 (2 * p))
  obtain ⟨C, hC⟩ := lllaw1_normalized_le d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam
    hlam hlim q hq2
  have hbY : ∀ᶠ N in atTop, ∫⁻ z, ENNReal.ofReal |Y N z| ^ q
      ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)) ≤ ENNReal.ofReal C := by
    filter_upwards [hC] with N hN
    rw [← hmY N q (by linarith)]
    exact (hN ξ hξ).1
  have hbX : ∀ᶠ N in atTop, ∫⁻ z, ENNReal.ofReal |X N z| ^ q
      ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)) ≤ ENNReal.ofReal C := by
    filter_upwards [hbY] with N hN
    exact (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hXY N z))
      (by linarith)).trans hN
  have hbV : ∀ᶠ N in atTop, ∫⁻ z, ENNReal.ofReal |V N z| ^ (q / 2)
      ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)) ≤ ENNReal.ofReal C := by
    filter_upwards [hC] with N hN
    rw [← hmV N q (by linarith)]
    exact (hN ξ hξ).2
  have hvn : Measurable fun ω₀ ↦ vecNormSq (v ω₀) := by
    have h : Continuous fun x : Vec d ↦ vecNormSq x := by
      unfold vecNormSq vecDot
      fun_prop
    exact h.measurable.comp hvm
  have hn : Measurable fun z : Ω₀ × ContinuousPath (Vec d) ↦ Book.Ch02.vecNorm (v z.1) :=
    Brownian.llgauss_continuous_vecNorm.measurable.comp (hvm.comp measurable_fst)
  have hβ : Measurable fun z : Ω₀ × ContinuousPath (Vec d) ↦ llmixBeta (v z.1) z.2 :=
    Brownian.measurable_projPath.comp
      ((hn.inv.smul (hvm.comp measurable_fst)).prodMk measurable_snd)
  have hZX : Measurable fun z : Ω₀ × ContinuousPath (Vec d) ↦ vecDot (v z.1) (z.2 1) := by
    have hc : Continuous fun z : Vec d × ContinuousPath (Vec d) ↦ vecDot z.1 (z.2 1) := by
      have he : Continuous fun z : Vec d × ContinuousPath (Vec d) ↦ z.2 1 :=
        (continuous_eval_const (1 : ℝ≥0)).comp continuous_snd
      unfold vecDot
      fun_prop
    exact hc.measurable.comp ((hvm.comp measurable_fst).prodMk measurable_snd)
  have hZY : Measurable fun z : Ω₀ × ContinuousPath (Vec d) ↦
      Real.sqrt 2 * Book.Ch02.vecNorm (v z.1) *
        (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v z.1) z.2 t|) :=
    (measurable_const.mul hn).mul (llcmix_measurable_sup.comp hβ)
  have ha0 : ∀ x : Vec d, 0 ≤ Real.sqrt 2 * Book.Ch02.vecNorm x := fun x ↦
    mul_nonneg (Real.sqrt_nonneg _) (Book.Ch02.vecNorm_nonneg _)
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := Real.rpow_nonneg (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · have h := llmix_tendsto_lintegral_rpow (fun N ↦ (hX N).aemeasurable) hZX.aemeasurable lawX
      hp hpq ENNReal.ofReal_ne_top hbX
    have e : ∫⁻ z, ENNReal.ofReal |vecDot (v z.1) (z.2 1)| ^ p ∂(P₀.prod BW) =
        ENNReal.ofReal (gaussAbsMoment p * G) := by
      rw [lintegral_prod (fun z : Ω₀ × ContinuousPath (Vec d) ↦
          ENNReal.ofReal |vecDot (v z.1) (z.2 1)| ^ p)
        ((ENNReal.measurable_ofReal.comp hZX.norm).pow_const p).aemeasurable]
      have e1 : ∀ ω₀ (w : ContinuousPath (Vec d)),
          ENNReal.ofReal |vecDot (v ω₀) (w 1)| ^ p =
            ENNReal.ofReal (Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀)) ^ p *
              ENNReal.ofReal |llmixBeta (v ω₀) w 1| ^ p := fun ω₀ w ↦ by
        rw [llmix_vecDot_eq, abs_mul, abs_of_nonneg (ha0 _), ENNReal.ofReal_mul (ha0 _),
          ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      have hΦ : Measurable fun b : ContinuousPath ℝ ↦ ENNReal.ofReal |b 1| ^ p :=
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          (ContinuousMap.measurable_eval 1))).pow_const p
      simp_rw [e1]
      rw [llcmom_lintegral_limit hd hG₀ hlam hξ hp.le hΦ,
        llmix_lintegral_eval_one (g := fun z ↦ ENNReal.ofReal |z| ^ p)
          ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const p),
        mul_right_comm, llcmom_gaussAbsMoment_eq p hp.le, ← ENNReal.ofReal_mul' hG0]
    rw [e] at h
    exact h.congr fun N ↦ (hmX N p hp).symm
  · have h := llmix_tendsto_lintegral_rpow (fun N ↦ (hV N).aemeasurable)
      (hvn.const_mul 2).aemeasurable lawV (p := p / 2) (q := q / 2) (by positivity)
      (by linarith) ENNReal.ofReal_ne_top hbV
    have e : ∫⁻ ω₀, ENNReal.ofReal |2 * vecNormSq (v ω₀)| ^ (p / 2) ∂P₀ =
        ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) := by
      have e1 : ∀ ω₀, ENNReal.ofReal |2 * vecNormSq (v ω₀)| ^ (p / 2) =
          ENNReal.ofReal (Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀)) ^ p := fun ω₀ ↦ by
        have hs : 2 * vecNormSq (v ω₀) = (Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀)) ^ (2 : ℝ) := by
          rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by norm_num),
            Book.Ch02.vecNorm_sq_eq_vecNormSq]
        rw [hs, abs_of_nonneg (Real.rpow_nonneg (ha0 _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (ha0 _) zero_le_two, ← ENNReal.rpow_mul,
          mul_div_cancel₀ _ two_ne_zero]
      have h1 := llcmom_lintegral_limit hd hG₀ hlam hξ hp.le (Φ := fun _ ↦ 1) measurable_const
      simp only [mul_one, lintegral_const, measure_univ] at h1
      simp_rw [e1]
      rw [ENNReal.ofReal_mul h2p]
      exact h1
    rw [e] at h
    exact h.congr fun N ↦ (hmV N p hp).symm
  · have h := llmix_tendsto_lintegral_rpow (fun N ↦ (hY N).aemeasurable) hZY.aemeasurable lawY
      hp hpq ENNReal.ofReal_ne_top hbY
    have e : ∫⁻ z, ENNReal.ofReal |Real.sqrt 2 * Book.Ch02.vecNorm (v z.1) *
          (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v z.1) z.2 t|)| ^ p ∂(P₀.prod BW) =
        ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar := by
      rw [lintegral_prod (fun z : Ω₀ × ContinuousPath (Vec d) ↦
        ENNReal.ofReal |Real.sqrt 2 * Book.Ch02.vecNorm (v z.1) *
          (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v z.1) z.2 t|)| ^ p)
        ((ENNReal.measurable_ofReal.comp hZY.norm).pow_const p).aemeasurable]
      have e1 : ∀ ω₀ (w : ContinuousPath (Vec d)),
          ENNReal.ofReal |Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀) *
              (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v ω₀) w t|)| ^ p =
            ENNReal.ofReal (Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀)) ^ p *
              ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |llmixBeta (v ω₀) w t|) ^ p :=
          fun ω₀ w ↦ by
        rw [abs_of_nonneg (mul_nonneg (ha0 _) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)),
          ENNReal.ofReal_mul (ha0 _),
          ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      have hΦ : Measurable fun b : ContinuousPath ℝ ↦
          ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |b t|) ^ p :=
        (ENNReal.measurable_ofReal.comp llcmix_measurable_sup).pow_const p
      simp_rw [e1]
      rw [llcmom_lintegral_limit hd hG₀ hlam hξ hp.le hΦ, ← ENNReal.ofReal_mul h2p]
    rw [e] at h
    exact h.congr fun N ↦ (hmY N p hp).symm

end LagrangianIntermittency.PathLaw
