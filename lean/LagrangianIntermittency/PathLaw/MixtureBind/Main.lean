module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
import LagrangianIntermittency.PathLaw.Mixture.Ratio
import LagrangianIntermittency.PathLaw.Mixture.Cell
import LagrangianIntermittency.PathLaw.MixtureBind.Rescale
import LagrangianIntermittency.PathLaw.MixtureBind.Window
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.PathLaw.Triple.Window
import MatrixChaos.Angular.Semigroup.Restart

/-!
# Corollary 3.19(a) from Theorem 3.18 (`sections/11-law.tex:77-79`)

`llcmix_of_lawPath` is the statement of Corollary 3.19(a), `e.L.mixture`, with one extra premise:
the first clause and the joint convergence `e.L.law` of Theorem 3.18 on the window `t₀ = 1`. The
three limits come from the continuous maps `f ↦ f(1)`, `f ↦ sup |f|` of the joint law; the third one
also uses `σ̄_m/σ̄_n → e^λ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

open scoped Classical in
/-- Corollary 3.19(a) (`01-statements.tex:388–392`), conditionally on the conclusions of Theorem
3.18 (`tendsto_law_path`, `t₀ = 1`) which it uses: the dissipation window is almost surely genuine,
and `e.L.law`. -/
theorem llcmix_of_lawPath (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (hlaw :
      haveI : NeZero d := ⟨by omega⟩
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
        (∀ N, E N (fun ω w ↦ if Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦
            Af N ω w ((s : ℝ) * τ N).toNNReal) then 1 else 0) = 1) ∧
        ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) 1, Vec d) × C(Set.Icc (0 : ℝ) 1, ℝ) ×
            C(Set.Icc (0 : ℝ) 1, ℝ)) →ᵇ ℝ≥0,
          Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w, Mt N ω w, At N ω w)) atTop
            (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
                windowOf 0 1 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
                windowOf 0 1 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ))) ∂BW
              ∂P₀))) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let b : ℝ := 1 / ((d : ℝ) + 2)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (τ N).toNNReal w)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ z, f (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (F ω₀) ξ) * z)
          ∂gaussianReal 0 1 ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * (pathMaxIncrement (U N) (u N ω) (τ N).toNNReal w).toReal)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ w, f (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (F ω₀) ξ) *
          ⨆ s : Set.Icc (0 : ℝ≥0) 1, |w s|) ∂brownianMotion 0 ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((pathDissipation (U N) (M N).nu (g N ω) (τ N).toNNReal w).toReal /
            (2 * τ N * sigmaBar (M N) (m N)))) atTop
        (𝓝 (∫⁻ ω₀, f (Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ)) ∂P₀))) ∧
      P₀.map (fun ω₀ ↦ Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ)) =
        (gaussianReal 0 lam.toNNReal).map
          (fun z ↦ Real.exp (2 * Real.sqrt b * z - 2 * b * lam)) := by
  have : NeZero d := ⟨by omega⟩
  intro E τ U u g b Ω₀ _ P₀ _ G₀ hG₀ F
  have h := hlaw Ω₀ P₀ G₀ hG₀
  let one : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let BW : Measure (ContinuousPath (Vec d)) :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure
  let A : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
    (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (g N ω) t w).toReal
  have hτ : ∀ N, 0 < τ N := fun N ↦
    div_pos (zpow_pos (by norm_num) _) (Annealed.sigmaBar (M N) (n N)).2
  have h3 : ∀ N, (0 : ℝ) < (3 : ℝ) ^ (-n N) := fun N ↦ zpow_pos (by norm_num) _
  have hu : ∀ N ω, Continuous (u N ω) := fun N ω ↦
    (Paths.isContinuousRep_continuousSolution (M N) (m N) ξ ω).1
  let v : Ω₀ → Vec d := fun ω₀ ↦ matVecMul (F ω₀) ξ
  have hvm : Measurable v := llmix_measurable_matVecMul hG₀ lam.toNNReal ξ
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hξ
  have hv0 : ∀ᵐ ω₀ ∂P₀, v ω₀ ≠ 0 :=
    MatrixChaos.ae_mulVec_ne_zero_brownianSL hd hG₀ lam.toNNReal hξ0
  have hnorm : Measurable fun ω₀ ↦ Book.Ch02.vecNorm (v ω₀) := by
    have hc : Continuous fun x : Vec d ↦ Book.Ch02.vecNorm x := by
      unfold Book.Ch02.vecNorm
      fun_prop
    exact hc.measurable.comp hvm
  refine ⟨fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_, llmix_map_exp_neg_mul_vecNormSq hd hG₀ hlam hξ⟩
  · have h1 : Tendsto (fun N ↦ E N fun ω w ↦ (f ((windowOf 0 1 (τ N) fun t ↦
          (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w) one) : ℝ≥0∞)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ w, f ((windowOf 0 1 1 fun t : ℝ≥0 ↦ vecDot (v ω₀) (w t)) one)
          ∂BW ∂P₀)) :=
      h.2 (f.compContinuous ⟨fun p ↦ p.2.2.2.1 one, by fun_prop⟩)
    have hL : ∀ N ω (w : ContinuousPath (Vec d)), (windowOf 0 1 (τ N) fun t ↦
          (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w) one =
        (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (τ N).toNNReal w := fun N ω w ↦
      llcmix_windowOf_one (f := fun t ↦ (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w)
        (continuous_const.mul ((((hu N ω).comp (w.continuous.comp
          (llpath1_continuous_stoppedTime (U N) w))).sub continuous_const).comp
            (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const))))
    have hR : ∀ ω₀ (w : ContinuousPath (Vec d)),
        (windowOf 0 1 1 fun t : ℝ≥0 ↦ vecDot (v ω₀) (w t)) one = vecDot (v ω₀) (w 1) := by
      intro ω₀ w
      rw [llcmix_windowOf_one (f := fun t : ℝ≥0 ↦ vecDot (v ω₀) (w t))
        (by unfold vecDot; fun_prop), Real.toNNReal_one]
    simp only [hL, hR] at h1
    simp only [llmix_vecDot_eq] at h1
    have hg : Measurable fun q : Ω₀ × ContinuousPath ℝ ↦
        (f (Real.sqrt 2 * Book.Ch02.vecNorm (v q.1) * q.2 1) : ℝ≥0∞) :=
      (f.continuous.measurable.comp ((measurable_const.mul (hnorm.comp measurable_fst)).mul
        ((ContinuousMap.measurable_eval 1).comp measurable_snd))).coe_nnreal_ennreal
    rw [llmix_lintegral_beta P₀ hv0 hg] at h1
    refine h1.trans_eq (congrArg 𝓝 (lintegral_congr fun ω₀ ↦ ?_))
    exact llmix_lintegral_eval_one
      (g := fun z ↦ (f (Real.sqrt 2 * Book.Ch02.vecNorm (v ω₀) * z) : ℝ≥0∞)) (by fun_prop)
  · have h1 : Tendsto (fun N ↦ E N fun ω w ↦ (f ‖windowOf 0 1 (τ N) fun t ↦
          (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w‖ : ℝ≥0∞)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ w, f ‖windowOf 0 1 1 fun t : ℝ≥0 ↦ vecDot (v ω₀) (w t)‖ ∂BW ∂P₀)) :=
      h.2 (f.compContinuous ⟨fun p ↦ ‖p.2.2.2.1‖, by fun_prop⟩)
    simp only [fun N ω w ↦ llcmix_norm_window (U := U N) (hu N ω) (hτ N) (h3 N) w,
      llcmix_norm_window_vecDot] at h1
    have hg : Measurable fun q : Ω₀ × ContinuousPath ℝ ↦
        (f (Real.sqrt 2 * Book.Ch02.vecNorm (v q.1) *
          ⨆ s : Set.Icc (0 : ℝ≥0) 1, |q.2 s|) : ℝ≥0∞) :=
      (f.continuous.measurable.comp ((measurable_const.mul (hnorm.comp measurable_fst)).mul
        (llcmix_measurable_sup.comp measurable_snd))).coe_nnreal_ennreal
    rw [llmix_lintegral_beta P₀ hv0 hg] at h1
    exact h1
  · have ha : ∀ k : ℝ →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ (k (windowOf 0 1 (τ N) (A N ω w) one) : ℝ≥0∞)) atTop
          (𝓝 (∫⁻ ω₀, k (2 * vecNormSq (v ω₀)) ∂P₀)) := by
      intro k
      have h1 : Tendsto (fun N ↦ E N fun ω w ↦ (k (windowOf 0 1 (τ N) (A N ω w) one) : ℝ≥0∞))
          atTop (𝓝 (∫⁻ ω₀, ∫⁻ _w, k ((windowOf 0 1 1 fun t : ℝ≥0 ↦
            2 * (t : ℝ) * vecNormSq (v ω₀)) one) ∂BW ∂P₀)) :=
        h.2 (k.compContinuous ⟨fun p ↦ p.2.2.2.2 one, by fun_prop⟩)
      have hR : ∀ ω₀, (windowOf 0 1 1 fun t : ℝ≥0 ↦ 2 * (t : ℝ) * vecNormSq (v ω₀)) one =
          2 * vecNormSq (v ω₀) := by
        intro ω₀
        rw [llcmix_windowOf_one (f := fun t : ℝ≥0 ↦ 2 * (t : ℝ) * vecNormSq (v ω₀))
          (by fun_prop), Real.toNNReal_one, NNReal.coe_one, mul_one]
      simpa only [hR, lintegral_const, BW, measure_univ, mul_one] using h1
    have hY : AEMeasurable (fun ω₀ ↦ 2 * vecNormSq (v ω₀)) P₀ := by
      have hc : Continuous fun x : Vec d ↦ vecNormSq x := by
        unfold vecNormSq vecDot
        fun_prop
      exact (measurable_const.mul (hc.measurable.comp hvm)).aemeasurable
    have hc : Tendsto (fun N ↦ sigmaBar (M N) (n N) / (2 * sigmaBar (M N) (m N))) atTop
        (𝓝 (Real.exp (-lam) / 2)) := by
      have := ((llmix_tendsto_sigmaBar_div d hd cstar hcstar γ (fun N ↦ (hγ N).1) hγ0 M hM
        hRot m n hmn lam hlim).inv₀ (Real.exp_pos _).ne').div_const 2
      rw [← Real.exp_neg] at this
      refine this.congr fun N ↦ ?_
      rw [inv_div, div_div, mul_comm]
    have h2 := llcmix_tendsto_mul (S := (ℤ → ShellField d) × ContinuousPath (Vec d)) (ν := P₀)
      (fun N G ↦ E N fun ω w ↦ G (ω, w))
      (fun N G H hGH ↦ lintegral_mono fun ω ↦ mul_le_mul' le_rfl
        (lintegral_mono fun x ↦ lintegral_mono fun w ↦ hGH _))
      (fun N q ↦ windowOf 0 1 (τ N) (A N q.1 q.2) one) hY ha hc f
    have hlimit : ∫⁻ ω₀, (f (Real.exp (-lam) / 2 * (2 * vecNormSq (v ω₀))) : ℝ≥0∞) ∂P₀ =
        ∫⁻ ω₀, f (Real.exp (-lam) * vecNormSq (v ω₀)) ∂P₀ :=
      lintegral_congr fun ω₀ ↦ by
        rw [show Real.exp (-lam) / 2 * (2 * vecNormSq (v ω₀)) =
          Real.exp (-lam) * vecNormSq (v ω₀) by ring]
    rw [hlimit] at h2
    refine h2.congr fun N ↦ ?_
    refine llcmix_lagExpect_congr (M N) hd (hγ N) (m N)
      (fun ω w ↦ Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ A N ω w ((s : ℝ) * τ N).toNNReal)
      (h.1 N) fun ω w hc ↦ ?_
    have hσ : 0 < sigmaBar (M N) (n N) := (Annealed.sigmaBar (M N) (n N)).2
    have hσ' : 0 < sigmaBar (M N) (m N) := (Annealed.sigmaBar (M N) (m N)).2
    have h9 : (0 : ℝ) < (3 : ℝ) ^ (2 * n N) := zpow_pos (by norm_num) _
    change (f (_ * windowOf 0 1 (τ N) (A N ω w) one) : ℝ≥0∞) = _
    rw [llcmix_windowOf_one hc]
    congr 2
    simp only [A, τ, diffusiveTime, zpow_neg]
    field_simp

end LagrangianIntermittency.PathLaw
