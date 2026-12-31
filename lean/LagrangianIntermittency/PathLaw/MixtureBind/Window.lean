module

public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.PathLaw.Mixture.Beta
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.PathMoments.LowerCell.Theta

/-!
# Windows at the final time and their suprema (`sections/11-law.tex:79`)

`3^{−n}𝖬*_{τ_n} = sup_{s ≤ 1} |𝖬̃_s|`, the corresponding supremum of the limit process
`√2 F_λξ·W`, and the replacement, under `lagExpect`, of a functional by one which agrees with it on
an event of full probability.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

private theorem ae_eq_one_of_lintegral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ≥0∞} (h1 : ∀ x, h x ≤ 1) (hh : ∫⁻ x, h x ∂μ = 1) :
    ∀ᵐ x ∂μ, h x = 1 := by
  obtain ⟨g, hg, hgh, he⟩ := exists_measurable_le_lintegral_eq μ h
  have hg1 : g =ᵐ[μ] fun _ ↦ 1 :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun x ↦ (hgh x).trans (h1 x))
      (by rw [← he, hh]; exact ENNReal.one_ne_top) aemeasurable_const
      (by rw [← he, hh, lintegral_one, measure_univ])
  filter_upwards [hg1] with x hx
  exact le_antisymm (h1 x) (hx ▸ hgh x)

/-- If `P` has probability one under the joint law of `01-statements.tex:360`, then functionals
which agree on `P` have the same `lagExpect` (no measurability is needed). -/
theorem llcmix_lagExpect_congr (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m : ℤ) (P : (ℤ → ShellField d) → ContinuousPath (Vec d) → Prop) [∀ ω w, Decidable (P ω w)]
    (hP : lagExpect M hd hγ m (fun ω w ↦ if P ω w then 1 else 0) = 1)
    {G H : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞} (h : ∀ ω w, P ω w → G ω w = H ω w) :
    lagExpect M hd hγ m G = lagExpect M hd hγ m H := by
  have hν : IsProbabilityMeasure ((volume (cube (0 : Vec d) (m - 2)))⁻¹ •
      volume.restrict (cube (0 : Vec d) (m - 2))) :=
    PathMoments.ljlowA_isProbabilityMeasure_cube 0 (m - 2)
  have hsa : ∀ (ω : ℤ → ShellField d) (K : ContinuousPath (Vec d) → ℝ≥0∞),
      startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω) (cube 0 (m - 2)) K =
        ∫⁻ x, ∫⁻ w, K w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          ∂((volume (cube (0 : Vec d) (m - 2)))⁻¹ • volume.restrict (cube (0 : Vec d) (m - 2))) := by
    intro ω K
    rw [lintegral_smul_measure]
    rfl
  have hprob : ∀ (ω : ℤ → ShellField d) (x : Vec d),
      IsProbabilityMeasure (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure :=
    fun ω x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  have hw : ∀ (ω : ℤ → ShellField d) (x : Vec d),
      ∫⁻ w, (if P ω w then (1 : ℝ≥0∞) else 0)
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure ≤ 1 := fun ω x ↦ by
    have := hprob ω x
    refine (lintegral_mono fun w ↦ ?_).trans_eq (lintegral_one.trans measure_univ)
    split <;> simp
  unfold lagExpect at hP ⊢
  simp only [hsa] at hP ⊢
  have hω := ae_eq_one_of_lintegral_eq_one (fun ω ↦
    (lintegral_mono (hw ω)).trans_eq (lintegral_one.trans measure_univ)) hP
  refine lintegral_congr_ae (hω.mono fun ω hω ↦ lintegral_congr_ae ?_)
  filter_upwards [ae_eq_one_of_lintegral_eq_one (hw ω) hω] with x hx
  have := hprob ω x
  refine lintegral_congr_ae ?_
  filter_upwards [ae_eq_one_of_lintegral_eq_one (fun w ↦ by split <;> simp) hx] with w hw1
  exact h ω w (by_contra fun hn ↦ by simp [hn] at hw1)

/-- The window over `[0,1]` of a continuous process, at the final time, is its value at time `τ`. -/
theorem llcmix_windowOf_one {E : Type*} [TopologicalSpace E] [Zero E] {τ : ℝ} {f : ℝ≥0 → E}
    (h : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ f ((s : ℝ) * τ).toNNReal) :
    windowOf 0 1 τ f ⟨1, zero_le_one, le_rfl⟩ = f τ.toNNReal := by
  rw [windowOf_apply h, one_mul]

/-- `3^{−n}𝖬*_{τ} = sup_{s ≤ 1} |𝖬̃_s|` (`c = 3^{−n}`). -/
theorem llcmix_norm_window {U : Set (Vec d)} {u : Vec d → ℝ} (hu : Continuous u) {τ c : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (w : ContinuousPath (Vec d)) :
    ‖windowOf 0 1 τ fun t ↦ c * pathIncrement U u t w‖ =
      c * (pathMaxIncrement U u τ.toNNReal w).toReal := by
  have hM : Continuous fun t : ℝ≥0 ↦ pathIncrement U u t w :=
    (hu.comp (w.continuous.comp (llpath1_continuous_stoppedTime U w))).sub continuous_const
  have hf : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦
      c * pathIncrement U u ((s : ℝ) * τ).toNNReal w :=
    continuous_const.mul (hM.comp (continuous_real_toNNReal.comp
      (continuous_subtype_val.mul continuous_const)))
  set W := windowOf 0 1 τ fun t ↦ c * pathIncrement U u t w with hW
  have hWs : ∀ s : Set.Icc (0 : ℝ) 1, ‖W s‖ = c * |pathIncrement U u ((s : ℝ) * τ).toNNReal w| := by
    intro s
    rw [hW, windowOf_apply hf, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  have hsup : pathMaxIncrement U u τ.toNNReal w = ENNReal.ofReal (c⁻¹ * ‖W‖) := by
    refine le_antisymm (iSup₂_le fun s hs ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · have hsτ : (s : ℝ) ≤ τ := by
        have := NNReal.coe_le_coe.2 hs.2
        rwa [Real.coe_toNNReal _ hτ.le] at this
      have h := W.norm_coe_le_norm
        ⟨(s : ℝ) / τ, div_nonneg s.coe_nonneg hτ.le, (div_le_one hτ).2 hsτ⟩
      rw [hWs] at h
      simp only [div_mul_cancel₀ _ hτ.ne', Real.toNNReal_coe] at h
      rwa [inv_mul_eq_div, le_div_iff₀' hc]
    · have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
      obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (map_continuous W).norm.continuousOn
      have hle : ‖W‖ ≤ ‖W s‖ :=
        (W.norm_le (norm_nonneg _)).2 fun r ↦ hs (Set.mem_univ r)
      rw [hWs] at hle
      refine le_iSup₂_of_le ((s : ℝ) * τ).toNNReal
        ⟨zero_le, Real.toNNReal_le_toNNReal (mul_le_of_le_one_left hτ.le s.2.2)⟩
        (ENNReal.ofReal_le_ofReal ?_)
      rwa [inv_mul_eq_div, div_le_iff₀' hc]
  rw [hsup, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _)),
    mul_inv_cancel_left₀ hc.ne']

/-- `sup_{s ≤ 1} |v·W_s| = √2 |v| β*`, `β* = sup_{s ≤ 1} |β_s|`. -/
theorem llcmix_norm_window_vecDot (v : Vec d) (w : ContinuousPath (Vec d)) :
    ‖windowOf 0 1 1 fun t ↦ vecDot v (w t)‖ =
      Real.sqrt 2 * Book.Ch02.vecNorm v *
        ⨆ s : Set.Icc (0 : ℝ≥0) 1, |llmixBeta v w s| := by
  have hf : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ vecDot v (w ((s : ℝ) * 1).toNNReal) := by
    unfold vecDot
    fun_prop
  have h0 : 0 ≤ Real.sqrt 2 * Book.Ch02.vecNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (Book.Ch02.vecNorm_nonneg _)
  let e : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ≥0) 1 := fun s ↦
    ⟨(s : ℝ).toNNReal, zero_le, Real.toNNReal_le_one.2 s.2.2⟩
  have he : Function.Surjective e := fun r ↦
    ⟨⟨r.1, r.1.coe_nonneg, NNReal.coe_le_one.2 r.2.2⟩, Subtype.ext Real.toNNReal_coe⟩
  rw [ContinuousMap.norm_eq_iSup_norm, Real.mul_iSup_of_nonneg h0,
    ← he.iSup_comp fun r : Set.Icc (0 : ℝ≥0) 1 ↦
      Real.sqrt 2 * Book.Ch02.vecNorm v * |llmixBeta v w r|]
  refine iSup_congr fun s ↦ ?_
  rw [windowOf_apply (f := fun t ↦ vecDot v (w t)) hf, mul_one, llmix_vecDot_eq, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg h0]

/-- `b ↦ sup_{s ≤ 1} |b_s|` is measurable on path space. -/
theorem llcmix_measurable_sup :
    Measurable fun b : ContinuousPath ℝ ↦ ⨆ s : Set.Icc (0 : ℝ≥0) 1, |b s| := by
  have h : Continuous fun b : C(ℝ≥0, ℝ) ↦ ‖b.restrict (Set.Icc (0 : ℝ≥0) 1)‖ :=
    (ContinuousMap.continuous_restrict _).norm
  simp only [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.restrict_apply, Real.norm_eq_abs] at h
  exact h.measurable

end LagrangianIntermittency.PathLaw
