module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.PathLaw.Quadratic.Limit
public import LagrangianIntermittency.PathLaw.Quadratic.Sample
import LagrangianIntermittency.PathLaw.Triple.Affine
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.PathLaw.Tight.Modulus
import LagrangianIntermittency.PathLaw.Moments.Parts
import LagrangianIntermittency.PathLaw.Moments.Compare
import LagrangianIntermittency.Laws.QuadVar.Modulus
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Paths.Measurable.Grad

/-!
# The three estimates behind the fixed-time convergence (Theorem 3.18, Step 3)

The moments of `Ã` and `3^{-n}𝖬` (`lllaw1_moments_parts`), the modulus of `Ã` on partitions
(`lllaw2_tight`) and the first affine limit at partition points (`llpath1_tendsto_affine`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Finset
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

open Laws.QuadVar

variable {d : ℕ}

/-- `(3^{-n})² = 3^{-2n}`. -/
theorem llpath2_scale_sq (n : ℤ) : ((3 : ℝ) ^ (-n)) ^ 2 = (3 : ℝ) ^ (-(2 * n)) := by
  rw [sq, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  congr 1
  ring

/-- The points of the partition of `[0, sτ]` are the points of that of `[0, s]` times `τ`. -/
private theorem llpath2_point {τ t₀ s : ℝ} (hτ : 0 ≤ τ) (hs : s ∈ Set.Icc (0 : ℝ) t₀) (k i : ℕ)
    (hi : i ≤ k + 1) :
    ((llqv_pt s.toNNReal k i : ℝ) * τ).toNNReal = llqv_pt (s * τ).toNNReal k i ∧
      (llqv_pt s.toNNReal k i : ℝ) ∈ Set.Icc (0 : ℝ) t₀ := by
  have e : (llqv_pt s.toNNReal k i : ℝ) = (i : ℝ) * s / (k + 1) := by
    simp [llqv_pt, Real.coe_toNNReal s hs.1]
  refine ⟨?_, NNReal.coe_nonneg _, ?_⟩
  · apply NNReal.eq
    rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) hτ), e]
    simp [llqv_pt, Real.coe_toNNReal _ (mul_nonneg hs.1 hτ)]
    ring
  · refine le_trans ?_ hs.2
    have h := llqv_pt_le s.toNNReal hi
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1] at h
    exact h

/-- The moments of `Ã` and of the maximum of `3^{-n}𝖬`, uniformly for `s ≤ t₀` and large `N`. -/
theorem llpath2_moments_input (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ)
    (G : ℕ → (ℤ → ShellField d) → Vec d → Vec d)
    (hG : ∀ N, Measurable fun q : (ℤ → ShellField d) × Vec d ↦ G N q.1 q.2)
    (hGae : ∀ N ω, haveI : NeZero d := ⟨by omega⟩
      ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m N)),
        G N ω x = solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
          (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω
            (cube_isDomain 0 (m N)).2.1) ξ 0 x) :
    let μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) := fun N ↦
      Laws.lljoint_law (M N) hd (hγ N) (m N)
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let a : ℕ → ℝ := fun N ↦ (3 : ℝ) ^ (-n N)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t₀, ∀ᶠ N in atTop,
      ∫⁻ p, ENNReal.ofReal (llpath2_A (M N) (m N) (G N) (a N) (s * τ N).toNNReal p ^ 4) ∂μ N ≤
          ENNReal.ofReal C ∧
        ∃ B : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ, Measurable B ∧
          ∫⁻ p, ENNReal.ofReal (B p ^ 8) ∂μ N ≤ ENNReal.ofReal C ∧
          ∀ᵐ p ∂μ N, ∀ t ≤ (s * τ N).toNNReal, |llpath2_X (M N) (m N) ξ (a N) t p| ≤ B p := by
  intro μ τ a
  have : NeZero d := ⟨by omega⟩
  have hc := hcstar.1
  have hτ0 (N : ℕ) : 0 ≤ τ N := lllaw1_diffusiveTime_nonneg _ _
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦
    Laws.lljoint_isProbabilityMeasure _ (hM N) hc hd (hγ N) _
  have ha0 (N : ℕ) : 0 ≤ a N := (zpow_pos (by norm_num) _).le
  set U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N) with hU
  set X : ℕ → ℝ≥0 → (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ := fun N ↦
    llpath2_X (M N) (m N) ξ (a N) with hX
  set A : ℕ → ℝ≥0 → (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ := fun N ↦
    llpath2_A (M N) (m N) (G N) (a N) with hA
  obtain ⟨C, hC⟩ := lllaw1_moments_parts d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam
    hlam hlim t₀ 8 (by norm_num)
  have hpow (N : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * 8)) =
      ENNReal.ofReal (a N ^ 8) := by
    rw [Real.rpow_mul (by norm_num), ← Int.cast_neg, Real.rpow_intCast,
      show a N = (3 : ℝ) ^ (-n N) from rfl]
    norm_num
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro s hs
  filter_upwards [hC] with N hN
  obtain ⟨-, hMax, hDis⟩ := hN ξ hξ
  have hCC : ENNReal.ofReal C ≤ ENNReal.ofReal (max C 0) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hst : (s * τ N).toNNReal ≤ (t₀ * diffusiveTime (M N) (n N)).toNNReal :=
    Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hs.2 (hτ0 N))
  set T : ℝ≥0 := (t₀ * diffusiveTime (M N) (n N)).toNNReal with hT
  set u : (ℤ → ShellField d) → Vec d → ℝ := fun ω ↦ continuousSolution (M N) (m N) ξ ω with hu
  have huc (ω : ℤ → ShellField d) : Continuous (u ω) :=
    (Paths.isContinuousRep_continuousSolution (M N) (m N) ξ ω).1
  have hum : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ u q.1 q.2 := by
    have h := (Paths.measurable_continuousSolution (M N) (m N)).comp
      (measurable_fst.prodMk ((measurable_const (a := ξ)).prodMk measurable_snd) :
        Measurable fun q : (ℤ → ShellField d) × Vec d ↦ (q.1, ξ, q.2))
    simpa only [Function.comp_def] using h
  have hMm : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
      pathMaxIncrement (U N) (u p.1) T p.2 :=
    Paths.measurable_pathMaxIncrement (cube_isDomain (0 : Vec d) (m N)).1 (u := u) hum huc T
  have hMtop (p : (ℤ → ShellField d) × ContinuousPath (Vec d)) :
      pathMaxIncrement (U N) (u p.1) T p.2 ≠ ⊤ := by
    have hct : Continuous fun t : ℝ≥0 ↦ |pathIncrement (U N) (u p.1) t p.2| := by
      have h1 : Continuous fun t : ℝ≥0 ↦ p.2 (stoppedTime (U N) t p.2) :=
        p.2.continuous.comp (llpath1_continuous_stoppedTime _ _)
      have h2 : Continuous fun t : ℝ≥0 ↦ u p.1 (p.2 (stoppedTime (U N) t p.2)) :=
        (huc p.1).comp h1
      exact (h2.sub continuous_const).abs
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image
      hct.continuousOn
    exact ne_top_of_le_ne_top (b := ENNReal.ofReal b) ENNReal.ofReal_ne_top
      (iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (hb ⟨t, ht, rfl⟩))
  refine ⟨?_, fun p ↦ a N * (pathMaxIncrement (U N) (u p.1) T p.2).toReal,
    hMm.ennreal_toReal.const_mul _, ?_, ?_⟩
  · have h4 : (fun p ↦ ENNReal.ofReal (A N (s * τ N).toNNReal p ^ 4)) ≤ᵐ[μ N] fun p ↦
        ENNReal.ofReal (a N ^ 8) * pathDissipation (U N) (M N).nu (G N p.1) T p.2 ^
          ((8 : ℝ) / 2) := by
      filter_upwards [llpath2_ae_finite (M N) (hM N) hc hd (hγ N) (m N) ξ hξ (hG N) (hGae N)]
        with p hp
      have e : A N (s * τ N).toNNReal p ^ 4 = a N ^ 8 *
          (pathDissipation (U N) (M N).nu (G N p.1) (s * τ N).toNNReal p.2).toReal ^ 4 := by
        simp only [hA, llpath2_A, U]
        ring
      rw [e, ENNReal.ofReal_mul (pow_nonneg (ha0 N) 8),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hp _).ne,
        show (8 : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      exact mul_le_mul_right (pow_le_pow_left₀ zero_le
        (lllaw1_pathDissipation_mono _ _ _ hst _) 4) _
    refine (lintegral_mono_ae h4).trans (le_trans ?_ hCC)
    have hm : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
        ENNReal.ofReal (a N ^ 8) * pathDissipation (U N) (M N).nu (G N p.1) T p.2 ^
          ((8 : ℝ) / 2) :=
      ((Paths.measurable_pathDissipation (cube_isDomain (0 : Vec d) (m N)).1 (M N).nu
        (hG N) T).pow_const _).const_mul _
    rw [← Laws.lljoint_lagExpect_eq (M N) (hM N) hc hd (hγ N) (m N)
      (G := fun ω w ↦ ENNReal.ofReal (a N ^ 8) *
        pathDissipation (U N) (M N).nu (G N ω) T w ^ ((8 : ℝ) / 2)) hm]
    rw [← llpath2_lagExpect_grad (M N) (hM N) hc hd (hγ N) (m N) ξ hξ (hG N) (hGae N)
      (fun _ _ A ↦ ENNReal.ofReal (a N ^ 8) * A T ^ ((8 : ℝ) / 2)), ← hpow]
    exact hDis
  · have e (p : (ℤ → ShellField d) × ContinuousPath (Vec d)) :
        ENNReal.ofReal ((a N * (pathMaxIncrement (U N) (u p.1) T p.2).toReal) ^ 8) =
          ENNReal.ofReal (a N ^ 8) * pathMaxIncrement (U N) (u p.1) T p.2 ^ (8 : ℝ) := by
      rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (ha0 N) 8),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hMtop p),
        show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    simp_rw [e]
    have hm : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
        ENNReal.ofReal (a N ^ 8) * pathMaxIncrement (U N) (u p.1) T p.2 ^ (8 : ℝ) :=
      (hMm.pow_const _).const_mul _
    rw [← Laws.lljoint_lagExpect_eq (M N) (hM N) hc hd (hγ N) (m N)
      (G := fun ω w ↦ ENNReal.ofReal (a N ^ 8) * pathMaxIncrement (U N) (u ω) T w ^ (8 : ℝ)) hm,
      ← hpow]
    exact hMax.trans hCC
  · refine Eventually.of_forall fun p t ht ↦ ?_
    change |a N * pathIncrement (U N) (u p.1) t p.2| ≤ _
    rw [abs_mul, abs_of_nonneg (ha0 N)]
    refine mul_le_mul_of_nonneg_left ?_ (ha0 N)
    refine (ENNReal.ofReal_le_iff_le_toReal (hMtop p)).1 ?_
    exact le_iSup₂ (f := fun r _ ↦ ENNReal.ofReal |pathIncrement (U N) (u p.1) r p.2|) t
      ⟨zero_le, ht.trans hst⟩

/-- The modulus of `Ã` on the partitions of `[0, s]` is small in probability (`lllaw2_tight`). -/
theorem llpath2_modulus_input (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ)
    (G : ℕ → (ℤ → ShellField d) → Vec d → Vec d)
    (hG : ∀ N, Measurable fun q : (ℤ → ShellField d) × Vec d ↦ G N q.1 q.2)
    (hGae : ∀ N ω, haveI : NeZero d := ⟨by omega⟩
      ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m N)),
        G N ω x = solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
          (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω
            (cube_isDomain 0 (m N)).2.1) ξ 0 x) :
    let μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) := fun N ↦
      Laws.lljoint_law (M N) hd (hγ N) (m N)
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let a : ℕ → ℝ := fun N ↦ (3 : ℝ) ^ (-n N)
    ∀ s ∈ Set.Icc (0 : ℝ) t₀, ∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η →
      ∀ᶠ k in atTop, ∀ᶠ N in atTop,
        μ N {p | δ < llqv_modulus (fun t ↦ llpath2_A (M N) (m N) (G N) (a N) t p)
          (s * τ N).toNNReal k} ≤ η := by
  intro μ τ a
  classical
  have : NeZero d := ⟨by omega⟩
  have hc := hcstar.1
  have hτ0 (N : ℕ) : 0 ≤ τ N := lllaw1_diffusiveTime_nonneg _ _
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦
    Laws.lljoint_isProbabilityMeasure _ (hM N) hc hd (hγ N) _
  have ha0 (N : ℕ) : 0 ≤ a N := (zpow_pos (by norm_num) _).le
  set U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N) with hU
  have ha2 (N : ℕ) : a N ^ 2 = (3 : ℝ) ^ (-(2 * n N)) := llpath2_scale_sq (n N)
  set A : ℕ → ℝ≥0 → (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ := fun N ↦
    llpath2_A (M N) (m N) (G N) (a N) with hA
  have hAm (N : ℕ) (t : ℝ≥0) : Measurable (A N t) := llpath2_measurable_A _ _ (hG N) _ _
  intro s hs δ hδ η hη
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr0
  obtain ⟨δ₀, hδ₀, h⟩ := lllaw2_tight d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam
    hlam hlim t₀ δ hδ r hr0
  have hk : ∀ᶠ k : ℕ in atTop, t₀ / ((k : ℝ) + 1) ≤ δ₀ := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t₀
    simp only [mul_one_div, mul_zero] at h
    exact h.eventually (ge_mem_nhds hδ₀)
  filter_upwards [hk] with k hk
  filter_upwards [h] with N hN
  have hSm : MeasurableSet {p | δ < llqv_modulus (fun t ↦ A N t p) (s * τ N).toNNReal k} :=
    measurableSet_lt measurable_const (Finset.measurable_range_sup''
      (f := fun i p ↦ |A N (llqv_pt (s * τ N).toNNReal k (i + 1)) p -
        A N (llqv_pt (s * τ N).toNNReal k i) p|)
      fun _ _ ↦ continuous_abs.measurable.comp ((hAm N _).sub (hAm N _)))
  rw [← llpath2_lagExpect_indicator (M N) (hM N) hc hd (hγ N) (m N) hSm]
  refine le_trans ?_ hr.le
  rw [← ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ (hN ξ hξ)
  rw [llpath2_lagExpect_grad (M N) (hM N) hc hd (hγ N) (m N) ξ hξ (hG N) (hGae N)
    (fun _ _ D ↦ if ∃ s ∈ Set.Icc (0 : ℝ) t₀, ∃ s' ∈ Set.Icc (0 : ℝ) t₀, |s - s'| ≤ δ₀ ∧
      δ < |(3 : ℝ) ^ (-(2 * n N)) * (D (s * diffusiveTime (M N) (n N)).toNNReal).toReal -
        (3 : ℝ) ^ (-(2 * n N)) * (D (s' * diffusiveTime (M N) (n N)).toNNReal).toReal|
      then 1 else 0)]
  refine llpath2_lagExpect_mono_ae (M N) hd (hγ N) (m N) (Eventually.of_forall fun ω ↦
    Eventually.of_forall fun x ↦ Eventually.of_forall fun w ↦ ?_)
  by_cases hp : (ω, w) ∈ {p | δ < llqv_modulus (fun t ↦ A N t p) (s * τ N).toNNReal k}
  swap
  · rw [Set.indicator_of_notMem hp]
    exact zero_le
  rw [Set.indicator_of_mem hp]
  obtain ⟨i, hi, hlt⟩ := (Finset.lt_sup'_iff _).1 (show δ < _ from hp)
  have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h1 := llpath2_point (hτ0 N) hs k (i + 1) (by omega)
  have h2 := llpath2_point (hτ0 N) hs k i (by omega)
  have hex : ∃ s ∈ Set.Icc (0 : ℝ) t₀, ∃ s' ∈ Set.Icc (0 : ℝ) t₀, |s - s'| ≤ δ₀ ∧
      δ < |(3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (G N ω)
          (s * diffusiveTime (M N) (n N)).toNNReal w).toReal -
        (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (G N ω)
          (s' * diffusiveTime (M N) (n N)).toNNReal w).toReal| := by
    refine ⟨_, h1.2, _, h2.2, ?_, ?_⟩
    · have e : (llqv_pt s.toNNReal k (i + 1) : ℝ) - llqv_pt s.toNNReal k i =
          s / (k + 1) := by
        simp [llqv_pt, Real.coe_toNNReal s hs.1]
        ring
      rw [e, abs_of_nonneg (div_nonneg hs.1 (by positivity))]
      exact (div_le_div_of_nonneg_right hs.2 (by positivity)).trans hk
    · change δ < |(3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (G N ω)
          ((llqv_pt s.toNNReal k (i + 1) : ℝ) * τ N).toNNReal w).toReal -
        (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (G N ω)
          ((llqv_pt s.toNNReal k i : ℝ) * τ N).toNNReal w).toReal|
      rw [h1.1, h2.1, ← ha2]
      exact hlt
  exact (ite_eq_left hex).ge

/-- The first affine limit at the points of the partitions of `[0, s]`. -/
theorem llpath2_affine_input (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (V : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d) (hVm : ∀ N, Measurable (V N))
    (hVae : haveI : NeZero d := ⟨by omega⟩
      ∀ᶠ N in atTop, (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
          matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) (cellOf (n N) (p.2 0))) (n N)) p.1) ξ)
        =ᵐ[Laws.lljoint_law (M N) hd (hγ N) (m N)] V N) :
    let μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) := fun N ↦
      Laws.lljoint_law (M N) hd (hγ N) (m N)
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let a : ℕ → ℝ := fun N ↦ (3 : ℝ) ^ (-n N)
    ∀ s ∈ Set.Icc (0 : ℝ) t₀, ∀ δ : ℝ, 0 < δ → ∀ k : ℕ,
      Tendsto (fun N ↦ μ N {p | ∃ i ∈ range (k + 2),
        δ < |llpath2_X (M N) (m N) ξ (a N) (llqv_pt (s * τ N).toNNReal k i) p -
          llpath2_proj ht₀.le (V N p, llpath2_window (M N) (m N) (n N) t₀ p.2)
            (llqv_pt s.toNNReal k i)|}) atTop (𝓝 0) := by
  intro μ τ a
  have : NeZero d := ⟨by omega⟩
  have hc := hcstar.1
  have hτ0 (N : ℕ) : 0 ≤ τ N := lllaw1_diffusiveTime_nonneg _ _
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦
    Laws.lljoint_isProbabilityMeasure _ (hM N) hc hd (hγ N) _
  have ha0 (N : ℕ) : 0 ≤ a N := (zpow_pos (by norm_num) _).le
  set U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N) with hU
  have ht0 := ht₀.le
  set X : ℕ → ℝ≥0 → (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ := fun N ↦
    llpath2_X (M N) (m N) ξ (a N) with hX
  have hXm (N : ℕ) (t : ℝ≥0) : Measurable (X N t) := llpath2_measurable_X _ _ _ _ _
  set B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
    cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)) ω with hB
  set Xh : ℕ → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun N ↦
    llpath2_window (M N) (m N) (n N) t₀ with hXh
  set Z : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) :=
    fun N p ↦ (V N p, Xh N p.2) with hZ
  have hZm (N : ℕ) : Measurable (Z N) :=
    (hVm N).prodMk ((llpath2_measurable_window _ _ _ _).comp measurable_snd)
  intro s hs δ hδ k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (llpath1_tendsto_affine d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlim ξ hξ
      t₀ ht₀ δ hδ) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hVae] with N hN
  have hproj : Measurable fun p ↦ fun i : ℕ ↦
      llpath2_proj ht0 (Z N p) (llqv_pt s.toNNReal k i) := by
    refine Measurable.of_eval fun i ↦ ?_
    have h : Continuous fun z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) ↦
        llpath2_proj ht0 z (llqv_pt s.toNNReal k i) := by
      have he : Continuous fun z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) ↦
          z.2 (Set.projIcc 0 t₀ ht0 (llqv_pt s.toNNReal k i)) :=
        (continuous_eval_const _).comp continuous_snd
      unfold llpath2_proj vecDot
      exact continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp he)
    exact h.measurable.comp (hZm N)
  have hSm : MeasurableSet {p | ∃ i ∈ range (k + 2),
      δ < |X N (llqv_pt (s * τ N).toNNReal k i) p -
        llpath2_proj ht0 (Z N p) (llqv_pt s.toNNReal k i)|} := by
    have e : {p | ∃ i ∈ range (k + 2), δ < |X N (llqv_pt (s * τ N).toNNReal k i) p -
          llpath2_proj ht0 (Z N p) (llqv_pt s.toNNReal k i)|} =
        ⋃ i ∈ range (k + 2), {p | δ < |X N (llqv_pt (s * τ N).toNNReal k i) p -
          llpath2_proj ht0 (Z N p) (llqv_pt s.toNNReal k i)|} := by
      ext p; simp
    rw [e]
    exact Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hXm N _).sub ((measurable_pi_apply i).comp hproj)))
  rw [← llpath2_lagExpect_indicator (M N) (hM N) hc hd (hγ N) (m N) hSm]
  refine Laws.lljoint_lagExpect_le_of_ae (M N) (hM N) hc hd (hγ N) (m N) ?_
  filter_upwards [hN] with p hp
  by_cases hq : (p.1, p.2) ∈ {p | ∃ i ∈ range (k + 2),
      δ < |X N (llqv_pt (s * τ N).toNNReal k i) p -
        llpath2_proj ht0 (Z N p) (llqv_pt s.toNNReal k i)|}
  swap
  · rw [Set.indicator_of_notMem hq]
    exact zero_le
  rw [Set.indicator_of_mem hq]
  obtain ⟨i, hi, hlt⟩ := hq
  have h := llpath2_point (hτ0 N) hs k i (Nat.lt_succ_iff.1 (mem_range.1 hi))
  have e : llpath2_proj ht0 (Z N p) (llqv_pt s.toNNReal k i) =
      vecDot (matVecMul (B N p.1 p.2) ξ) (a N • (p.2 (stoppedTime (U N)
        (llqv_pt (s * τ N).toNNReal k i) p.2) - p.2 0)) := by
    unfold llpath2_proj
    rw [Set.projIcc_of_mem ht0 h.2]
    change vecDot (V N p) (Xh N p.2 ⟨_, h.2⟩) = _
    rw [llpath2_window_apply, h.1, ← hp]
  have hb : ENNReal.ofReal δ < ⨆ r ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
      |(3 : ℝ) ^ (-n N) * pathIncrement (U N) (continuousSolution (M N) (m N) ξ p.1)
          (r * τ N).toNNReal p.2 -
        vecDot (matVecMul (B N p.1 p.2) ξ) ((3 : ℝ) ^ (-n N) •
          (p.2 (stoppedTime (U N) (r * τ N).toNNReal p.2) - p.2 0))| := by
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun r _ ↦ ENNReal.ofReal
      |(3 : ℝ) ^ (-n N) * pathIncrement (U N) (continuousSolution (M N) (m N) ξ p.1)
          (r * τ N).toNNReal p.2 -
        vecDot (matVecMul (B N p.1 p.2) ξ) ((3 : ℝ) ^ (-n N) •
          (p.2 (stoppedTime (U N) (r * τ N).toNNReal p.2) - p.2 0))|) _ h.2)
    rw [h.1]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).2 ?_
    rw [e] at hlt
    exact hlt
  exact (ite_eq_left hb).ge

end LagrangianIntermittency.PathLaw
