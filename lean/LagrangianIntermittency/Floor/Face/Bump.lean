module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi

/-! # One-dimensional smooth bumps for the face formula (`sections/06-floor.tex:29-31`)

`lifaceBump a b δ` is a smooth function with values in `[0, 1]`, equal to `1` on `[a, b]`, zero off
`[a - δ, b + δ]`, whose derivative is `lifaceDens (a - δ) δ - lifaceDens b δ` for the probability
densities `lifaceDens c δ` supported in `[c, c + δ]`. Products of these test the weak derivative on
a cube. -/

public section

open MeasureTheory Set Filter Topology

namespace LagrangianIntermittency

/-- The smooth step `s ↦ T((s - c)/δ)` from `0` (for `s ≤ c`) to `1` (for `s ≥ c + δ`). -/
@[expose] noncomputable def lifaceStep (c δ s : ℝ) : ℝ := Real.smoothTransition ((s - c) / δ)

/-- The derivative of `lifaceStep c δ`, a probability density supported in `[c, c + δ]`. -/
@[expose] noncomputable def lifaceDens (c δ s : ℝ) : ℝ := deriv Real.smoothTransition ((s - c) / δ) / δ

/-- The bump: `1` on `[a, b]`, rising on `[a - δ, a]`, falling on `[b, b + δ]`. -/
@[expose] noncomputable def lifaceBump (a b δ s : ℝ) : ℝ := lifaceStep (a - δ) δ s - lifaceStep b δ s

variable {c δ : ℝ}

private theorem liface_T_contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem lifaceStep_hasDerivAt (s : ℝ) :
    HasDerivAt (lifaceStep c δ) (lifaceDens c δ s) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - c) / δ) (1 / δ) s :=
    ((hasDerivAt_id s).sub_const c).div_const δ
  have h2 := (liface_T_contDiff.differentiable (by simp) ((s - c) / δ)).hasDerivAt.comp s h1
  refine h2.congr_deriv ?_
  rw [lifaceDens, one_div]
  ring

theorem lifaceStep_contDiff : ContDiff ℝ (⊤ : ℕ∞) (lifaceStep c δ) :=
  liface_T_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)

theorem lifaceStep_of_le (hδ : 0 < δ) {s : ℝ} (h : s ≤ c) : lifaceStep c δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

theorem lifaceStep_of_ge (hδ : 0 < δ) {s : ℝ} (h : c + δ ≤ s) : lifaceStep c δ s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div₀ hδ).2 (by linarith))

theorem lifaceStep_mono (hδ : 0 < δ) : Monotone (lifaceStep c δ) := fun _ _ hst ↦
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)

theorem lifaceStep_nonneg (c δ s : ℝ) : 0 ≤ lifaceStep c δ s := Real.smoothTransition.nonneg _

theorem lifaceStep_le_one (c δ s : ℝ) : lifaceStep c δ s ≤ 1 := Real.smoothTransition.le_one _

theorem lifaceDens_nonneg (hδ : 0 < δ) (s : ℝ) : 0 ≤ lifaceDens c δ s := by
  rw [← (lifaceStep_hasDerivAt s).deriv]
  exact (lifaceStep_mono hδ).deriv_nonneg

theorem lifaceDens_of_notMem (hδ : 0 < δ) {s : ℝ} (h : s ∉ Icc c (c + δ)) : lifaceDens c δ s = 0 := by
  rw [← (lifaceStep_hasDerivAt s).deriv]
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · have : lifaceStep c δ =ᶠ[𝓝 s] fun _ ↦ 0 :=
      (eventually_lt_nhds h).mono fun t ht ↦ lifaceStep_of_le hδ ht.le
    rw [this.deriv_eq, deriv_const]
  · have : lifaceStep c δ =ᶠ[𝓝 s] fun _ ↦ 1 :=
      (eventually_gt_nhds h).mono fun t ht ↦ lifaceStep_of_ge hδ ht.le
    rw [this.deriv_eq, deriv_const]

theorem continuous_lifaceDens : Continuous (lifaceDens c δ) := by
  have : Continuous (deriv Real.smoothTransition) := liface_T_contDiff.continuous_deriv (by simp)
  exact (this.comp ((continuous_id.sub continuous_const).div_const δ)).div_const δ

theorem integrable_lifaceDens (hδ : 0 < δ) : Integrable (lifaceDens c δ) :=
  continuous_lifaceDens.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ hs ↦ lifaceDens_of_notMem hδ hs)

theorem integral_lifaceDens (hδ : 0 < δ) : ∫ s, lifaceDens c δ s = 1 := by
  have := integral_of_hasDerivAt_of_tendsto (lifaceStep_hasDerivAt (c := c))
    (integrable_lifaceDens hδ) (m := 0) (n := 1)
    (tendsto_const_nhds.congr' ((eventually_le_atBot c).mono fun s hs ↦
      (lifaceStep_of_le hδ hs).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (c + δ)).mono fun s hs ↦
      (lifaceStep_of_ge hδ hs).symm))
  simpa using this

variable {a b : ℝ}

theorem lifaceBump_nonneg (hδ : 0 < δ) (hab : a ≤ b) (s : ℝ) : 0 ≤ lifaceBump a b δ s := by
  refine sub_nonneg.2 (Real.smoothTransition.monotone ?_)
  rw [div_le_div_iff_of_pos_right hδ]
  linarith

theorem lifaceBump_le_one (s : ℝ) : lifaceBump a b δ s ≤ 1 := by
  linarith only [lifaceStep_le_one (a - δ) δ s, lifaceStep_nonneg b δ s, show lifaceBump a b δ s =
    lifaceStep (a - δ) δ s - lifaceStep b δ s from rfl]

theorem lifaceBump_of_mem (hδ : 0 < δ) {s : ℝ} (h1 : a ≤ s) (h2 : s ≤ b) :
    lifaceBump a b δ s = 1 := by
  rw [lifaceBump, lifaceStep_of_ge hδ (by linarith), lifaceStep_of_le hδ h2, sub_zero]

theorem lifaceBump_of_notMem (hδ : 0 < δ) (hab : a ≤ b) {s : ℝ} (h : s ∉ Icc (a - δ) (b + δ)) :
    lifaceBump a b δ s = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · rw [lifaceBump, lifaceStep_of_le hδ h.le, lifaceStep_of_le hδ (by linarith), sub_zero]
  · rw [lifaceBump, lifaceStep_of_ge hδ (by linarith), lifaceStep_of_ge hδ h.le, sub_self]

theorem lifaceBump_hasDerivAt (s : ℝ) :
    HasDerivAt (lifaceBump a b δ) (lifaceDens (a - δ) δ s - lifaceDens b δ s) s :=
  (lifaceStep_hasDerivAt (c := a - δ) (δ := δ) s).sub (lifaceStep_hasDerivAt s)

theorem lifaceBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (lifaceBump a b δ) :=
  lifaceStep_contDiff.sub lifaceStep_contDiff

theorem integral_lifaceBump_le (hδ : 0 < δ) (hab : a ≤ b) :
    ∫ s, lifaceBump a b δ s ≤ b - a + 2 * δ := by
  have hle : ∀ s, lifaceBump a b δ s ≤ (Icc (a - δ) (b + δ)).indicator (fun _ ↦ (1 : ℝ)) s := by
    intro s
    by_cases hs : s ∈ Icc (a - δ) (b + δ)
    · simpa [hs] using lifaceBump_le_one s
    · simp [hs, lifaceBump_of_notMem hδ hab hs]
  calc ∫ s, lifaceBump a b δ s ≤ ∫ s, (Icc (a - δ) (b + δ)).indicator (fun _ ↦ (1 : ℝ)) s :=
        integral_mono_of_nonneg (Eventually.of_forall (lifaceBump_nonneg hδ hab))
          ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
          (Eventually.of_forall hle)
    _ = b - a + 2 * δ := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const]
        simp only [Real.volume_real_Icc, smul_eq_mul, mul_one]
        rw [max_eq_left (by linarith)]
        ring

end LagrangianIntermittency
