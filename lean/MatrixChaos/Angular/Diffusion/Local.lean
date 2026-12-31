module

public import MatrixChaos.Frozen.Defs.angularGenerator
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Probability.Process.LocalProperty
import MatrixChaos.Angular.Diffusion.Cutoff
import MatrixChaos.Angular.Diffusion.Exit
import MatrixChaos.Angular.Diffusion.Stopped
import MatrixChaos.Angular.Dynkin.Continuity
import MatrixChaos.Angular.Dynkin.Martingale
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Sde.Basic
import MatrixChaos.Frozen.ae_transpose_mulVec_ne_zero_brownianSL

/-! # The local martingale clause of the diffusion `η = 𝐅ᵗξ`

Localization at the exit times of the annuli `{1/N < |y|² < N}`: on each annulus `g` agrees with
a `C²` function of compact support, for which Dynkin's martingale
(`martingale_angularDynkin`) is a bounded continuous martingale, and optional stopping
(`martingale_stoppedProcess_of_continuous`) gives the stopped martingale.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The column process `η_t = (Y_t)ᵗ ξ` of a continuous version is adapted to the augmented
filtration. -/
private theorem measurable_diffusion_adapted (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (ξ : Fin d → ℝ) (t : ℝ≥0) :
    Measurable[augmentedFiltration P G hG.measurable t] fun ω => (Y t ω)ᵀ *ᵥ ξ := by
  have hact : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => Xᵀ *ᵥ ξ) :=
    continuous_id.matrix_transpose.matrix_mulVec continuous_const
  exact hact.measurable.comp (measurable_of_stronglyMeasurable_matrix
    (stronglyMeasurable_augmentedFiltration_of_ae_eq hG.measurable (hY.1 t)
      (measurable_brownianSL_augmentedFiltration hG t) (hY.2.2 t)))

private theorem angularGenerator_congr {g h : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (e : h =ᶠ[𝓝 y] g) : angularGenerator h y = angularGenerator g y := by
  have e1 : fderiv ℝ h =ᶠ[𝓝 y] fderiv ℝ g := e.fderiv
  simp only [angularGenerator, e1.fderiv_eq]

omit [IsProbabilityMeasure P] in
/-- Multiplying a martingale by the indicator of an event of the initial σ-algebra. -/
private theorem martingale_indicator_zero {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) {E : Set Ω} (hE : MeasurableSet[ℱ 0] E) :
    Martingale (fun i => E.indicator (M i)) ℱ P := by
  refine ⟨fun i => (hM.1 i).indicator (ℱ.mono (zero_le) E hE), fun i j hij => ?_⟩
  refine (condExp_indicator (hM.integrable j) (ℱ.mono (zero_le) E hE)).trans ?_
  filter_upwards [hM.2 i j hij] with ω h
  simp [Set.indicator, h]

/-- Constants of the annuli: `N n = n + K` exceeds both `|ξ|²` and `|ξ|⁻²`. -/
private noncomputable def diffusionLevel (ξ : Fin d → ℝ) (n : ℕ) : ℝ :=
  n + ⌈ξ ⬝ᵥ ξ⌉₊ + ⌈1 / (ξ ⬝ᵥ ξ)⌉₊ + 1

private theorem diffusionLevel_pos (ξ : Fin d → ℝ) (n : ℕ) : 1 ≤ diffusionLevel ξ n := by
  unfold diffusionLevel
  have : (0 : ℝ) ≤ n + ⌈ξ ⬝ᵥ ξ⌉₊ + ⌈1 / (ξ ⬝ᵥ ξ)⌉₊ := by positivity
  linarith

/-- The set the exit time of the `n`-th annulus waits for. -/
private def diffusionOut (ξ : Fin d → ℝ) (n : ℕ) : Set (Fin d → ℝ) :=
  {y | y ⬝ᵥ y ≤ 1 / diffusionLevel ξ n} ∪ {y | diffusionLevel ξ n ≤ y ⬝ᵥ y}

private theorem isClosed_diffusionOut (ξ : Fin d → ℝ) (n : ℕ) : IsClosed (diffusionOut ξ n) := by
  have hrc : Continuous fun y : Fin d → ℝ => y ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  exact (isClosed_le hrc continuous_const).union (isClosed_le continuous_const hrc)

private theorem diffusionOut_anti (ξ : Fin d → ℝ) (n : ℕ) :
    diffusionOut ξ (n + 1) ⊆ diffusionOut ξ n := by
  have h1 : diffusionLevel ξ n ≤ diffusionLevel ξ (n + 1) := by
    unfold diffusionLevel; push_cast; linarith
  have h0 := diffusionLevel_pos ξ n
  rintro y (hy | hy)
  · exact Or.inl (hy.trans (one_div_le_one_div_of_le (by linarith) h1))
  · exact Or.inr (h1.trans hy)

private theorem dotProduct_self_pos_of_ne {y : Fin d → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ y :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
    (Ne.symm (mt dotProduct_self_eq_zero.1 hy))

private theorem diffusionLevel_bounds {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) (n : ℕ) :
    ξ ⬝ᵥ ξ < diffusionLevel ξ n ∧ 1 / diffusionLevel ξ n < ξ ⬝ᵥ ξ := by
  have hρ := dotProduct_self_pos_of_ne hξ
  have h1 := Nat.le_ceil (ξ ⬝ᵥ ξ)
  have h2 := Nat.le_ceil (1 / (ξ ⬝ᵥ ξ))
  have hN : (0 : ℝ) < diffusionLevel ξ n := lt_of_lt_of_le one_pos (diffusionLevel_pos ξ n)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : ξ ⬝ᵥ ξ < diffusionLevel ξ n := by
    unfold diffusionLevel
    have : (0 : ℝ) ≤ ⌈1 / (ξ ⬝ᵥ ξ)⌉₊ := Nat.cast_nonneg _
    linarith
  refine ⟨h3, ?_⟩
  rw [div_lt_iff₀ hN]
  have h4 : 1 / (ξ ⬝ᵥ ξ) < diffusionLevel ξ n := by
    unfold diffusionLevel
    have : (0 : ℝ) ≤ ⌈ξ ⬝ᵥ ξ⌉₊ := Nat.cast_nonneg _
    linarith
  rw [div_lt_iff₀ hρ] at h4
  linarith

omit [MeasurableSpace Ω] in
/-- Up to the exit time of the `n`-th annulus, the path stays in the closed annulus
`1/N ≤ |y|² ≤ N`. -/
private theorem diffusion_mem_annulus {η : ℝ≥0 → Ω → Fin d → ℝ} (ξ : Fin d → ℝ) (n : ℕ) {ω : Ω}
    (hc : Continuous fun t => η t ω) {r : ℝ≥0}
    (hE : (⊥ : WithTop ℝ≥0) < hitTime η (diffusionOut ξ n) ω)
    (hr : (r : WithTop ℝ≥0) ≤ hitTime η (diffusionOut ξ n) ω) :
    1 / diffusionLevel ξ n ≤ η r ω ⬝ᵥ η r ω ∧ η r ω ⬝ᵥ η r ω ≤ diffusionLevel ξ n := by
  have hrc : Continuous fun y : Fin d → ℝ => y ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  let K : Set (Fin d → ℝ) := {y | 1 / diffusionLevel ξ n ≤ y ⬝ᵥ y} ∩ {y | y ⬝ᵥ y ≤ diffusionLevel ξ n}
  have hKc : IsClosed {t : ℝ≥0 | η t ω ∈ K} :=
    ((isClosed_le continuous_const hrc).inter (isClosed_le hrc continuous_const)).preimage hc
  have h1 (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < hitTime η (diffusionOut ξ n) ω) : η t ω ∈ K := by
    have := notMem_of_lt_hitTime (isClosed_diffusionOut ξ n) hc ht
    simp only [diffusionOut, mem_union, mem_ofPred_eq, not_or, not_le] at this
    exact ⟨this.1.le, this.2.le⟩
  suffices h : η r ω ∈ K from h
  rcases hr.lt_or_eq with hlt | heq
  · exact h1 r hlt
  · have hr0 : 0 < r := by
      have : ((0 : ℝ≥0) : WithTop ℝ≥0) < r := heq ▸ hE
      exact_mod_cast this
    have hsub : Iio r ⊆ {t : ℝ≥0 | η t ω ∈ K} := fun t ht => h1 t (heq ▸ WithTop.coe_lt_coe.2 ht)
    have hcl : r ∈ closure (Iio r) := by
      rw [closure_Iio' (a := r) ⟨(0 : ℝ≥0), hr0⟩]
      exact le_rfl
    exact hKc.closure_subset_iff.2 hsub hcl

omit [MeasurableSpace Ω] in
/-- Almost surely the exit times of the annuli tend to infinity. -/
private theorem diffusion_tendsto_hitTime {η : ℝ≥0 → Ω → Fin d → ℝ} (ξ : Fin d → ℝ) {ω : Ω}
    (hc : Continuous fun t => η t ω) (hne : ∀ t, η t ω ≠ 0) :
    Tendsto (fun n => hitTime η (diffusionOut ξ n) ω) atTop (𝓝 ⊤) := by
  have hrc : Continuous fun y : Fin d → ℝ => y ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  refine tendsto_hitTime_top (isClosed_diffusionOut ξ) hc fun T => ?_
  have hcomp : IsCompact (Iic T) := by
    have : Iic T = Icc 0 T := by ext; simp
    rw [this]
    exact isCompact_Icc
  have hφ : Continuous fun t => η t ω ⬝ᵥ η t ω := hrc.comp hc
  obtain ⟨t1, -, hmin⟩ := hcomp.exists_isMinOn ⟨T, le_rfl⟩ hφ.continuousOn
  obtain ⟨t2, -, hmax⟩ := hcomp.exists_isMaxOn ⟨T, le_rfl⟩ hφ.continuousOn
  have hpos := dotProduct_self_pos_of_ne (hne t1)
  have hev : ∀ᶠ n : ℕ in atTop, 1 / (η t1 ω ⬝ᵥ η t1 ω) < n ∧ η t2 ω ⬝ᵥ η t2 ω < n :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop _)
  filter_upwards [hev] with n hn t ht
  have hN : (n : ℝ) ≤ diffusionLevel ξ n := by
    unfold diffusionLevel
    have : (0 : ℝ) ≤ ⌈ξ ⬝ᵥ ξ⌉₊ + ⌈1 / (ξ ⬝ᵥ ξ)⌉₊ := by positivity
    linarith
  have h1 := hmin (show t ∈ Iic T from ht)
  have h2 := hmax (show t ∈ Iic T from ht)
  simp only [mem_ofPred_eq] at h1 h2
  simp only [diffusionOut, mem_union, mem_ofPred_eq, not_or, not_le]
  refine ⟨?_, ?_⟩
  · have hNpos : 0 < diffusionLevel ξ n := lt_of_lt_of_le one_pos (diffusionLevel_pos ξ n)
    rw [div_lt_iff₀ hNpos]
    have h3 : 1 < (η t1 ω ⬝ᵥ η t1 ω) * n := by
      have := hn.1
      rw [div_lt_iff₀ hpos] at this
      linarith
    nlinarith [hmin (show t ∈ Iic T from ht), mul_le_mul_of_nonneg_right h1 hNpos.le,
      mul_le_mul_of_nonneg_left hN hpos.le]
  · linarith [hn.2]

/-- The stopped, localized process is a martingale. -/
private theorem martingale_stopped_diffusion (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {g : (Fin d → ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g {y | y ≠ 0})
    (n : ℕ) :
    Martingale (stoppedProcess (fun i => {ω | ⊥ < hitTime (fun t ω => (Y t ω)ᵀ *ᵥ ξ)
        (diffusionOut ξ n) ω}.indicator (fun ω => g ((Y i ω)ᵀ *ᵥ ξ) - g ξ -
          ∫ s in (0 : ℝ)..i, angularGenerator g ((Y s.toNNReal ω)ᵀ *ᵥ ξ)))
      (hitTime (fun t ω => (Y t ω)ᵀ *ᵥ ξ) (diffusionOut ξ n)))
      (augmentedFiltration P G hG.measurable) P := by
  let ℱ := augmentedFiltration P G hG.measurable
  let η : ℝ≥0 → Ω → Fin d → ℝ := fun t ω => (Y t ω)ᵀ *ᵥ ξ
  have hact : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => Xᵀ *ᵥ ξ) :=
    continuous_id.matrix_transpose.matrix_mulVec continuous_const
  have hηc (ω : Ω) : Continuous fun t => η t ω := hact.comp (hY.2.1 ω)
  have hηm : ∀ t, Measurable[ℱ t] (η t) := measurable_diffusion_adapted hG hY ξ
  let N := diffusionLevel ξ n
  have hN : 1 ≤ N := diffusionLevel_pos ξ n
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  obtain ⟨gn, hgd, hgc, hge⟩ := exists_contDiff_cutoff (d := d) (a := 1 / N) (b := N)
    (by positivity) hN0 hg
  let τ := hitTime η (diffusionOut ξ n)
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_hitTime (isClosed_diffusionOut ξ n) hηc hηm
  let M : ℝ≥0 → Ω → ℝ := fun t ω => gn (η t ω) - gn ξ -
    ∫ s in (0 : ℝ)..t, angularGenerator gn (η s.toNNReal ω)
  have hM : Martingale M ℱ P := martingale_angularDynkin hd hG hY ξ hgd hgc
  obtain ⟨hLc, hLk⟩ := continuous_hasCompactSupport_angularGenerator hgd hgc
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous hgc hgd.continuous
  obtain ⟨L, hL⟩ := HasCompactSupport.exists_bound_of_continuous hLk hLc
  have hMc (ω : Ω) : Continuous fun t => M t ω := by
    have hf : Continuous fun x : ℝ => angularGenerator gn (η x.toNNReal ω) :=
      hLc.comp ((hηc ω).comp continuous_real_toNNReal)
    have hprim : Continuous fun b : ℝ => ∫ s in (0 : ℝ)..b, angularGenerator gn (η s.toNNReal ω) :=
      intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
    exact ((hgd.continuous.comp (hηc ω)).sub continuous_const).sub
      (hprim.comp NNReal.continuous_coe)
  have hMb (T : ℝ≥0) : ∃ B : ℝ, ∀ t ≤ T, ∀ ω, |M t ω| ≤ B := by
    refine ⟨C + C + T * L, fun t ht ω => ?_⟩
    have h1 : |∫ s in (0 : ℝ)..t, angularGenerator gn (η s.toNNReal ω)| ≤ t * L := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun s => angularGenerator gn (η s.toNNReal ω)) (C := L) fun s _ => hL _
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] using this
    have h2 : (t : ℝ) * L ≤ T * L := by
      have : 0 ≤ L := (norm_nonneg _).trans (hL 0)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) this
    have h3 := hC (η t ω)
    have h4 := hC ξ
    simp only [Real.norm_eq_abs] at h3 h4
    have h5 := abs_sub (gn (η t ω) - gn ξ) (∫ s in (0 : ℝ)..t, angularGenerator gn (η s.toNNReal ω))
    have h6 := abs_sub (gn (η t ω)) (gn ξ)
    change |gn (η t ω) - gn ξ - ∫ s in (0 : ℝ)..t, angularGenerator gn (η s.toNNReal ω)| ≤ _
    linarith
  let E : Set Ω := {ω | ⊥ < τ ω}
  have hE0 : MeasurableSet[ℱ 0] E := by
    have e : E = {ω | τ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_compl_iff, not_le]
      exact Iff.rfl
    rw [e]
    exact (hτ 0).compl
  have hM' := martingale_indicator_zero hM hE0
  have hM'c (ω : Ω) : Continuous fun t => E.indicator (M t) ω := by
    by_cases hω : ω ∈ E
    · simpa [Set.indicator_of_mem hω] using hMc ω
    · have e : (fun t => E.indicator (M t) ω) = fun _ => 0 :=
        funext fun t => Set.indicator_of_notMem hω _
      rw [e]
      exact continuous_const
  have hM'b (T : ℝ≥0) : ∃ B : ℝ, ∀ t ≤ T, ∀ ω, |E.indicator (M t) ω| ≤ B := by
    obtain ⟨B, hB⟩ := hMb T
    refine ⟨B, fun t ht ω => ?_⟩
    by_cases hω : ω ∈ E
    · simpa [Set.indicator_of_mem hω] using hB t ht ω
    · rw [Set.indicator_of_notMem hω, abs_zero]
      exact (abs_nonneg _).trans (hB t ht ω)
  have hstop := martingale_stoppedProcess_of_continuous hM' hM'c hM'b hτ
  let X : ℝ≥0 → Ω → ℝ := fun i ω => g (η i ω) - g ξ -
    ∫ s in (0 : ℝ)..i, angularGenerator g (η s.toNNReal ω)
  have hNa : 0 < 1 / N := by positivity
  have hW {y : Fin d → ℝ} (h1 : 1 / N ≤ y ⬝ᵥ y) (h2 : y ⬝ᵥ y ≤ N) : gn =ᶠ[𝓝 y] g :=
    hge y (by linarith) (by linarith)
  obtain ⟨hξ1, hξ2⟩ := diffusionLevel_bounds hξ n
  have hξ1' : ξ ⬝ᵥ ξ < N := hξ1
  have hξ2' : 1 / N < ξ ⬝ᵥ ξ := hξ2
  have hgξ : gn ξ = g ξ := (hge ξ (by linarith) (by linarith)).self_of_nhds
  have heq : stoppedProcess (fun i => E.indicator (X i)) τ =
      stoppedProcess (fun i => E.indicator (M i)) τ := by
    funext i ω
    by_cases hω : ω ∈ E
    · simp only [stoppedProcess, Set.indicator_of_mem hω]
      have hne : min (i : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      have hs : (((min (i : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
        rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
        exact min_le_right _ _
      generalize (min (i : WithTop ℝ≥0) (τ ω)).untopA = s at hs
      have key {r : ℝ≥0} (hr : r ≤ s) := diffusion_mem_annulus (η := η) ξ n (hηc ω) hω
        ((WithTop.coe_le_coe.2 hr).trans hs)
      have e2 : ∫ x in (0 : ℝ)..s, angularGenerator g (η x.toNNReal ω) =
          ∫ x in (0 : ℝ)..s, angularGenerator gn (η x.toNNReal ω) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le s.coe_nonneg] at hx
        have hr : x.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hx.2
        exact (angularGenerator_congr (hW (key hr).1 (key hr).2)).symm
      simp only [X, M]
      rw [hgξ, e2, (hW (key le_rfl).1 (key le_rfl).2).self_of_nhds]
    · simp only [stoppedProcess, Set.indicator_of_notMem hω]
  show Martingale (stoppedProcess (fun i => E.indicator (X i)) τ) ℱ P
  rw [heq]
  exact hstop

/-- **The local martingale clause**: for `g` of class `C²` off the origin,
`g(η_t) - g(ξ) - ∫₀ᵗ 𝓛g(η_s) ds` is a local martingale of the augmented filtration, localized at
the exit times of the annuli. -/
theorem locally_martingale_diffusion (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {g : (Fin d → ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g {y | y ≠ 0}) :
    Locally (fun M => Martingale M (augmentedFiltration P G hG.measurable) P)
      (augmentedFiltration P G hG.measurable)
      (fun t ω => g ((Y t ω)ᵀ *ᵥ ξ) - g ξ -
        ∫ s in (0 : ℝ)..t, angularGenerator g ((Y s.toNNReal ω)ᵀ *ᵥ ξ)) P := by
  have hact : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => Xᵀ *ᵥ ξ) :=
    continuous_id.matrix_transpose.matrix_mulVec continuous_const
  have hηc (ω : Ω) : Continuous fun t => (Y t ω)ᵀ *ᵥ ξ := hact.comp (hY.2.1 ω)
  refine ⟨fun n => hitTime (fun t ω => (Y t ω)ᵀ *ᵥ ξ) (diffusionOut ξ n),
    ⟨⟨fun n => isStoppingTime_hitTime (isClosed_diffusionOut ξ n) hηc
      (measurable_diffusion_adapted hG hY ξ), ?_⟩, ?_⟩,
    fun n => martingale_stopped_diffusion hd hG hY hξ hg n⟩
  · filter_upwards [ae_transpose_mulVec_ne_zero_brownianSL hd hG hY hξ] with ω hne
    exact diffusion_tendsto_hitTime ξ (hηc ω) hne
  · exact ae_of_all _ fun ω => monotone_nat_of_le_succ fun n =>
      hitTime_anti (isClosed_diffusionOut ξ (n + 1)) (isClosed_diffusionOut ξ n) (hηc ω)
        (diffusionOut_anti ξ n)

end MatrixChaos
