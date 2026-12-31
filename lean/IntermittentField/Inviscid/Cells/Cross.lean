module

public import IntermittentField.Inviscid.Cells.Bump
public import IntermittentField.Inviscid.Cells.Split
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The face identity along one coordinate

If `g` is integrable on `ℝ^{n+1}`, `w` is continuous with compact support and
`∫ g Ψ = -∫ w ∂_iΨ` for every test function `Ψ = θ_δ(x_i) Φ(x')` (`θ_δ` the cut-off of `(a, b)` and `Φ` smooth with
compact support on `ℝ^n`), then for almost every `x' ∈ ℝ^n`, `∫_a^b g(t, x') dt = w(b, x') - w(a, x')`.
Proof: `δ ↓ 0` on both sides (the right side is an approximate identity, the left by dominated convergence), then the
fundamental lemma of the calculus of variations in `x'`.
-/

public section

open MeasureTheory Filter Topology Set

namespace IntermittentField

variable {n : ℕ} (i : Fin (n + 1))

/-- The test function `θ_δ(x_i) Φ(x')`. -/
@[expose] noncomputable def ivcells_test (a b δ : ℝ) (Φ : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ivcells_theta a b δ (x i) * Φ (i.removeNth x)

theorem ivcells_contDiff_removeNth : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin (n + 1) → ℝ ↦ i.removeNth x :=
  contDiff_pi.2 fun j ↦ contDiff_apply ℝ ℝ (i.succAbove j)

theorem ivcells_contDiff_test (a b δ : ℝ) {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (ivcells_test i a b δ Φ) :=
  ((ivcells_contDiff_theta a b δ).comp (contDiff_apply ℝ ℝ i)).mul
    (hΦ.comp (ivcells_contDiff_removeNth i))

theorem ivcells_fderiv_test (a b δ : ℝ) {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (x : Fin (n + 1) → ℝ) :
    fderiv ℝ (ivcells_test i a b δ Φ) x (Pi.single i 1) =
      (ivcells_bump δ (x i - a) - ivcells_bump δ (x i - b)) * Φ (i.removeNth x) := by
  have hd : DifferentiableAt ℝ (ivcells_test i a b δ Φ) x :=
    (ivcells_contDiff_test i a b δ hΦ).differentiable (by simp) x
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • (Pi.single i 1 : Fin (n + 1) → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin (n + 1) → ℝ)).const_add x
  have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd.hasFDerivAt) hl
  have hfun : (ivcells_test i a b δ Φ ∘ fun s : ℝ ↦ x + s • (Pi.single i 1 : Fin (n + 1) → ℝ)) =
      fun s ↦ ivcells_theta a b δ (x i + s) * Φ (i.removeNth x) := by
    funext s
    have : i.removeNth (x + s • (Pi.single i 1 : Fin (n + 1) → ℝ)) = i.removeNth x := by
      ext j
      simp [Fin.removeNth, Fin.succAbove_ne]
    simp [ivcells_test, this]
  rw [hfun] at h1
  have h2 : HasDerivAt (fun s : ℝ ↦ ivcells_theta a b δ (x i + s) * Φ (i.removeNth x))
      ((ivcells_bump δ (x i - a) - ivcells_bump δ (x i - b)) * Φ (i.removeNth x)) 0 := by
    have := ((ivcells_theta_hasDerivAt (δ := δ) a b (x i + 0)).comp_const_add (x i) 0).mul_const (Φ (i.removeNth x))
    simpa using this
  exact h1.unique h2

/-- The line integral `K_g(t) = ∫ g(t, y) Φ(y) dy`. -/
@[expose] noncomputable def ivcells_line (g : (Fin (n + 1) → ℝ) → ℝ) (Φ : (Fin n → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ y, g (Fin.insertNth i t y) * Φ y

theorem ivcells_bdd {Φ : (Fin n → ℝ) → ℝ} (hc : Continuous Φ) (hs : HasCompactSupport Φ) :
    ∃ C, ∀ y, ‖Φ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  exact ⟨C, fun y ↦ hC ⟨y, rfl⟩⟩

theorem ivcells_integrable_mul_test {g : (Fin (n + 1) → ℝ) → ℝ} (hg : Integrable g) (a b δ : ℝ)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hs : HasCompactSupport Φ) (hab : a ≤ b)
    (hδ : 0 < δ) : Integrable fun x ↦ g x * ivcells_test i a b δ Φ x := by
  obtain ⟨C, hC⟩ := ivcells_bdd hΦ.continuous hs
  refine hg.mul_bdd (c := C) (ivcells_contDiff_test i a b δ hΦ).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [ivcells_test, norm_mul, Real.norm_of_nonneg (ivcells_theta_nonneg hab hδ _)]
  calc ivcells_theta a b δ (x i) * ‖Φ (i.removeNth x)‖ ≤ 1 * C := by
        gcongr
        · exact ivcells_theta_le_one _ _ _ _
        · exact hC _
    _ = C := one_mul C

theorem ivcells_split_left {g : (Fin (n + 1) → ℝ) → ℝ} (hg : Integrable g) {a b δ : ℝ}
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hs : HasCompactSupport Φ) (hab : a ≤ b)
    (hδ : 0 < δ) :
    ∫ x, g x * ivcells_test i a b δ Φ x = ∫ t, ivcells_theta a b δ t * ivcells_line i g Φ t := by
  rw [ivcells_integral_split i (ivcells_integrable_mul_test i hg a b δ hΦ hs hab hδ)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ivcells_test, Fin.insertNth_apply_same, Fin.removeNth_insertNth, ivcells_line,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

theorem ivcells_integrable_w {w : (Fin (n + 1) → ℝ) → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    {δ : ℝ} (a b : ℝ) {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    Integrable fun x ↦ w x * fderiv ℝ (ivcells_test i a b δ Φ) x (Pi.single i 1) := by
  have hc : Continuous fun x ↦ fderiv ℝ (ivcells_test i a b δ Φ) x (Pi.single i 1) :=
    ((ivcells_contDiff_test i a b δ hΦ).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hw.mul hc).integrable_of_hasCompactSupport hwc.mul_right

theorem ivcells_split_right {w : (Fin (n + 1) → ℝ) → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    {δ : ℝ} (a b : ℝ) {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ∫ x, w x * fderiv ℝ (ivcells_test i a b δ Φ) x (Pi.single i 1) =
      ∫ t, (ivcells_bump δ (t - a) - ivcells_bump δ (t - b)) * ivcells_line i w Φ t := by
  rw [ivcells_integral_split i (ivcells_integrable_w i hw hwc a b hΦ)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ivcells_fderiv_test i a b δ hΦ, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
    ivcells_line, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

theorem ivcells_continuous_line {w : (Fin (n + 1) → ℝ) → ℝ} (hw : Continuous w) {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : Continuous Φ) (hs : HasCompactSupport Φ) : Continuous (ivcells_line i w Φ) := by
  have hc : Continuous (Function.uncurry fun (t : ℝ) (y : Fin n → ℝ) ↦ w (Fin.insertNth i t y) * Φ y) :=
    (hw.comp (Continuous.finInsertNth i continuous_fst continuous_snd)).mul (hΦ.comp continuous_snd)
  have := continuous_parametric_integral_of_continuous (μ := volume) hc hs.isCompact
  convert this using 1
  funext t
  unfold ivcells_line
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

theorem ivcells_integrable_line {g : (Fin (n + 1) → ℝ) → ℝ} (hg : Integrable g) {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : Continuous Φ) (hs : HasCompactSupport Φ) : Integrable (ivcells_line i g Φ) := by
  obtain ⟨C, hC⟩ := ivcells_bdd hΦ hs
  have h0 : Integrable fun x ↦ g x * Φ (i.removeNth x) :=
    hg.mul_bdd (c := C) (hΦ.comp (ivcells_contDiff_removeNth i).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hC _)
  have h1 := ivcells_integrable_split i h0
  simp only [Fin.removeNth_insertNth] at h1
  exact h1.integral_prod_left

/-- The `δ ↓ 0` limit of the test identity: `∫_a^b K_g = H_w(b) - H_w(a)`. -/
theorem ivcells_line_identity {g w : (Fin (n + 1) → ℝ) → ℝ} (hg : Integrable g) (hw : Continuous w)
    (hwc : HasCompactSupport w) {a b : ℝ} (hab : a < b)
    (hweak : ∀ (δ : ℝ) (Φ : (Fin n → ℝ) → ℝ), 0 < δ → ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
      ∫ x, g x * ivcells_test i a b δ Φ x =
        -∫ x, w x * fderiv ℝ (ivcells_test i a b δ Φ) x (Pi.single i 1))
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hs : HasCompactSupport Φ) :
    ∫ t in Ioo a b, ivcells_line i g Φ t = ivcells_line i w Φ b - ivcells_line i w Φ a := by
  have hK := ivcells_integrable_line i hg hΦ.continuous hs
  have hHc := ivcells_continuous_line i hw hΦ.continuous hs
  have hL : Tendsto (fun δ : ℝ ↦ ∫ t, ivcells_theta a b δ t * ivcells_line i g Φ t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioo a b, ivcells_line i g Φ t)) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖ivcells_line i g Φ t‖) ?_ ?_
      hK.norm ?_
    · exact Eventually.of_forall fun δ ↦
        (ivcells_contDiff_theta a b δ).continuous.aestronglyMeasurable.mul hK.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (ivcells_theta_nonneg hab.le hδ t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ivcells_theta_le_one _ _ _ _)
    · filter_upwards [(Set.toFinite {a, b}).countable.ae_notMem volume] with t ht
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
      rcases lt_or_gt_of_ne ht.1 with h | h
      · have h0 : t ∉ Ioo a b := fun hm ↦ absurd hm.1 (not_lt.2 h.le)
        rw [indicator_of_notMem h0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with δ hδ
        rw [ivcells_theta_of_lt hab.le hδ.1 (by linarith [hδ.2]), zero_mul]
      · rcases lt_or_gt_of_ne ht.2 with h2 | h2
        · rw [indicator_of_mem (show t ∈ Ioo a b from ⟨h, h2⟩)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 h) (sub_pos.2 h2))] with δ hδ
          rw [ivcells_theta_of_mem hδ.1 (by linarith [hδ.2, min_le_left (t - a) (b - t)])
            (by linarith [hδ.2, min_le_right (t - a) (b - t)]), one_mul]
        · have h0 : t ∉ Ioo a b := fun hm ↦ absurd hm.2 (not_lt.2 h2.le)
          rw [indicator_of_notMem h0]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h2)] with δ hδ
          rw [ivcells_theta_of_gt hab.le hδ.1 (by linarith [hδ.2]), zero_mul]
  have hR : Tendsto (fun δ : ℝ ↦ ∫ t, (ivcells_bump δ (t - a) - ivcells_bump δ (t - b)) *
      ivcells_line i w Φ t) (𝓝[>] 0) (𝓝 (ivcells_line i w Φ a - ivcells_line i w Φ b)) := by
    refine ((ivcells_tendsto_bump hHc a).sub (ivcells_tendsto_bump hHc b)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h1 := ivcells_integrable_bump hδ a hHc
    have h2 := ivcells_integrable_bump hδ b hHc
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [sub_mul]; ring)
  have heq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ t, ivcells_theta a b δ t * ivcells_line i g Φ t =
      -∫ t, (ivcells_bump δ (t - a) - ivcells_bump δ (t - b)) * ivcells_line i w Φ t := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [← ivcells_split_left i hg hΦ hs hab.le hδ, ← ivcells_split_right i hw hwc a b hΦ]
    exact hweak δ Φ hδ hΦ hs
  have := tendsto_nhds_unique (hL.congr' heq) hR.neg
  linarith

/-- The face identity along the `i`-th coordinate: almost every line `x'` satisfies
`∫_a^b g(t, x') dt = w(b, x') - w(a, x')`. -/
theorem ivcells_face_cross {g w : (Fin (n + 1) → ℝ) → ℝ} (hg : Integrable g) (hw : Continuous w)
    (hwc : HasCompactSupport w) {a b : ℝ} (hab : a < b)
    (hweak : ∀ (δ : ℝ) (Φ : (Fin n → ℝ) → ℝ), 0 < δ → ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
      ∫ x, g x * ivcells_test i a b δ Φ x =
        -∫ x, w x * fderiv ℝ (ivcells_test i a b δ Φ) x (Pi.single i 1)) :
    ∀ᵐ y : Fin n → ℝ, ∫ t in Ioo a b, g (Fin.insertNth i t y) =
      w (Fin.insertNth i b y) - w (Fin.insertNth i a y) := by
  have hg1 := ivcells_integrable_split i hg
  have hmono : (volume.restrict (Ioo a b)).prod (volume : Measure (Fin n → ℝ)) ≤ volume.prod volume :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hG : Integrable fun y : Fin n → ℝ ↦ ∫ t in Ioo a b, g (Fin.insertNth i t y) :=
    (hg1.mono_measure hmono).integral_prod_right
  have hDc : Continuous fun y : Fin n → ℝ ↦
      w (Fin.insertNth i b y) - w (Fin.insertNth i a y) :=
    (hw.comp (Continuous.finInsertNth i continuous_const continuous_id)).sub
      (hw.comp (Continuous.finInsertNth i continuous_const continuous_id))
  have key := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun y : Fin n → ℝ ↦ (∫ t in Ioo a b, g (Fin.insertNth i t y)) -
      (w (Fin.insertNth i b y) - w (Fin.insertNth i a y)))
    (hG.locallyIntegrable.sub hDc.locallyIntegrable) ?_
  · filter_upwards [key] with y hy
    exact sub_eq_zero.1 hy
  intro Φ hΦ hs
  have hΦ' : ContDiff ℝ (⊤ : ℕ∞) Φ := hΦ
  obtain ⟨C, hC⟩ := ivcells_bdd hΦ.continuous hs
  have hf : Integrable (Function.uncurry fun (t : ℝ) (y : Fin n → ℝ) ↦ g (Fin.insertNth i t y) * Φ y)
      ((volume.restrict (Ioo a b)).prod volume) := by
    refine Integrable.mono_measure ?_ hmono
    exact hg1.mul_bdd (c := C) (hΦ.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC _)
  have hsw := integral_integral_swap hf
  have hL := ivcells_line_identity i hg hw hwc hab hweak hΦ' hs
  have hHw (c : ℝ) : Integrable fun y : Fin n → ℝ ↦ w (Fin.insertNth i c y) * Φ y :=
    ((hw.comp (Continuous.finInsertNth i continuous_const continuous_id)).mul hΦ.continuous
      ).integrable_of_hasCompactSupport hs.mul_left
  have hGΦ : Integrable fun y : Fin n → ℝ ↦ (∫ t in Ioo a b, g (Fin.insertNth i t y)) * Φ y := by
    have := hf.integral_prod_right
    refine this.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Function.uncurry_apply_pair, integral_mul_const]
  have hDΦ : Integrable fun y : Fin n → ℝ ↦
      (w (Fin.insertNth i b y) - w (Fin.insertNth i a y)) * Φ y := by
    simp only [sub_mul]
    exact (hHw b).sub (hHw a)
  have e1 : ∫ y, (∫ t in Ioo a b, g (Fin.insertNth i t y)) * Φ y =
      ∫ t in Ioo a b, ivcells_line i g Φ t := by
    rw [← integral_congr_ae (Eventually.of_forall fun y ↦ integral_mul_const (μ := volume.restrict (Ioo a b))
      (Φ y) fun t ↦ g (Fin.insertNth i t y))]
    exact hsw.symm
  have e2 : ∫ y, (w (Fin.insertNth i b y) - w (Fin.insertNth i a y)) * Φ y =
      ivcells_line i w Φ b - ivcells_line i w Φ a := by
    simp only [sub_mul]
    exact integral_sub (hHw b) (hHw a)
  simp only [smul_eq_mul]
  calc ∫ y, Φ y * ((∫ t in Ioo a b, g (Fin.insertNth i t y)) -
        (w (Fin.insertNth i b y) - w (Fin.insertNth i a y)))
      = ∫ y, ((∫ t in Ioo a b, g (Fin.insertNth i t y)) * Φ y -
        (w (Fin.insertNth i b y) - w (Fin.insertNth i a y)) * Φ y) :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    _ = 0 := by rw [integral_sub hGΦ hDΦ, e1, e2, hL, sub_self]

end IntermittentField
