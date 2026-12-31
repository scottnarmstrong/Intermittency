module

public import LagrangianIntermittency.Tree.Induction.Step
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Dimension.Cells
import LagrangianIntermittency.Process.Markov.KilledReal
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Measurable
import LagrangianIntermittency.Tree.Reduction.Split
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-! # Lemma 16.2, Step 4: the fourth term

`sections/13-tree.tex:67-69`. At the endpoint `x' = X_{τ_n}` of the first increment, the killed
semigroup `P_t ḡ(x')` is compared with the Gaussian average `𝖦ḡ(x')` by the invariance principle at
the scale `s` on the cube `x + □_{s+κ}` around the starting point `x`, applied to `ḡ(x' + 3^s ·)`
divided by its Lipschitz constant, and `𝖦ḡ(x')` with `𝖦ḡ(x)` by the Lipschitz constant of `ḡ`. The
exceptional events are a short exit from `x + □_i`, the bad event of the invariance principle and a
starting point close to `∂V`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

/-- `𝖦 f(x) = 𝔼 f(x + √(2a) 3^s N)` with `N` standard Gaussian. -/
private theorem lltree3_treeAvg_std {a : ℝ} (ha : 0 < a) (s : ℤ) {f : Vec d → ℝ}
    (hf : Measurable f) (x : Vec d) :
    treeAvg (treeVar a s) f x =
      ∫ z, f (x + ((3 : ℝ) ^ s * Real.sqrt (2 * a)) • z)
        ∂Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
  set c : ℝ := (3 : ℝ) ^ s * Real.sqrt (2 * a) with hc
  have h9 : ((3 : ℝ) ^ s) ^ 2 = (9 : ℝ) ^ s := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  have hc2 : c ^ 2 = 2 * a * (9 : ℝ) ^ s := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity), h9, mul_comm]
  have hv : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 (treeVar a s) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    refine congrArg _ (NNReal.eq ?_)
    rw [treeVar, Real.coe_toNNReal _ (by positivity)]
    exact hc2
  have hfin (_ : Fin d) : IsProbabilityMeasure ((gaussianReal 0 1).map fun y ↦ c * y) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
    (f := fun _ y ↦ c * y) fun _ ↦ by fun_prop
  simp only [hv] at hpi
  have hm : Measurable fun (z : Vec d) (i : Fin d) ↦ c * z i :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  rw [lltree2_treeAvg_eq, ← hpi]
  exact integral_map (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) hm.aemeasurable
    (f := fun y : Vec d ↦ f (x + y)) (hf.comp (measurable_const_add x)).aestronglyMeasurable

/-- The points of `□_k` whose neighbourhood `x + □_j` leaves `□_k` form a fraction at most
`d 3^{j−k}` of it. -/
private theorem lltree3_boundary {j k : ℤ} (hjk : j ≤ k) :
    (volume[|cube (0 : Vec d) k]) {x | ¬cube x j ⊆ cube (0 : Vec d) k} ≤
      ENNReal.ofReal (d * (3 : ℝ) ^ (j - k)) := by
  have h3j : (0 : ℝ) < 3 ^ j := zpow_pos (by norm_num) _
  have h3k : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e : {x : Vec 0 | ¬cube x j ⊆ cube (0 : Vec 0) k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx fun y _ ↦ by
        rw [Dimension.cube_eq_ball, mem_ball_zero_iff, Subsingleton.elim y 0, norm_zero]
        positivity
    rw [e, measure_empty]
    exact zero_le
  have := lltree2_isProbabilityMeasure_cond (d := d) k
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [sub_self, zpow_zero, mul_one]
    exact_mod_cast hd
  have hle : (3 : ℝ) ^ j < 3 ^ k := zpow_lt_zpow_right₀ (by norm_num) hlt
  set V : Set (Vec d) := cube (0 : Vec d) k with hV
  set W : Set (Vec d) := Metric.ball (0 : Vec d) (((3 : ℝ) ^ k - 3 ^ j) / 2) with hW
  have hr : 0 < ((3 : ℝ) ^ k - 3 ^ j) / 2 := by linarith
  have hWV : W ⊆ V := by
    rw [hV, Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball (by linarith)
  have hsub : {x : Vec d | ¬cube x j ⊆ V} ⊆ Wᶜ := fun x hx hxW ↦ hx (by
    rw [hV, Dimension.cube_eq_ball, Dimension.cube_eq_ball]
    refine Metric.ball_subset_ball' ?_
    rw [hW, Metric.mem_ball] at hxW
    linarith)
  have hvV : volume.real V = ((3 : ℝ) ^ k) ^ d := TwoLevel.chain_volume_cube _ _
  have hdiff : volume.real (V \ W) ≤ d * (3 : ℝ) ^ (j - k) * ((3 : ℝ) ^ k) ^ d := by
    have hvW : volume.real W = ((3 : ℝ) ^ k - 3 ^ j) ^ d := by
      rw [hW, measureReal_def, Real.volume_pi_ball _ hr, Fintype.card_fin,
        ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ two_ne_zero]
    have hVf : volume V ≠ ⊤ := (volume_cube_lt_top _ _).ne
    rw [measureReal_sdiff hWV (by rw [hW]; exact measurableSet_ball) hVf, hvV, hvW]
    set t : ℝ := (3 : ℝ) ^ (j - k) with ht
    have ht0 : 0 < t := zpow_pos (by norm_num) _
    have ht1 : t ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have e : (3 : ℝ) ^ k - 3 ^ j = 3 ^ k * (1 + -t) := by
      rw [mul_add, mul_one, mul_neg, ← sub_eq_add_neg, ht,
        ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]
    have hb := one_add_mul_le_pow (a := -t) (by linarith) d
    rw [e, mul_pow]
    have := mul_le_mul_of_nonneg_left hb (pow_nonneg h3k.le d)
    nlinarith [this]
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (by rw [hV]; exact measurableSet_cube _ _)]
  have h1 : volume ({x : Vec d | ¬cube x j ⊆ V} ∩ V) ≤
      ENNReal.ofReal (d * (3 : ℝ) ^ (j - k) * ((3 : ℝ) ^ k) ^ d) := by
    refine (measure_mono (show {x : Vec d | ¬cube x j ⊆ V} ∩ V ⊆ V \ W from
      fun x hx ↦ ⟨hx.2, hsub hx.1⟩)).trans ?_
    rw [← ofReal_measureReal (s := V \ W)
      ((measure_mono Set.sdiff_subset).trans_lt (volume_cube_lt_top _ _)).ne]
    exact ENNReal.ofReal_le_ofReal hdiff
  have hv : volume V = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := by
    rw [← hvV, ofReal_measureReal (volume_cube_lt_top _ _).ne]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [hv, ← ENNReal.ofReal_inv_of_pos (pow_pos h3k d),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_pos h3k d).le)]
  congr 1
  field_simp

variable (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)

/-- `|P_t H(x') − 𝖦H(x)|` for `x'` in `x + □_i`: the invariance principle at `x'` (`hclt`, `hout`)
applied to `H(x' + 3^s ·) / c`, where `c 3^{-s}` is the Lipschitz constant of `H`. -/
private theorem lltree3_endpoint {m s κ i : ℤ} {a : ℝ} (ha : 0 < a)
    (ω : ℤ → ShellField d) {H : Vec d → ℝ} (hH : Measurable H) (hH1 : ∀ y, |H y| ≤ 1)
    {c e : ℝ} (hc1 : 1 ≤ c) (he : 0 ≤ e)
    (hlip : ∀ y y', |H y' - H y| ≤ c * (‖y' - y‖ / (3 : ℝ) ^ s)) {x x' : Vec d}
    (hx : cube x (s + κ) ⊆ cube (0 : Vec d) (m - 2)) (hx' : x' ∈ cube x i)
    (hclt : ∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
      (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
      |∫ w, {w : ContinuousPath (Vec d) | ((a * diffusiveTime M s).toNNReal : ℝ≥0∞) <
              ContinuousPath.exitTime (cube x (s + κ)) w}.indicator
            (fun w ↦ ψ ((3 : ℝ) ^ (-s) • (w (a * diffusiveTime M s).toNNReal - x'))) w
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x').toMeasure -
        ∫ v, ψ (Real.sqrt (2 * a) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤ e)
    (hout : (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x').toMeasure
      {w | ContinuousPath.exitTime (cube x (s + κ)) w ≤
        ((a * diffusiveTime M s).toNNReal : ℝ≥0∞)} ≤ ENNReal.ofReal e) :
    |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
          (a * diffusiveTime M s).toNNReal H x' - treeAvg (treeVar a s) H x| ≤
      (c + 1) * e + c * (3 : ℝ) ^ (i - s) / 2 := by
  have h3s : (0 : ℝ) < 3 ^ s := zpow_pos (by norm_num) _
  have hc0 : 0 < c := one_pos.trans_le hc1
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x').2
  generalize ht : (a * diffusiveTime M s).toNNReal = t at hclt hout ⊢
  set μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x').toMeasure with hμ
  set SU : Set (ContinuousPath (Vec d)) :=
    {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (cube x (s + κ)) w} with hSU
  have hSUm : MeasurableSet SU := measurableSet_lt measurable_const
    (ContinuousPath.measurable_exitTime _ (cube_isDomain x (s + κ)).1)
  have hf : Integrable (fun w : ContinuousPath (Vec d) ↦ H (w t)) μ :=
    Integrable.of_bound (hH.comp
      (ContinuousPath.measurable_coordinateProcess t)).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by simpa using hH1 (w t))
  -- the invariance principle
  have h1 : |∫ w, SU.indicator (fun w ↦ H (w t)) w ∂μ - treeAvg (treeVar a s) H x'| ≤ c * e := by
    set ψ : Vec d → ℝ := fun v ↦ c⁻¹ * H (x' + (3 : ℝ) ^ s • v) with hψ
    have hψ1 (v : Vec d) : |ψ v| ≤ 1 := by
      rw [hψ]
      dsimp only
      rw [abs_mul, abs_of_pos (inv_pos.2 hc0)]
      exact (mul_le_mul (inv_le_one_of_one_le₀ hc1) (hH1 _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have hψL (v v' : Vec d) : |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v') := by
      refine le_trans ?_ (norm_le_vecNorm (v - v'))
      have hn : ‖x' + (3 : ℝ) ^ s • v - (x' + (3 : ℝ) ^ s • v')‖ = (3 : ℝ) ^ s * ‖v - v'‖ := by
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg h3s.le]
      have h2 := hlip (x' + (3 : ℝ) ^ s • v') (x' + (3 : ℝ) ^ s • v)
      rw [hn, mul_div_cancel_left₀ _ h3s.ne'] at h2
      rw [hψ]
      dsimp only
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc0), inv_mul_le_iff₀ hc0]
      exact h2
    have h3 := hclt ψ hψ1 hψL
    have e1 : (fun w : ContinuousPath (Vec d) ↦
        SU.indicator (fun w ↦ ψ ((3 : ℝ) ^ (-s) • (w t - x'))) w) =
        fun w ↦ c⁻¹ * SU.indicator (fun w ↦ H (w t)) w := by
      funext w
      have e (w : ContinuousPath (Vec d)) :
          ψ ((3 : ℝ) ^ (-s) • (w t - x')) = c⁻¹ * H (w t) := by
        rw [hψ]
        dsimp only
        rw [smul_smul, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
          one_smul, add_sub_cancel]
      by_cases hw : w ∈ SU
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, e]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]
    have e2 : ∫ v, ψ (Real.sqrt (2 * a) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
        c⁻¹ * treeAvg (treeVar a s) H x' := by
      rw [lltree3_treeAvg_std ha s hH, ← integral_const_mul]
      simp only [hψ, smul_smul]
    rw [e1, e2, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc0),
      inv_mul_le_iff₀ hc0] at h3
    exact h3
  -- the two killing domains
  have h2 : |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2)) t H x' -
      ∫ w, SU.indicator (fun w ↦ H (w t)) w ∂μ| ≤ e := by
    set SV : Set (ContinuousPath (Vec d)) :=
      {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (cube 0 (m - 2)) w} with hSV
    have hSVm : MeasurableSet SV := measurableSet_lt measurable_const
      (ContinuousPath.measurable_exitTime _ (cube_isDomain (0 : Vec d) (m - 2)).1)
    have hsub : SU ⊆ SV := fun w hw ↦ lt_of_lt_of_le
      (show (t : ℝ≥0∞) < ContinuousPath.exitTime (cube x (s + κ)) w from hw)
      (lltree2_exitTime_le_of_subset hx _
        (le_refl (ContinuousPath.exitTime (cube (0 : Vec d) (m - 2)) w)))
    have e1 : Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2)) t H x' -
        ∫ w, SU.indicator (fun w ↦ H (w t)) w ∂μ =
        ∫ w, (SV \ SU).indicator (fun w ↦ H (w t)) w ∂μ := by
      change ∫ w, SV.indicator (fun w ↦ H (w t)) w ∂μ - _ = _
      rw [← integral_sub (hf.indicator hSVm) (hf.indicator hSUm)]
      exact integral_congr_ae (ae_of_all _ fun w ↦
        (congrFun (Set.indicator_sdiff' hsub fun w ↦ H (w t)) w).symm)
    rw [e1, integral_indicator (hSVm.diff hSUm), ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) (measure_lt_top _ _)
      fun w _ ↦ by simpa using hH1 (w t)).trans ?_
    rw [one_mul, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal he ((measure_mono fun w hw ↦ ?_).trans hout)
    exact not_lt.1 (show ¬(t : ℝ≥0∞) < ContinuousPath.exitTime (cube x (s + κ)) w from hw.2)
  -- the Lipschitz constant of the Gaussian average
  have h3 : |treeAvg (treeVar a s) H x' - treeAvg (treeVar a s) H x| ≤
      c * (3 : ℝ) ^ (i - s) / 2 := by
    set γd : Measure (Vec d) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (treeVar a s) with hγd
    have hint (z : Vec d) : Integrable (fun y ↦ H (z + y)) γd :=
      Integrable.of_bound (hH.comp (measurable_const_add z)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa using hH1 (z + y))
    rw [lltree2_treeAvg_eq, lltree2_treeAvg_eq, ← hγd, ← integral_sub (hint x') (hint x),
      ← Real.norm_eq_abs]
    have hxx : ‖x' - x‖ ≤ (3 : ℝ) ^ i / 2 := by
      rw [Dimension.cube_eq_ball, Metric.mem_ball, dist_eq_norm] at hx'
      exact hx'.le
    refine (norm_integral_le_of_norm_le_const (C := c * (3 : ℝ) ^ (i - s) / 2)
      (ae_of_all _ fun y ↦ ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    refine (hlip (x + y) (x' + y)).trans ?_
    rw [add_sub_add_right_eq_sub, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hxx h3s.le
  have h4 := abs_sub_le (Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2)) t H x')
    (∫ w, SU.indicator (fun w ↦ H (w t)) w ∂μ) (treeAvg (treeVar a s) H x)
  have h5 := abs_sub_le (∫ w, SU.indicator (fun w ↦ H (w t)) w ∂μ)
    (treeAvg (treeVar a s) H x') (treeAvg (treeVar a s) H x)
  linarith

/-- `|P_t H(y) − 𝖦H(x)| ≤ 2` for `|H| ≤ 1`. -/
private theorem lltree3_gap_le_two (m s : ℤ) (a : ℝ) (ω : ℤ → ShellField d) {H : Vec d → ℝ}
    (hH1 : ∀ y, |H y| ≤ 1) (x y : Vec d) :
    |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
      (a * diffusiveTime M s).toNNReal H y - treeAvg (treeVar a s) H x| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (Process.llmarkov_killedIntegral_norm_le hd hγ _ m ω (C := 1)
    (fun z ↦ by simpa using hH1 z) _ y)
    (lltree2_abs_treeAvg_le _ hH1 x)).trans_eq one_add_one_eq_two)

/-- `lltree3_dev H H x` is at most `2`. -/
private theorem lltree3_dev_le_two (m n s : ℤ) (a : ℝ) (ω : ℤ → ShellField d) {H : Vec d → ℝ}
    (hH1 : ∀ y, |H y| ≤ 1) (x : Vec d) : lltree3_dev M hd hγ m n s a ω H H x ≤ 2 := by
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2) (ae_of_all _ fun w ↦
    (norm_indicator_le_norm_self _ _).trans ((abs_abs _).trans_le
      (lltree3_gap_le_two M hd hγ m s a ω hH1 x _)))).trans_eq (by rw [probReal_univ, mul_one])

/-- The error at `x` when `|P_t H − 𝖦H(x)| ≤ b` on `x + □_i`: the path exits `x + □_i` before `τ_n`
or ends in it. -/
private theorem lltree3_dev_le_exit (m n s i : ℤ) (a : ℝ) (ω : ℤ → ShellField d)
    {H : Vec d → ℝ} (hH1 : ∀ y, |H y| ≤ 1) (x : Vec d) {b : ℝ} (hb0 : 0 ≤ b)
    (hend : ∀ x' ∈ cube x i,
      |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
          (a * diffusiveTime M s).toNNReal H x' - treeAvg (treeVar a s) H x| ≤ b) :
    ENNReal.ofReal (lltree3_dev M hd hγ m n s a ω H H x) ≤
      ENNReal.ofReal b + 2 * (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        {w | ContinuousPath.exitTime (cube x i) w ≤ ENNReal.ofReal (diffusiveTime M n)} := by
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  set μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hμ
  set E : Set (ContinuousPath (Vec d)) :=
    {w | ContinuousPath.exitTime (cube x i) w ≤ ENNReal.ofReal (diffusiveTime M n)} with hE
  have hEm : MeasurableSet E := measurableSet_le
    (ContinuousPath.measurable_exitTime _ (cube_isDomain x i).1) measurable_const
  set S : Set (ContinuousPath (Vec d)) := {w | ENNReal.ofReal (diffusiveTime M n) <
    ContinuousPath.exitTime (cube 0 (m - 2)) w} with hS
  set f : ContinuousPath (Vec d) → ℝ := fun w ↦
    |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
      (a * diffusiveTime M s).toNNReal H (w (diffusiveTime M n).toNNReal) -
        treeAvg (treeVar a s) H x| with hf
  have hpt (w : ContinuousPath (Vec d)) :
      S.indicator f w ≤ b + E.indicator (fun _ ↦ (2 : ℝ)) w := by
    have h0 : 0 ≤ E.indicator (fun _ ↦ (2 : ℝ)) w :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _
    by_cases hw : w ∈ S
    swap
    · rw [Set.indicator_of_notMem hw]
      exact add_nonneg hb0 h0
    rw [Set.indicator_of_mem hw]
    by_cases hwE : w ∈ E
    · rw [Set.indicator_of_mem hwE]
      exact (lltree3_gap_le_two M hd hγ m s a ω hH1 x _).trans (le_add_of_nonneg_left hb0)
    · rw [Set.indicator_of_notMem hwE, add_zero]
      exact hend _ (ContinuousPath.mem_of_lt_exitTime _ w _ (not_le.1 hwE))
  have hi : Integrable (fun w ↦ b + E.indicator (fun _ ↦ (2 : ℝ)) w) μ :=
    (integrable_const b).add ((integrable_const (2 : ℝ)).indicator hEm)
  have hmono := integral_mono_of_nonneg
    (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) w) hi (ae_of_all _ hpt)
  rw [integral_add (integrable_const b) ((integrable_const (2 : ℝ)).indicator hEm),
    integral_indicator_const _ hEm, integral_const, probReal_univ, one_smul,
    smul_eq_mul] at hmono
  refine (ENNReal.ofReal_le_ofReal (show lltree3_dev M hd hγ m n s a ω H H x ≤
    b + μ.real E * 2 from hmono)).trans_eq ?_
  rw [ENNReal.ofReal_add hb0 (mul_nonneg measureReal_nonneg zero_le_two),
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ENNReal.ofReal_ofNat, mul_comm]

/-- **The fourth term** of Step 4 (`13:67-69`) for a Borel `H(ω, ·)` with values in `[-1,1]` and the
Lipschitz constant `c 3^{-s}`. `hinv` is the invariance principle at the scale `s` around every point
`x` (Proposition 4.6(a) on `x + □_{s+κ}`, `t = a τ_s`), `hexit` the exit estimate (`e.tree.exit`)
from `x + □_i` before `τ_n`. -/
theorem lltree3_lintegral_dev_four {m n s κ i : ℤ} {a : ℝ} (ha : 0 < a) (hsm : s + κ ≤ m - 2)
    (hκ : 1 ≤ κ) (his : i ≤ s)
    {H : (ℤ → ShellField d) × Vec d → ℝ} (hH : Measurable H) (hH1 : ∀ p, |H p| ≤ 1)
    {c e δ ε : ℝ} (hc1 : 1 ≤ c) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hlip : ∀ ω y y', |H (ω, y') - H (ω, y)| ≤ c * (‖y' - y‖ / (3 : ℝ) ^ s))
    (hinv : ∀ x : Vec d, ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤ ENNReal.ofReal δ ∧
      ∀ ω ∈ G, ∀ x' ∈ closure (cube x (s + κ - 1)),
        (∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
          (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
          |∫ w, {w : ContinuousPath (Vec d) | ((a * diffusiveTime M s).toNNReal : ℝ≥0∞) <
                  ContinuousPath.exitTime (cube x (s + κ)) w}.indicator
                (fun w ↦ ψ ((3 : ℝ) ^ (-s) • (w (a * diffusiveTime M s).toNNReal - x'))) w
              ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x').toMeasure -
            ∫ v, ψ (Real.sqrt (2 * a) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤ e) ∧
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x').toMeasure
          {w | ContinuousPath.exitTime (cube x (s + κ)) w ≤
            ((a * diffusiveTime M s).toNNReal : ℝ≥0∞)} ≤ ENNReal.ofReal e)
    (hexit : ∀ x : Vec d, ∫⁻ ω, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        {w | ContinuousPath.exitTime (cube x i) w ≤ ENNReal.ofReal (diffusiveTime M n)}
          ∂M.P.toMeasure ≤ ENNReal.ofReal ε) :
    ∫⁻ p, ENNReal.ofReal (lltree3_dev M hd hγ m n s a p.1 (fun y ↦ H (p.1, y))
        (fun y ↦ H (p.1, y)) p.2) ∂treeStart M m ≤
      ENNReal.ofReal ((c + 1) * e + c * (3 : ℝ) ^ (i - s) / 2 + 2 * ε + 2 * δ +
        2 * d * (3 : ℝ) ^ (s + κ - (m - 2))) := by
  set b : ℝ := (c + 1) * e + c * (3 : ℝ) ^ (i - s) / 2 with hb
  have hb0 : 0 ≤ b := add_nonneg (mul_nonneg (by linarith) he)
    (div_nonneg (mul_nonneg (by linarith) (zpow_nonneg (by norm_num) _)) zero_le_two)
  have hHω (ω : ℤ → ShellField d) : Measurable fun y ↦ H (ω, y) := hH.comp measurable_prodMk_left
  have htwo (ω : ℤ → ShellField d) (x : Vec d) : ENNReal.ofReal
      (lltree3_dev M hd hγ m n s a ω (fun y ↦ H (ω, y)) (fun y ↦ H (ω, y)) x) ≤ 2 :=
    (ENNReal.ofReal_le_ofReal (lltree3_dev_le_two M hd hγ m n s a ω
      (H := fun y ↦ H (ω, y)) (fun y ↦ hH1 _) x)).trans (ENNReal.ofReal_ofNat 2).le
  set Bd : Set (Vec d) := {x | ¬cube x (s + κ) ⊆ cube (0 : Vec d) (m - 2)} with hBd
  -- integration over the shells
  have hfix (x : Vec d) : ∫⁻ ω, ENNReal.ofReal
      (lltree3_dev M hd hγ m n s a ω (fun y ↦ H (ω, y)) (fun y ↦ H (ω, y)) x) ∂M.P.toMeasure ≤
        ENNReal.ofReal (b + 2 * ε + 2 * δ) +
          (toMeasurable (volume[|cube (0 : Vec d) (m - 2)]) Bd).indicator (fun _ ↦ 2) x := by
    by_cases hx : cube x (s + κ) ⊆ cube (0 : Vec d) (m - 2)
    swap
    · rw [Set.indicator_of_mem (subset_toMeasurable (volume[|cube (0 : Vec d) (m - 2)]) Bd
        (show x ∈ Bd from hx))]
      refine (lintegral_mono fun ω ↦ htwo ω x).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact le_add_self
    obtain ⟨G, hGP, hG⟩ := hinv x
    set N := toMeasurable M.P.toMeasure Gᶜ with hN
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    set E : Set (ContinuousPath (Vec d)) :=
      {w | ContinuousPath.exitTime (cube x i) w ≤ ENNReal.ofReal (diffusiveTime M n)} with hE
    have hEm : MeasurableSet E := measurableSet_le
      (ContinuousPath.measurable_exitTime _ (cube_isDomain x i).1) measurable_const
    have hqm : Measurable fun ω ↦
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure E :=
      Measurable.comp
        (g := fun p : (ℤ → ShellField d) × Vec d ↦
          (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure E)
        (f := fun ω : ℤ → ShellField d ↦ (ω, x))
        (lltree2_measurable_law_apply hd hγ ⟨M.nu, M.nu_pos⟩ m hEm)
        (measurable_id.prodMk measurable_const)
    have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal
        (lltree3_dev M hd hγ m n s a ω (fun y ↦ H (ω, y)) (fun y ↦ H (ω, y)) x) ≤
        ENNReal.ofReal b + 2 * (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure E +
          N.indicator (fun _ ↦ 2) ω := by
      by_cases hω : ω ∈ G
      · refine le_add_of_le_of_nonneg ?_ zero_le
        refine lltree3_dev_le_exit M hd hγ m n s i a ω (H := fun y ↦ H (ω, y)) (fun y ↦ hH1 _) x
          hb0 fun x' hx' ↦ ?_
        have hx'c : x' ∈ closure (cube x (s + κ - 1)) := by
          refine subset_closure ?_
          rw [Dimension.cube_eq_ball] at hx' ⊢
          exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
            (zpow_le_zpow_right₀ (by norm_num) (by omega)) zero_le_two) hx'
        obtain ⟨hclt, hout⟩ := hG ω hω x' hx'c
        exact lltree3_endpoint M hd hγ ha ω (hHω ω) (fun y ↦ hH1 _) hc1 he (hlip ω) hx hx'
          hclt hout
      · have hωN : ω ∈ N := subset_toMeasurable _ _ hω
        rw [Set.indicator_of_mem hωN]
        exact (htwo ω x).trans le_add_self
    refine le_add_of_le_of_nonneg ((lintegral_mono hpt).trans ?_) zero_le
    rw [lintegral_add_right _ (measurable_const.indicator hNm),
      lintegral_add_left measurable_const, lintegral_const_mul _ hqm,
      lintegral_indicator_const hNm, lintegral_const, measure_univ, mul_one, hN,
      measure_toMeasurable,
      ENNReal.ofReal_add (add_nonneg hb0 (mul_nonneg zero_le_two hε))
        (mul_nonneg zero_le_two hδ),
      ENNReal.ofReal_add hb0 (mul_nonneg zero_le_two hε), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_right (hexit x) _))
      (mul_le_mul_right hGP _)
  -- integration over the starting point
  have := lltree2_isProbabilityMeasure_cond (d := d) (m - 2)
  have hFm : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal
      (lltree3_dev M hd hγ m n s a p.1 (fun y ↦ H (p.1, y)) (fun y ↦ H (p.1, y)) p.2) :=
    (lltree3_measurable_dev M hd hγ m n s a hH hH).ennreal_ofReal
  rw [treeStart, lintegral_prod_symm _ hFm.aemeasurable]
  refine (lintegral_mono hfix).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
  refine (add_le_add le_rfl (mul_le_mul_right (lltree3_boundary hsm) _)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hb0 (mul_nonneg zero_le_two hε))
      (mul_nonneg zero_le_two hδ)) (by positivity), hb]
  congr 1
  ring

end

end LagrangianIntermittency.Tree
