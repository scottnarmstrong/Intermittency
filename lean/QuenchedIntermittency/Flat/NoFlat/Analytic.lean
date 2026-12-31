module

public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import Mathlib.Analysis.Analytic.Basic
import QuenchedIntermittency.Flat.Analytic.Real.Bound
import QuenchedIntermittency.Flat.Analytic.Real.Line
import QuenchedIntermittency.Flat.Banach.Closed
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Composing the analytic response with a Mathlib analytic function -/

public section

open Filter Topology Set Metric
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Flat

private theorem qinoflat_comp_diag {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : FormalMultilinearSeries ℝ X E) (Q : FormalMultilinearSeries ℝ E F)
    (y : X) (r : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (hQ : ∀ k, ‖Q k‖ * (r : ℝ) ^ k ≤ C)
    (hP : ∀ k, 0 < k → ‖P k (fun _ ↦ y)‖ ≤ (r : ℝ) * (1 / 4) ^ k) (n : ℕ) :
    ‖(Q.comp P) n (fun _ ↦ y)‖ ≤ C * (1 / 2) ^ n := by
  classical
  calc
    ‖(Q.comp P) n (fun _ ↦ y)‖ ≤ ∑ c : Composition n, C * (1 / 4) ^ n := by
      unfold FormalMultilinearSeries.comp
      rw [sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [FormalMultilinearSeries.compAlongComposition_apply]
      change ‖Q c.length (fun i ↦ P (c.blocksFun i) (fun _ ↦ y))‖ ≤ _
      calc
        _ ≤ ‖Q c.length‖ * ∏ i, ‖P (c.blocksFun i) (fun _ ↦ y)‖ :=
          (Q c.length).le_opNorm _
        _ ≤ ‖Q c.length‖ * ∏ i : Fin c.length, (r : ℝ) * (1 / 4) ^ (c.blocksFun i) := by
          gcongr with i
          exact hP _ (c.one_le_blocksFun i)
        _ = (‖Q c.length‖ * (r : ℝ) ^ c.length) * (1 / 4) ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, c.sum_blocksFun, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hQ _) (by positivity)
    _ = (2 : ℝ) ^ (n - 1) * (C * (1 / 4) ^ n) := by
      simp [composition_card]
    _ ≤ (2 : ℝ) ^ n * (C * (1 / 4) ^ n) :=
      mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
    _ = _ := by rw [← mul_left_comm, ← mul_pow]; norm_num

private theorem qinoflat_shrink_diag {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ X E) {ε ρ m : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hm : ∀ k (v : X), ‖v‖ < ρ → ‖P k (fun _ ↦ v)‖ ≤ m * (1 / 2) ^ k)
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ δ > 0, δ ≤ ε / 2 ∧ ∀ (y : X), ‖y‖ < δ → ∀ k, 0 < k →
      ‖P k (fun _ ↦ y)‖ ≤ (r : ℝ) * (1 / 4) ^ k := by
  let a := min (1 : ℝ) ((r : ℝ) / max m 1)
  have ha : 0 < a := lt_min zero_lt_one (div_pos (by exact_mod_cast hr) (lt_max_of_lt_right zero_lt_one))
  have ha1 : a ≤ 1 := min_le_left _ _
  let δ := min (ε / 2) (ρ * (a / 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, min_le_left _ _, fun y hy k hk ↦ ?_⟩
  let v := (a / 2)⁻¹ • y
  have hav : 0 < a / 2 := by positivity
  have hv : ‖v‖ < ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hav), inv_mul_lt_iff₀ hav]
    exact (hy.trans_le (min_le_right _ _)).trans_eq (mul_comm _ _)
  have hys : (a / 2) • v = y := smul_inv_smul₀ hav.ne' y
  have ham : a * m ≤ r := calc
    a * m ≤ a * max m 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le
    _ ≤ ((r : ℝ) / max m 1) * max m 1 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le_one.trans (le_max_right _ _))
    _ = r := div_mul_cancel₀ _ (ne_of_gt (lt_max_of_lt_right zero_lt_one))
  rw [← hys, qianalytic_diag_smul, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hav]
  calc
    _ ≤ (a / 2) ^ k * (m * (1 / 2) ^ k) :=
      mul_le_mul_of_nonneg_left (hm k v hv) (by positivity)
    _ = (a ^ k * m) * (1 / 4) ^ k := by
      rw [show a / 2 = a * (1 / 2) by ring, mul_pow, mul_mul_mul_comm, ← mul_pow]
      norm_num
    _ ≤ _ := by
      have hm0 : 0 ≤ m := (norm_nonneg _).trans (by simpa using hm 0 v hv)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha1 hk) hm0).trans
        (by simpa only [pow_one] using ham))
        (by positivity)

private theorem qinoflat_lineAt {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {b y : X}
    (P : FormalMultilinearSeries ℝ (X) E) (r : ℝ≥0)
    (hPy : ∀ k, 0 < k → ‖P k (fun _ ↦ y)‖ ≤ (r : ℝ) * (1 / 4) ^ k)
    (hsum : ∀ t : ℝ, |t| < 1 → HasSum (fun k ↦ P k (fun _ ↦ t • y)) (f (b + t • y))) :
    HasFPowerSeriesAt (fun t : ℝ ↦ f (b + t • y))
      (fun k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (P k (fun _ ↦ y))) 0 := by
  let Py : FormalMultilinearSeries ℝ ℝ E := fun k ↦
    ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (P k (fun _ ↦ y))
  have hrad : (1 : ℝ≥0∞) ≤ Py.radius := by
    refine Py.le_radius_of_bound (‖P 0 (fun _ ↦ y)‖ + r) (r := 1) fun k ↦ ?_
    simp only [Py, ContinuousMultilinearMap.norm_mkPiRing, NNReal.coe_one, one_pow, mul_one]
    cases k with
    | zero => exact le_add_of_nonneg_right r.2
    | succ k =>
      refine (hPy _ (Nat.succ_pos _)).trans ?_
      exact (mul_le_of_le_one_right r.2 (pow_le_one₀ (by norm_num) (by norm_num))).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨1, ⟨hrad, zero_lt_one, fun {t} ht ↦ ?_⟩⟩
  have ht' : |t| < 1 := by
    simpa [mem_eball_zero_iff, ← ofReal_norm] using ht
  have hs := hsum t ht'
  simp_rw [qianalytic_diag_smul] at hs
  simpa [ContinuousMultilinearMap.mkPiRing_apply] using hs

private theorem qinoflat_comp_hasSum {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → E} {g : E → F} (hg : AnalyticOnNhd ℝ g Set.univ) {b y : X}
    (hf : AnalyticOnNhd ℝ (fun t : ℝ ↦ f (b + t • y)) univ)
    {P : FormalMultilinearSeries ℝ (X) E} {Q : FormalMultilinearSeries ℝ E F}
    (hQ : HasFPowerSeriesAt g Q (f b))
    (hPyAt : HasFPowerSeriesAt (fun t : ℝ ↦ f (b + t • y))
      (fun k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (P k (fun _ ↦ y))) 0)
    (C : ℝ) (hbound : ∀ n, ‖(Q.comp P) n (fun _ ↦ y)‖ ≤ C * (1 / 2) ^ n) :
    HasSum (fun n ↦ (Q.comp P) n (fun _ ↦ y)) (g (f (b + y))) := by
  let line := fun t : ℝ ↦ f (b + t • y)
  let Py : FormalMultilinearSeries ℝ ℝ E := fun k ↦
    ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (P k (fun _ ↦ y))
  have hcomp : HasFPowerSeriesAt (g ∘ line) (Q.comp Py) 0 :=
    (show HasFPowerSeriesAt g Q (line 0) by simpa [line] using hQ).comp hPyAt
  have hsame (n : ℕ) : (Q.comp Py).coeff n = (Q.comp P) n (fun _ ↦ y) := by
    unfold FormalMultilinearSeries.coeff FormalMultilinearSeries.comp
    simp only [sum_apply, FormalMultilinearSeries.compAlongComposition_apply]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    funext i
    simp [FormalMultilinearSeries.applyComposition, Py, Function.comp_def]
  have hradius : (2 : ℝ≥0∞) ≤ (Q.comp Py).radius := by
    refine (Q.comp Py).le_radius_of_bound C (r := 2) fun n ↦ ?_
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, hsame]
    calc
      _ ≤ (C * (1 / 2) ^ n) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (hbound n) (by positivity)
      _ = C := by rw [mul_assoc, ← mul_pow]; norm_num
  have hline : AnalyticOnNhd ℝ (g ∘ line) univ := fun t _ ↦
    (hg (line t) (mem_univ _)).comp (hf t (mem_univ _))
  have hn : (g ∘ line) =ᶠ[𝓝 0] (Q.comp Py).sum := by
    obtain ⟨s, hs⟩ := hcomp
    filter_upwards [eball_mem_nhds 0 hs.r_pos] with t ht
    simpa [FormalMultilinearSeries.sum] using (hs.hasSum ht).tsum_eq.symm
  have he := (hline.mono (subset_univ (ball (0 : ℝ) 2))).eqOn_of_preconnected_of_eventuallyEq
    (fun t ht ↦ (Q.comp Py).analyticOnNhd t
      ((mem_eball_zero_iff.2 (lt_of_lt_of_le (by simpa [← ofReal_norm] using ht) hradius))))
    (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) hn (x := 1) (by norm_num)
  have hsum := (Q.comp Py).hasSum (x := 1) (lt_of_lt_of_le (by norm_num) hradius)
  have hh : HasSum (fun n ↦ (Q.comp P) n (fun _ ↦ y)) (g (line 1)) := by
    change HasSum _ ((g ∘ line) 1)
    rw [he]
    change HasSum (fun n ↦ (Q.comp Py).coeff n) _ at hsum
    simpa only [hsame] using hsum
  simpa [line] using hh

private theorem qinoflat_comp_local {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → E} {g : E → F}
    (hf : ∀ b : X, ∃ U ∈ 𝓝 b, ∃ P : FormalMultilinearSeries ℝ X E, ∀ b' ∈ U,
      Summable (fun k ↦ ‖P k (fun _ ↦ b' - b)‖) ∧ HasSum (fun k ↦ P k (fun _ ↦ b' - b)) (f b'))
    (hfline : ∀ b y : X, AnalyticOnNhd ℝ (fun t : ℝ ↦ f (b + t • y)) univ)
    (hg : AnalyticOnNhd ℝ g univ) (b : X) :
    ∃ U ∈ 𝓝 b, ∃ P : FormalMultilinearSeries ℝ X F, ∀ b' ∈ U,
      Summable (fun k ↦ ‖P k (fun _ ↦ b' - b)‖) ∧ HasSum (fun k ↦ P k (fun _ ↦ b' - b)) (g (f b')) := by
  obtain ⟨U, hU, P, hP⟩ := hf b
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hmem {y : X} (hy : ‖y‖ < ε) : b + y ∈ U := by
    apply hball
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hsum (y : X) (hy : ‖y‖ < ε) :
      Summable (fun k ↦ ‖P k (fun _ ↦ y)‖) := by
    simpa only [add_sub_cancel_left] using (hP _ (hmem hy)).1
  obtain ⟨ρ, hρ, m, hm⟩ :=
    @qianalytic_geom_bound (X) E _ _ _ _ _ P ε hε hsum
  obtain ⟨Q, hQ⟩ := hg (f b) (mem_univ _)
  obtain ⟨s, hs⟩ := hQ
  obtain ⟨r, hr, hrQ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs.radius_pos
  obtain ⟨C, hC, hCQ⟩ := Q.norm_mul_pow_le_of_lt_radius hrQ
  obtain ⟨δ, hδ, hδε, hsmall⟩ := qinoflat_shrink_diag P hε hρ hm r (ENNReal.coe_pos.1 hr)
  refine ⟨ball b δ, ball_mem_nhds _ hδ, Q.comp P, fun b' hb' ↦ ?_⟩
  let y := b' - b
  have hy : ‖y‖ < δ := by simpa [y, mem_ball, dist_eq_norm] using hb'
  have hPy := hsmall y hy
  have hbound := qinoflat_comp_diag P Q y r C hC.le hCQ hPy
  refine ⟨(summable_geometric_two.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound, ?_⟩
  have hx := qinoflat_comp_hasSum hg (hfline b y) hs.hasFPowerSeriesAt (P := P)
    (qinoflat_lineAt (f := f) (b := b) (y := y) P r hPy fun t ht ↦ by
      have hbty : b + t • y ∈ U := by
        apply hmem
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg y) ht.le).trans_lt
          (hy.trans_le (hδε.trans (by linarith)))
      simpa only [add_sub_cancel_left] using (hP _ hbty).2)
    C hbound
  have hby : b + y = b' := by dsimp [y]; abel
  rwa [hby] at hx


/-- Postcomposition by an everywhere analytic function preserves the absolute local
series in the definition. The coefficient estimates use only the diagonals of the inner series, and
the sum is identified on each real line. -/
theorem qinoflat_isRealAnalytic_comp {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : SkewC2 d → E} {g : E → F} (hf : IsRealAnalytic f)
    (hg : AnalyticOnNhd ℝ g Set.univ) : IsRealAnalytic (g ∘ f) := by
  have hl := @qianalytic_line d E _ _ _ f hf
  unfold IsRealAnalytic at hf ⊢
  intro b
  have hh := qinoflat_comp_local (X := SkewC2 d) (f := f) (g := g)
  exact hh hf hl hg b

end QuenchedIntermittency.Flat
