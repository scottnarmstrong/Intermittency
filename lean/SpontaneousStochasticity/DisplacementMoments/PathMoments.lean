module

public import SpontaneousStochasticity.AnnealedMoments.Tail
import SpontaneousStochasticity.AnnealedMoments.Scale
import Algsuperdiff.Section5.Provider.PthMomentProcessTail

/-! # Quenched path moments from confinement exits -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open Algsuperdiff.Section5.Support Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

private theorem confinement_euclideanNorm_lt {d : ℕ} (hd : 0 < d) {x : Vec d} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ openCube 0 r) : euclideanNorm x < Real.sqrt d * (r / 2) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : (euclideanNorm x) ^ 2 < (d : ℝ) * (r / 2) ^ 2 := by
    rw [euclideanNorm_sq, vecNormSq, vecDot]
    calc
      _ < ∑ _ : Fin d, (r / 2) ^ (2 : ℕ) := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have hi := hx i (mem_univ i)
        change (0 : ℝ) - r / 2 < x i ∧ x i < 0 + r / 2 at hi
        have hb : |x i| < r / 2 := abs_lt.mpr (by simpa only [zero_sub, zero_add] using hi)
        rw [← sq, ← sq_abs]
        exact pow_lt_pow_left₀ hb (abs_nonneg _) (by norm_num)
      _ = _ := by simp
  by_contra! h
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt d * (r / 2)) h 2
  rw [mul_pow, Real.sq_sqrt hdR.le] at hsq
  exact (not_lt_of_ge hsq) hs

/-- The spatial norm on the closure of a centered confinement cube. -/
theorem confinement_euclideanNorm_le_of_mem_closure {d : ℕ} (hd : 0 < d) {x : Vec d}
    {r : ℝ} (hr : 0 < r) (hx : x ∈ closure (openCube 0 r)) :
    euclideanNorm x ≤ Real.sqrt d * (r / 2) := by
  have hcont : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm vecNormSq vecDot
    exact Real.continuous_sqrt.comp
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i)))
  exact closure_minimal (fun _ hy => (confinement_euclideanNorm_lt hd hr hy).le)
    (isClosed_le hcont continuous_const) hx

/-- The bounds at every larger confinement cube imply quenched path moment
bounds, including integrability, at the selected radius. -/
theorem confinement_path_moment {d : ℕ} (hd : 0 < d)
    {nu cstar gamma c : ℝ} (hnu : 0 < nu) (hcstar : 0 < cstar)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hgc : gamma ≤ cstar) (hc : 0 < c)
    {t : NNReal} (ht : 0 < t) (m : ℤ)
    (hm : intrinsicScale nu cstar gamma (t : ℝ) ≤ (3 : ℝ) ^ m)
    (F : PathLaw d)
    (hexit : ∀ k ≥ m, F.toMeasure {w |
        ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ k)) w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (-c * displacementMinScale nu cstar gamma (t : ℝ) k)))
    (p : ℝ) (hp : 1 ≤ p) :
    let A := (3 / 2 : ℝ) * max 1 ((min c 1) * Real.log 2)⁻¹
    Integrable (fun w => euclideanNorm (w t) ^ p) F.toMeasure ∧
      (∫ w, euclideanNorm (w t) ^ p ∂F.toMeasure) ≤
        (6 * p * (A * (3 : ℝ) ^ m) * Real.sqrt d) ^ p := by
  intro A
  let R : ℝ := (3 : ℝ) ^ m
  have hR : 0 < R := by dsimp only [R]; positivity
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  let Z := fun w : ContinuousPath (Vec d) => euclideanNorm (w t) / Real.sqrt d
  have hZm : Measurable Z :=
    (AnnealedMoments.continuous_annealed_displacement t).measurable.div_const _
  have hZ0 (w : ContinuousPath (Vec d)) : 0 ≤ Z w :=
    div_nonneg (euclideanNorm_nonneg _) hs.le
  let a := min c 1
  have ha : 0 < a := lt_min hc zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have htail (k : ℤ) (hk : R ≤ (3 : ℝ) ^ k) :
      F.toMeasure.real {w | (1 / 2 : ℝ) * (3 : ℝ) ^ k ≤ Z w} ≤
        Real.exp (-a * (((3 : ℝ) ^ k / R) ^ (2 : ℕ))) := by
    have hmk : m ≤ k := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hk
    have hsub : {w | (1 / 2 : ℝ) * (3 : ℝ) ^ k ≤ Z w} ⊆
        {w : ContinuousPath (Vec d) |
          ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ k)) w ≤ (t : ℝ≥0∞)} := by
      intro w hw
      by_contra! h
      have hwQ := ContinuousPath.mem_of_lt_exitTime (openCube 0 ((3 : ℝ) ^ k)) w t (lt_of_not_ge h)
      have hn := confinement_euclideanNorm_lt hd (by positivity) hwQ
      have hZ := (div_lt_iff₀ hs).mpr (show euclideanNorm (w t) <
          (1 / 2 : ℝ) * (3 : ℝ) ^ k * Real.sqrt d by
        convert hn using 1
        ring)
      exact (not_lt_of_ge hw) hZ
    have hsq := AnnealedMoments.sq_ratio_le_displacementMinScale hnu hcstar hg hgc ht k (hm.trans hk)
    have hsq' : ((3 : ℝ) ^ k / R) ^ (2 : ℕ) ≤ displacementMinScale nu cstar gamma (t : ℝ) k :=
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity)
        (intrinsicScale_pos hnu hcstar hg.1 ht) hm) 2).trans hsq
    have hbound := (measure_mono hsub).trans (hexit k hmk)
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans ?_
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul (min_le_left _ _) hsq' (sq_nonneg _) hc.le
  obtain ⟨hZint, hZbound⟩ :=
    Algsuperdiff.Section5.Provider.integral_rpow_le_of_triadic_sq_tail
      F.toMeasure hZm.aemeasurable (Filter.Eventually.of_forall hZ0) hR ha ha1 hp htail
  have hscale (w : ContinuousPath (Vec d)) :
      euclideanNorm (w t) ^ p = Real.sqrt d ^ p * Z w ^ p := by
    rw [← Real.mul_rpow hs.le (hZ0 w)]
    dsimp only [Z]
    rw [mul_div_cancel₀ _ hs.ne']
  simp_rw [hscale]
  refine ⟨hZint.const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ Real.sqrt d ^ p * (6 * p * (A * R)) ^ p :=
      mul_le_mul_of_nonneg_left hZbound (Real.rpow_nonneg hs.le _)
    _ = _ := by
      rw [← Real.mul_rpow hs.le (by dsimp only [A]; positivity)]
      congr 1
      ring

/-- The selected exit exponent gives the required rare-event probability. -/
theorem confinement_exit_probability_le {d : ℕ} {gamma b c : ℝ} (hg : 0 < gamma)
    (hg1 : gamma < 1) (hlog : 100 * |Real.log gamma| ≤ c * b)
    {F : PathLaw d} {U : Set (Vec d)} {t : NNReal}
    (hexit : F.toMeasure {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (-c * b))) :
    F.toMeasure {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (gamma ^ (100 : ℕ)) := by
  refine hexit.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hg]
  rw [abs_of_neg (Real.log_neg hg hg1)] at hlog
  exact Real.exp_le_exp.mpr (by push_cast; linarith only [hlog])

end SpontaneousStochasticity.DisplacementMoments
