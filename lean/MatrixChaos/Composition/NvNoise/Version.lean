module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Fields.Smooth.GaussianVersion
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-! # Continuous versions of isonormal evaluations of a profile in time and space

Adapted from the `Fields/Smooth/GaussianVersion` moment bound: a profile `G : ℝ≥0 → ℝ^d → H` with
`‖G p - G p'‖² ≲ |u - u'| + |x - x'|` locally has an isonormal evaluation with a version continuous
in `(u, x)`, by Kolmogorov on `ℝ^(1+d)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.NvNoise

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- Gaussian moments of an isonormal evaluation. -/
theorem isonormal_lintegral_rpow (hW : IsGaussianProcess W P) (hmean : ∀ h, ∫ ω, W h ω ∂P = 0)
    (hcov : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ h, ∫⁻ ω, ‖W h ω‖ₑ ^ p ∂P = C * ‖h‖ₑ ^ p := by
  let C := ∫⁻ r : ℝ, ‖r‖ₑ ^ p ∂gaussianReal 0 1
  have hmem : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top
  have hC : C ≠ ∞ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hmem
    simpa only [ENNReal.toReal_ofReal hp.le, id_eq] using this.ne
  refine ⟨C.toNNReal, fun h => ?_⟩
  have hlaw := (hW.hasGaussianLaw_eval h).map_eq_gaussianReal
  have hvar : Var[W h; P] = ‖h‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (hW.aemeasurable h) (hmean h)]
    simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using hcov h h
  have hlaw' : P.map (W h) = (gaussianReal 0 1).map (fun r => ‖h‖ * r) := by
    rw [hlaw, hmean h, hvar, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.coe_toNNReal _ (sq_nonneg _)
  rw [← lintegral_map' (f := fun r : ℝ => ‖r‖ₑ ^ p) (by fun_prop) (hW.aemeasurable h), hlaw',
    lintegral_map (by fun_prop) (by fun_prop), ENNReal.coe_toNNReal hC]
  simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le, enorm_norm]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm]

theorem isonormal_sub (hlin : ∀ (a : ℝ) h k, W (a • h + k) =ᵐ[P] fun ω => a * W h ω + W k ω)
    (h k : H) : W (h - k) =ᵐ[P] fun ω => W h ω - W k ω := by
  filter_upwards [hlin (-1) k h] with ω hω
  rw [neg_one_smul, neg_add_eq_sub] at hω
  rw [hω]
  ring

variable {d : ℕ}

/-- Kolmogorov in `(u, x) ∈ ℝ^(1+d)`: the evaluations of a profile that is locally
`1/2`-Hölder in `u` and Lipschitz in `x` have a version jointly continuous in `(u, x)`. -/
theorem exists_continuous_version_time_space [IsProbabilityMeasure P]
    (hm : ∀ h, Measurable (W h)) (hW : IsGaussianProcess W P)
    (hmean : ∀ h, ∫ ω, W h ω ∂P = 0) (hcov : ∀ h k, ∫ ω, W h ω * W k ω ∂P = ⟪h, k⟫_ℝ)
    (hlin : ∀ (a : ℝ) h k, W (a • h + k) =ᵐ[P] fun ω => a * W h ω + W k ω)
    {G : ℝ≥0 → EuclideanSpace ℝ (Fin d) → H}
    (hG : ∀ Λ : ℝ≥0, ∃ C : ℝ≥0, ∀ u u' x x', u ≤ Λ → u' ≤ Λ → ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ‖G u x - G u' x'‖ ^ 2 ≤ C * (|(u : ℝ) - u'| + ‖x - x'‖)) :
    ∃ Y : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ, (∀ u x, Measurable (Y u x)) ∧
      (∀ ω, Continuous fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => Y q.1 q.2 ω) ∧ ∀ u x, Y u x =ᵐ[P] W (G u x) := by
  let σ (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ≥0 := (y 0).toNNReal
  let ξ (y : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => y i.succ
  have hσ (y y' : EuclideanSpace ℝ (Fin (d + 1))) : |(σ y : ℝ) - σ y'| ≤ ‖y - y'‖ := by
    have h1 : |(σ y : ℝ) - σ y'| ≤ |y 0 - y' 0| := by
      simpa only [σ, Real.coe_toNNReal'] using abs_max_sub_max_le_abs (y 0) (y' 0) 0
    exact h1.trans (by simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (y - y') 0)
  have hξ (y y' : EuclideanSpace ℝ (Fin (d + 1))) : ‖ξ y - ξ y'‖ ≤ ‖y - y'‖ := by
    simp only [EuclideanSpace.norm_eq, ξ]
    refine Real.sqrt_le_sqrt ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, le_add_iff_nonneg_left,
      sq_nonneg]
  have hσR (y : EuclideanSpace ℝ (Fin (d + 1))) : (σ y : ℝ) ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y 0
    rw [Real.norm_eq_abs] at this
    exact (Real.coe_toNNReal' _).trans_le (max_le (le_abs_self _) (abs_nonneg _) |>.trans this)
  have hξR (y : EuclideanSpace ℝ (Fin (d + 1))) : ‖ξ y‖ ≤ ‖y‖ := by
    simpa only [sub_zero, norm_zero, show ξ 0 = 0 from rfl] using hξ y 0
  let p : ℝ := 2 * ((d : ℝ) + 2)
  let q : ℝ := (d : ℝ) + 2
  have hq : ((d + 1 : ℕ) : ℝ) < q := by simp only [q, Nat.cast_add, Nat.cast_one]; linarith
  have hp : 0 < p := by positivity
  obtain ⟨K, hK⟩ := isonormal_lintegral_rpow hW hmean hcov hp
  have hmom : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin (d + 1)), ‖y‖ ≤ R →
      ∀ y' : EuclideanSpace ℝ (Fin (d + 1)), ‖y'‖ ≤ R →
      ∫⁻ ω, ‖W (G (σ y) (ξ y)) ω - W (G (σ y') (ξ y')) ω‖ₑ ^ p ∂P ≤ M * edist y y' ^ q := by
    intro R
    obtain ⟨C, hC⟩ := hG R
    refine ⟨K * (2 * C) ^ q, fun y hy y' hy' => ?_⟩
    have hδ : ‖G (σ y) (ξ y) - G (σ y') (ξ y')‖ₑ ^ 2 ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * edist y y' := by
      have h := hC (σ y) (σ y') (ξ y) (ξ y') ((NNReal.coe_le_coe.1 ((hσR y).trans hy)))
        (NNReal.coe_le_coe.1 ((hσR y').trans hy')) ((hξR y).trans hy) ((hξR y').trans hy')
      have h2 : ‖G (σ y) (ξ y) - G (σ y') (ξ y')‖ ^ 2 ≤ (2 * C : ℝ≥0) * ‖y - y'‖ := by
        refine h.trans ?_
        push_cast
        nlinarith [hσ y y', hξ y y', C.coe_nonneg]
      rw [edist_dist, dist_eq_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h2
    calc ∫⁻ ω, ‖W (G (σ y) (ξ y)) ω - W (G (σ y') (ξ y')) ω‖ₑ ^ p ∂P
        = ∫⁻ ω, ‖W (G (σ y) (ξ y) - G (σ y') (ξ y')) ω‖ₑ ^ p ∂P :=
          lintegral_congr_ae ((isonormal_sub hlin _ _).mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
      _ = K * ‖G (σ y) (ξ y) - G (σ y') (ξ y')‖ₑ ^ p := hK _
      _ ≤ K * (((2 * C : ℝ≥0) * edist y y') ^ q) := by
          gcongr
          calc _ = (‖G (σ y) (ξ y) - G (σ y') (ξ y')‖ₑ ^ 2) ^ q := by
                rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num [p, q]
            _ ≤ _ := ENNReal.rpow_le_rpow hδ (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_mul, mul_assoc]
  obtain ⟨Z, hZm, hZc, hZa⟩ := Kolmogorov.exists_continuous_modification_euclidean
    (P := P) (X := fun y ω => W (G (σ y) (ξ y)) ω) (fun y => hm _) hp hq (by
      intro R
      obtain ⟨M, hM⟩ := hmom R
      exact ⟨M, hM⟩)
  let e (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (Fin.cons (u : ℝ) x.ofLp)
  have he : Continuous fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => e q.1 q.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact NNReal.continuous_coe.comp continuous_fst
    · simp only [Fin.cons_succ]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hσe (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : σ (e u x) = u := by
    simp [σ, e]
  have hξe (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ξ (e u x) = x := by
    ext i; simp [ξ, e]
  refine ⟨fun u x ω => Z (e u x) ω, fun u x => ?_, fun ω => (hZc ω).comp he, fun u x => ?_⟩
  · exact hZm.comp (measurable_id.prodMk measurable_const)
  · simpa only [hσe, hξe] using hZa (e u x)

end MatrixChaos.NvNoise
