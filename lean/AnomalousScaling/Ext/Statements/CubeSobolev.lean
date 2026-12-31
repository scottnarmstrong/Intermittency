module

public import Homogenization.Multiscale.NormalizedNorms
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The Sobolev inequality on a cube for smooth functions

For `g ∈ C¹(ℝ^d)`, `1 ≤ p < d` and a triadic cube `Q` of side `ℓ`, the normalized norms satisfy
`‖g‖_{L^{pd/(d-p)}(Q)} ≤ ‖|g| + γ ℓ |∇g|‖_{L^p(Q)}` with `γ = p(d-1)/(d-p)`. The proof is the one of
Gagliardo and Nirenberg: `|g(x)|` is at most the mean of `|g| + ℓ |∂_i g|` over the segment of `Q`
through `x` in the direction `i`, and the grid-lines lemma of Mathlib bounds the product over `i`.
The exponent `p = 1` is included.
-/

public section

open MeasureTheory Homogenization Set
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The normalized measure of the side `i` of the cube. -/
private noncomputable def sideMeasure (Q : TriadicCube d) (i : Fin d) : Measure ℝ :=
  ENNReal.ofReal (cubeScaleFactor Q)⁻¹ • volume.restrict
    (Ico (((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q)
      (((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q))

private instance (Q : TriadicCube d) (i : Fin d) : IsFiniteMeasure (sideMeasure Q i) := by
  have : IsFiniteMeasure (volume.restrict
    (Ico (((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q)
      (((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q))) :=
    isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem sideMeasure_univ (Q : TriadicCube d) (i : Fin d) :
    sideMeasure Q i univ = 1 := by
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  rw [sideMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show ((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q -
    ((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q = cubeScaleFactor Q by ring,
    inv_mul_cancel₀ hQ.ne', ENNReal.ofReal_one]

private theorem pi_sideMeasure (Q : TriadicCube d) :
    Measure.pi (sideMeasure Q) = normalizedCubeMeasure Q := by
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [sideMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    normalizedCubeMeasure, Measure.smul_apply, cubeMeasure,
    Measure.restrict_apply (MeasurableSet.univ_pi hs), cubeSet_eq_pi_Ico, ← pi_inter_distrib,
    volume_pi_pi, smul_eq_mul, cubeVolume_eq_scaleFactor_pow, ← inv_pow,
    ENNReal.ofReal_pow (by positivity)]

/-- On an interval, a `C¹` function is at most the mean of `|h| + ℓ |h'|`. -/
private theorem enorm_le_lintegral_sideMeasure (Q : TriadicCube d) (i : Fin d) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) {x : ℝ}
    (hx : x ∈ Ico (((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q)
      (((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q)) :
    ‖h x‖ₑ ≤ ∫⁻ y, ‖h y‖ₑ + ENNReal.ofReal (cubeScaleFactor Q) * ‖deriv h y‖ₑ
      ∂sideMeasure Q i := by
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  set I := Ico (((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q)
      (((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q) with hI
  have hosc : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b →
      ‖h b - h a‖ₑ ≤ ∫⁻ y in I, ‖deriv h y‖ₑ := fun ha hb hab ↦
    (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hh.contDiffOn hab).trans
      (lintegral_mono_set fun z hz ↦ ⟨ha.1.trans hz.1, hz.2.trans_lt hb.2⟩)
  have hpt : ∀ y ∈ I, ‖h x‖ₑ ≤ ‖h y‖ₑ + ∫⁻ y in I, ‖deriv h y‖ₑ := by
    intro y hy
    have hd : ‖h x - h y‖ₑ ≤ ∫⁻ y in I, ‖deriv h y‖ₑ := by
      rcases le_total y x with hyx | hxy
      · exact hosc hy hx hyx
      · rw [← enorm_neg, neg_sub]
        exact hosc hx hy hxy
    calc ‖h x‖ₑ = ‖h y + (h x - h y)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖h y‖ₑ + ‖h x - h y‖ₑ := enorm_add_le _ _
      _ ≤ _ := by gcongr
  have hscale : ∫⁻ y in I, ‖deriv h y‖ₑ =
      ∫⁻ y, ENNReal.ofReal (cubeScaleFactor Q) * ‖deriv h y‖ₑ ∂sideMeasure Q i := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sideMeasure, lintegral_smul_measure,
      smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hQ.le, mul_inv_cancel₀ hQ.ne',
      ENNReal.ofReal_one, one_mul]
  have hm : Measurable fun y ↦ ‖h y‖ₑ := hh.continuous.measurable.enorm
  have hae : ∀ᵐ y ∂sideMeasure Q i, y ∈ I :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ico) _
  rw [lintegral_add_left hm, ← hscale]
  generalize ∫⁻ y in I, ‖deriv h y‖ₑ = D at hpt
  calc ‖h x‖ₑ = ∫⁻ _, ‖h x‖ₑ ∂sideMeasure Q i := by
        rw [lintegral_const, sideMeasure_univ, mul_one]
    _ ≤ ∫⁻ y, (‖h y‖ₑ + D) ∂sideMeasure Q i := lintegral_mono_ae (hae.mono hpt)
    _ = _ := by rw [lintegral_add_left hm, lintegral_const, sideMeasure_univ, mul_one]

/-- The case `p = 1`. -/
private theorem lintegral_enorm_rpow_le (Q : TriadicCube d) (hd : 2 ≤ d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) :
    ∫⁻ x, ‖g x‖ₑ ^ ((d : ℝ) / (d - 1)) ∂normalizedCubeMeasure Q ≤
      (∫⁻ x, ‖g x‖ₑ + ENNReal.ofReal (cubeScaleFactor Q) * ‖fderiv ℝ g x‖ₑ
        ∂normalizedCubeMeasure Q) ^ ((d : ℝ) / (d - 1)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  set G : Vec d → ℝ≥0∞ := fun x ↦
    ‖g x‖ₑ + ENNReal.ofReal (cubeScaleFactor Q) * ‖fderiv ℝ g x‖ₑ with hG
  have hGm : Measurable G := hg.continuous.measurable.enorm.add
    ((hg.continuous_fderiv one_ne_zero).measurable.enorm.const_mul _)
  have hconj : Real.HolderConjugate (Fintype.card (Fin d)) ((d : ℝ) / (d - 1)) := by
    rw [Fintype.card_fin]
    exact Real.HolderConjugate.conjExponent hd1
  have hline : ∀ x ∈ cubeSet Q, ∀ i, ‖g x‖ₑ ≤
      ∫⁻ t, G (Function.update x i t) ∂sideMeasure Q i := by
    intro x hx i
    have hupd : ContDiff ℝ 1 fun t : ℝ ↦ Function.update x i t := contDiff_update 1 x i
    have h := enorm_le_lintegral_sideMeasure Q i (hg.comp hupd) (hx i)
    simp only [Function.comp_def, Function.update_eq_self] at h
    refine h.trans (lintegral_mono fun t ↦ ?_)
    have hder : HasDerivAt (fun t ↦ g (Function.update x i t))
        (fderiv ℝ g (Function.update x i t) (Pi.single i 1)) t :=
      ((hg.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)
    rw [hder.deriv]
    simp only [hG]
    gcongr
    refine (ContinuousLinearMap.le_opENorm _ _).trans (le_of_eq ?_)
    rw [← ofReal_norm (Pi.single i (1 : ℝ) : Fin d → ℝ), Pi.norm_single, norm_one,
      ENNReal.ofReal_one, mul_one]
  have hae : ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ cubeSet Q :=
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cubeSet Q)) _
  have h := lintegral_prod_lintegral_pow_le (sideMeasure Q) hconj hGm
  rw [pi_sideMeasure] at h
  refine (lintegral_mono_ae (hae.mono fun x hx ↦ ?_)).trans h
  calc ‖g x‖ₑ ^ ((d : ℝ) / (d - 1))
      = ∏ _i : Fin d, ‖g x‖ₑ ^ ((1 : ℝ) / (Fintype.card (Fin d) - 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_mul_natCast]
        congr 1
        ring
    _ ≤ _ := by
        have : (0 : ℝ) ≤ 1 / (Fintype.card (Fin d) - 1) := by
          rw [Fintype.card_fin]
          exact one_div_nonneg.2 (by linarith)
        exact Finset.prod_le_prod fun i _ ↦ ENNReal.rpow_le_rpow (hline x hx i) this

/-- The case `p = 1` for the power `|g|^γ`. -/
private theorem lintegral_enorm_rpow_mul_le (Q : TriadicCube d) (hd : 2 ≤ d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∫⁻ x, ‖g x‖ₑ ^ (γ * (d / (d - 1))) ∂normalizedCubeMeasure Q ≤
      (∫⁻ x, ‖g x‖ₑ ^ (γ - 1) *
        (‖g x‖ₑ + ENNReal.ofReal (γ * cubeScaleFactor Q) * ‖fderiv ℝ g x‖ₑ)
        ∂normalizedCubeMeasure Q) ^ ((d : ℝ) / (d - 1)) := by
  have hγ0 : 0 < γ := by linarith
  rcases hγ.eq_or_lt with rfl | hγ1
  · simpa using lintegral_enorm_rpow_le Q hd hg
  have hen : ∀ x, ‖‖g x‖ ^ γ‖ₑ = ‖g x‖ₑ ^ γ := fun x ↦ by
    rw [Real.enorm_of_nonneg (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hγ0.le, ofReal_norm]
  have h := lintegral_enorm_rpow_le Q hd (hg.norm_rpow hγ1)
  simp only [hen, ← ENNReal.rpow_mul] at h
  refine h.trans (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) ?_)
  · have hf : ‖fderiv ℝ (fun x ↦ ‖g x‖ ^ γ) x‖ₑ ≤
        ENNReal.ofReal γ * ‖g x‖ₑ ^ (γ - 1) * ‖fderiv ℝ g x‖ₑ := by
      have := enorm_fderiv_norm_rpow_le (hg.differentiable one_ne_zero) (x := x)
        (p := ⟨γ, hγ0.le⟩) hγ1
      refine this.trans (le_of_eq ?_)
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hγ0.le]
      rfl
    have h1 : ‖g x‖ₑ ^ γ = ‖g x‖ₑ ^ (γ - 1) * ‖g x‖ₑ := by
      conv_rhs => rw [← ENNReal.rpow_one ‖g x‖ₑ, ← ENNReal.rpow_mul, one_mul]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
    calc ‖g x‖ₑ ^ γ + ENNReal.ofReal (cubeScaleFactor Q) * ‖fderiv ℝ (fun x ↦ ‖g x‖ ^ γ) x‖ₑ
        ≤ ‖g x‖ₑ ^ (γ - 1) * ‖g x‖ₑ + ENNReal.ofReal (cubeScaleFactor Q) *
          (ENNReal.ofReal γ * ‖g x‖ₑ ^ (γ - 1) * ‖fderiv ℝ g x‖ₑ) := by rw [h1]; gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul hγ0.le]
          ring
  · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by linarith)

/-- **The Sobolev inequality on a cube**, `1 ≤ p < d`, for a `C¹` function. All norms are
normalized and `‖∇g‖` is the operator norm of the derivative. -/
theorem lintegral_enorm_rpow_sobolev_le (Q : TriadicCube d) {p : ℝ} (hp : 1 ≤ p) (hpd : p < d)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫⁻ x, ‖g x‖ₑ ^ (p * d / (d - p)) ∂normalizedCubeMeasure Q) ^ (1 / (p * d / (d - p))) ≤
      (∫⁻ x, (‖g x‖ₑ + ENNReal.ofReal (p * (d - 1) / (d - p) * cubeScaleFactor Q) *
        ‖fderiv ℝ g x‖ₑ) ^ p ∂normalizedCubeMeasure Q) ^ (1 / p) := by
  have hd1 : (1 : ℝ) < d := hp.trans_lt hpd
  have hd : 2 ≤ d := by exact_mod_cast hd1
  have hp0 : 0 < p := by linarith
  have hdp : 0 < (d : ℝ) - p := by linarith
  have hd0 : 0 < (d : ℝ) - 1 := by linarith
  set γ := p * (d - 1) / (d - p) with hγdef
  set q := p * d / (d - p) with hq
  have hq0 : 0 < q := by positivity
  have hγ : 1 ≤ γ := by
    rw [hγdef, one_le_div hdp]
    nlinarith
  have hγq : γ * (d / (d - 1)) = q := by
    rw [hγdef, hq]
    field_simp
  have hγ1 : γ - 1 = q * (1 - 1 / p) := by
    rw [hγdef, hq]
    field_simp
    ring
  set A := ∫⁻ x, ‖g x‖ₑ ^ q ∂normalizedCubeMeasure Q with hA
  set H : Vec d → ℝ≥0∞ := fun x ↦
    ‖g x‖ₑ + ENNReal.ofReal (γ * cubeScaleFactor Q) * ‖fderiv ℝ g x‖ₑ with hH
  set B := ∫⁻ x, H x ^ p ∂normalizedCubeMeasure Q
  have hHm : Measurable H := hg.continuous.measurable.enorm.add
    ((hg.continuous_fderiv one_ne_zero).measurable.enorm.const_mul _)
  have hmain := lintegral_enorm_rpow_mul_le Q hd hg hγ
  rw [hγq] at hmain
  have hhol : ∫⁻ x, ‖g x‖ₑ ^ (γ - 1) * H x ∂normalizedCubeMeasure Q ≤
      A ^ (1 - 1 / p) * B ^ (1 / p) := by
    have h1p : 1 / p ≤ 1 := (div_le_one hp0).2 hp
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := normalizedCubeMeasure Q)
      (f := fun x ↦ ‖g x‖ₑ ^ q) (g := fun x ↦ H x ^ p) (p := 1 - 1 / p) (q := 1 / p)
      (hg.continuous.measurable.enorm.pow_const q).aemeasurable (hHm.pow_const p).aemeasurable
      (by linarith) (by positivity) (by ring)
    simpa only [← ENNReal.rpow_mul, ← hγ1, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using h
  have hAtop : A ≠ ∞ := by
    obtain ⟨M, hM⟩ := (isBounded_cubeSet Q).isCompact_closure.exists_bound_of_continuousOn
      hg.continuous.continuousOn
    have : IsProbabilityMeasure (normalizedCubeMeasure Q) :=
      ⟨normalizedCubeMeasure_apply_univ Q⟩
    have hae : ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ cubeSet Q :=
      Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cubeSet Q)) _
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal M ^ q) (by finiteness) ?_
    calc A ≤ ∫⁻ _, ENNReal.ofReal M ^ q ∂normalizedCubeMeasure Q := by
          refine lintegral_mono_ae (hae.mono fun x hx ↦ ?_)
          rw [← ofReal_norm]
          gcongr
          exact hM x (subset_closure hx)
      _ = _ := by simp
  rcases eq_or_ne A 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  have h2 : A ^ ((d - 1 : ℝ) / d) ≤ A ^ (1 - 1 / p) * B ^ (1 / p) := by
    have h := ENNReal.rpow_le_rpow (hmain.trans (ENNReal.rpow_le_rpow hhol (by positivity)))
      (show 0 ≤ (d - 1 : ℝ) / d by positivity)
    rwa [← ENNReal.rpow_mul, show (d : ℝ) / (d - 1) * ((d - 1) / d) = 1 by field_simp,
      ENNReal.rpow_one] at h
  have hexp : 1 / q = (d - 1 : ℝ) / d - (1 - 1 / p) := by
    rw [hq]
    field_simp
    ring
  rw [hexp, ENNReal.rpow_sub _ _ h0 hAtop]
  exact ENNReal.div_le_of_le_mul' h2

end AnomalousScaling
