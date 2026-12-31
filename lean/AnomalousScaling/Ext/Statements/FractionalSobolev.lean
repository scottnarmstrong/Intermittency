module

public import AnomalousScaling.Ext.Statements.FractionalMorrey
import Homogenization.Besov.Poincare.Projection
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The fractional Poincaré-Sobolev inequality on cubes

Display (C.5) of ABK26 for `0 < s < 1`: for `1 ≤ p < d/s`, the norm of `f - (f)_Q` in `L^{p*}`, with
`p* = pd/(d - sp)`, is at most `C(s, p, d) 3^{sm} [f]_{W^{s,p}(Q)}` on every triadic cube `Q` of
scale `m`, with an explicit constant.

The theorem is stated for every `s > 0`, but for `s ≥ 1` it has no content: there the Gagliardo
seminorm is infinite unless `f` is constant almost everywhere. The case `s = 1` of (C.5), where the
seminorm is the norm of the gradient, is `exists_eLpNorm_sub_cubeAverage_le_grad` in
`AnomalousScaling.Ext.Statements.SobolevPoincare`.

The proof is a pointwise interpolation. The distance of `f(x)` to the mean over the cube of depth
`n` around `x` is at most `C 3^{-sn} g(x)`, where `g(x)` is the inner integral in the seminorm; the
distance of this mean to `(f)_Q` is at most `C 3^{(d/p-s)n} [f]`. The best `n` gives the bound
`C g(x)^{p/p*} [f]^{1-p/p*}`, and the integral of `g^p` is `[f]^p`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The constant in the fractional Poincaré-Sobolev inequality. -/
@[expose] noncomputable def fractionalSobolevConstant (d : ℕ) (s p : ℝ) : ℝ :=
  (3 : ℝ) ^ s * d ^ (s + d / p) +
    (3 : ℝ) ^ (d / p) * (2 * d) ^ (s + d / p) / ((3 : ℝ) ^ (d / p - s) - 1)

private theorem fractionalSobolevConstant_pos {s p : ℝ} (hd : (0 : ℝ) < d) (hsp : s < d / p) :
    0 < fractionalSobolevConstant d s p := by
  have hr1 : 1 < (3 : ℝ) ^ (d / p - s) := Real.one_lt_rpow (by norm_num) (by linarith)
  exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))

/-- The best choice of the depth, for real numbers. -/
private theorem le_interpolate {v a b g W s δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hW : 0 < W) (hs : 0 < s) (hsδ : s < δ)
    (h : ∀ n : ℕ, v ≤ a * (3 ^ (-s)) ^ n * g + b * ((3 ^ (δ - s)) ^ n - 1) * W) :
    v ≤ (3 ^ s * a + b) * (g ^ (1 - s / δ) * W ^ (s / δ)) := by
  have hδ : 0 < δ := hs.trans hsδ
  have hθ : 0 < 1 - s / δ := by rw [sub_pos, div_lt_one hδ]; exact hsδ
  have hθ' : 0 < s / δ := by positivity
  have h3 : (1 : ℝ) ≤ 3 ^ s := Real.one_le_rpow (by norm_num) hs.le
  rcases le_or_gt g W with hgW | hgW
  · have h0 := h 0
    simp only [pow_zero, mul_one, sub_self, mul_zero, zero_mul, add_zero] at h0
    have h1 : g ≤ g ^ (1 - s / δ) * W ^ (s / δ) := by
      calc g = g ^ (1 - s / δ) * g ^ (s / δ) := by
            rw [← Real.rpow_add_of_nonneg hg hθ.le hθ'.le, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := by gcongr
    calc v ≤ a * g := h0
      _ ≤ a * (g ^ (1 - s / δ) * W ^ (s / δ)) := by gcongr
      _ ≤ (3 ^ s * a + b) * (g ^ (1 - s / δ) * W ^ (s / δ)) := by
          gcongr
          linarith [le_mul_of_one_le_left ha h3]
  · have hg0 : 0 < g := hW.trans hgW
    set t : ℝ := g / W with ht
    have ht1 : 1 ≤ t := (one_le_div hW).2 hgW.le
    have ht0 : 0 < t := by positivity
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ht1
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hδ)
    have hgt : g = t * W := by rw [ht, div_mul_cancel₀ _ hW.ne']
    have hE : g ^ (1 - s / δ) * W ^ (s / δ) = t ^ (1 - s / δ) * W := by
      rw [hgt, Real.mul_rpow ht0.le hW.le, mul_assoc, ← Real.rpow_add hW, sub_add_cancel,
        Real.rpow_one]
    have hpow : ∀ (k : ℕ) (e : ℝ), ((3 : ℝ) ^ (δ * e)) ^ k = (((3 : ℝ) ^ δ) ^ k) ^ e := by
      intro k e
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_pow_comm (by positivity) e k
    have h1 : ((3 : ℝ) ^ (δ - s)) ^ n ≤ t ^ (1 - s / δ) := by
      rw [show δ - s = δ * (1 - s / δ) by field_simp, hpow]
      exact Real.rpow_le_rpow (by positivity) hn hθ.le
    have h2 : ((3 : ℝ) ^ (-s)) ^ n * t ≤ 3 ^ s * t ^ (1 - s / δ) := by
      have h4 : t ^ (s / δ) ≤ ((3 : ℝ) ^ s) ^ (n + 1) := by
        rw [show (3 : ℝ) ^ s = 3 ^ (δ * (s / δ)) by congr 1; field_simp, hpow]
        exact Real.rpow_le_rpow ht0.le hn'.le hθ'.le
      calc ((3 : ℝ) ^ (-s)) ^ n * t
          = ((3 : ℝ) ^ (-s)) ^ n * (t ^ (s / δ) * t ^ (1 - s / δ)) := by
            rw [← Real.rpow_add ht0, add_sub_cancel, Real.rpow_one]
        _ ≤ ((3 : ℝ) ^ (-s)) ^ n * (((3 : ℝ) ^ s) ^ (n + 1) * t ^ (1 - s / δ)) := by gcongr
        _ = 3 ^ s * t ^ (1 - s / δ) := by
            rw [Real.rpow_neg (by norm_num), pow_succ, inv_pow]
            field_simp
    rw [hE]
    calc v ≤ a * (3 ^ (-s)) ^ n * g + b * ((3 ^ (δ - s)) ^ n - 1) * W := h n
      _ = a * ((3 ^ (-s)) ^ n * t) * W + b * ((3 ^ (δ - s)) ^ n - 1) * W := by rw [hgt]; ring
      _ ≤ a * (3 ^ s * t ^ (1 - s / δ)) * W + b * (t ^ (1 - s / δ)) * W := by
          gcongr
          linarith
      _ = _ := by ring

/-- The inner integral in the seminorm. -/
private noncomputable def innerSeminorm (Q : TriadicCube d) (s p : ℝ) (f : Vec d → ℝ)
    (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ y, ‖f x - f y‖ₑ ^ p * ENNReal.ofReal (euclideanDist x y) ^ (-(d + s * p)) ∂cubeMeasure Q

private theorem aemeasurable_kernel (Q : TriadicCube d) (s p : ℝ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cubeSet Q)) :
    AEMeasurable (fun z : Vec d × Vec d ↦ ‖f z.1 - f z.2‖ₑ ^ p *
      ENNReal.ofReal (euclideanDist z.1 z.2) ^ (-(d + s * p)))
      ((normalizedCubeMeasure Q).prod (cubeMeasure Q)) := by
  have : SFinite (cubeMeasure Q) := by unfold cubeMeasure; infer_instance
  have h1 : AEMeasurable f (cubeMeasure Q) := hf.1.aemeasurable
  have h2 : AEMeasurable f (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure]
    exact h1.smul_measure _
  have hdist : Measurable fun z : Vec d × Vec d ↦ euclideanDist z.1 z.2 := by
    simp only [euclideanDist, euclideanNorm, vecNormSq, vecDot, Pi.sub_apply]
    fun_prop
  exact ((h2.comp_fst.sub h1.comp_snd).enorm.pow_const _).mul
    (hdist.ennreal_ofReal.pow_const _).aemeasurable

private theorem lintegral_innerSeminorm (Q : TriadicCube d) {s p : ℝ} (hp : 0 < p) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cubeSet Q)) :
    ∫⁻ x, innerSeminorm Q s p f x ∂normalizedCubeMeasure Q = fractionalESeminorm Q s p f ^ p := by
  have : SFinite (cubeMeasure Q) := by unfold cubeMeasure; infer_instance
  rw [fractionalESeminorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    Gagliardo.gagliardoCubeMeasure, lintegral_prod _ (aemeasurable_kernel Q s p hf)]
  rfl

/-- If the seminorm vanishes, then so does the inner integral at almost every point. -/
private theorem innerSeminorm_eq_zero (Q : TriadicCube d) {s p : ℝ} (hp : 0 < p) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cubeSet Q)) (hW : fractionalESeminorm Q s p f = 0) :
    ∀ᵐ x ∂normalizedCubeMeasure Q, innerSeminorm Q s p f x = 0 := by
  have : SFinite (cubeMeasure Q) := by unfold cubeMeasure; infer_instance
  have h := lintegral_innerSeminorm Q (s := s) hp hf
  rw [hW, ENNReal.zero_rpow_of_pos hp] at h
  exact (lintegral_eq_zero_iff' (aemeasurable_kernel Q s p hf).lintegral_prod_right').1 h

/-- The distance to the mean over a small cube. -/
private theorem enorm_sub_cubeAverage_le {Q R : TriadicCube d} {n : ℕ} {s p : ℝ} (hs : 0 < s)
    (hp : 1 ≤ p) {f : Vec d → ℝ} (hf : IntegrableOn f (cubeSet Q))
    (hR : R ∈ descendantsAtDepth Q n) {x : Vec d} (hx : x ∈ cubeSet R) :
    ‖f x - cubeAverage R f‖ₑ ≤ ENNReal.ofReal (d ^ (s + d / p) * (cubeScaleFactor Q / 3 ^ n) ^ s) *
      innerSeminorm Q s p f x ^ (1 / p) := by
  set μ := normalizedCubeMeasure R
  have : IsProbabilityMeasure μ := ⟨normalizedCubeMeasure_apply_univ R⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hQ : 0 < cubeScaleFactor Q := Gagliardo.cubeScaleFactor_pos' Q
  set l : ℝ := cubeScaleFactor Q / 3 ^ n with hl
  have hlpos : 0 < l := by positivity
  have hRl : cubeScaleFactor R = l := cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR
  have hsub := cubeSet_subset_of_mem_descendantsAtDepth hR
  have hint : Integrable f μ := by
    simp only [μ, normalizedCubeMeasure]
    exact Integrable.smul_measure (hf.mono_set hsub) ENNReal.ofReal_ne_top
  have hsp : 0 < d + s * p := by positivity
  set G : Vec d → ℝ := fun y ↦ f x - f y with hG
  have hGi : Integrable G μ := (integrable_const _).sub hint
  have hdiff : f x - cubeAverage R f = ∫ y, G y ∂μ := by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
      cubeAverage_eq_integral_normalizedCubeMeasure]
  set K : ℝ≥0∞ := ENNReal.ofReal ((d * l) ^ (d + s * p)) with hK
  have hpoint : ∀ᵐ y ∂(cubeMeasure R), ‖G y‖ₑ ^ p ≤
      K * (‖G y‖ₑ ^ p * ENNReal.ofReal (euclideanDist x y) ^ (-(d + s * p))) := by
    rw [cubeMeasure]
    filter_upwards [ae_restrict_mem (measurableSet_cubeSet R)] with y hy
    rcases eq_or_ne x y with heq | hne
    · simp [hG, heq, hp0]
    have hdist : euclideanDist x y ≤ d * l := by
      have h1 := Gagliardo.dist_le_cubeScaleFactor_of_mem_cubeSet hx hy
      rw [hRl] at h1
      exact (euclideanDist_le_dimension_mul_dist _ _).trans (by gcongr)
    have hpos : 0 < euclideanDist x y :=
      lt_of_le_of_ne (euclideanDist_nonneg _ _) fun h ↦ hne (euclideanDist_eq_zero_iff.1 h.symm)
    have hone : 1 ≤ K * ENNReal.ofReal (euclideanDist x y) ^ (-(d + s * p)) := by
      rw [ENNReal.ofReal_rpow_of_pos hpos, hK, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.one_le_ofReal, Real.rpow_neg hpos.le, ← div_eq_mul_inv,
        one_le_div (by positivity)]
      gcongr
    calc ‖G y‖ₑ ^ p = ‖G y‖ₑ ^ p * 1 := (mul_one _).symm
      _ ≤ ‖G y‖ₑ ^ p * (K * ENNReal.ofReal (euclideanDist x y) ^ (-(d + s * p))) := by gcongr
      _ = _ := by ring
  have hpow : ∫⁻ y, ‖G y‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal ((l ^ d)⁻¹ * (d * l) ^ (d + s * p)) * innerSeminorm Q s p f x := by
    simp only [μ, normalizedCubeMeasure]
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (by positivity), mul_assoc,
      cubeVolume_eq_scaleFactor_pow, hRl]
    gcongr
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hconst : ((l ^ d)⁻¹ * (d * l) ^ (d + s * p)) ^ (1 / p) = d ^ (s + d / p) * l ^ s := by
    have h : (l ^ d)⁻¹ * (d * l) ^ (d + s * p) = (d ^ (s + d / p) * l ^ s) ^ p := by
      rw [Real.mul_rpow (Nat.cast_nonneg d) hlpos.le, Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_mul hlpos.le, add_mul,
        div_mul_cancel₀ _ hp0.ne', Real.rpow_add hlpos, Real.rpow_natCast,
        add_comm (s * p)]
      field_simp
    rw [h, one_div, Real.rpow_rpow_inv (by positivity) hp0.ne']
  have hpE : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  calc ‖f x - cubeAverage R f‖ₑ = ‖∫ y, G y ∂μ‖ₑ := by rw [hdiff]
    _ ≤ ∫⁻ y, ‖G y‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm G 1 μ := (eLpNorm_one_eq_lintegral_enorm hGi.1).symm
    _ ≤ eLpNorm G (ENNReal.ofReal p) μ := eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp)
    _ = (∫⁻ y, ‖G y‖ₑ ^ p ∂μ) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpE ENNReal.ofReal_ne_top hGi.1,
          ENNReal.toReal_ofReal hp0.le]
    _ ≤ _ := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hconst]

private theorem geometric_step {r A B : ℝ} (hr : 1 < r) {n : ℕ} :
    A * (B * r ^ n) + A / (r - 1) * B * (r ^ n - 1) = A / (r - 1) * B * (r ^ (n + 1) - 1) := by
  have : r - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The mean over a cube of depth `n`. -/
private theorem enorm_cubeAverage_sub_cubeAverage_le {Q R : TriadicCube d} {n : ℕ} {s p : ℝ}
    (hs : 0 < s) (hp : 1 ≤ p) (hsp : s < d / p) {f : Vec d → ℝ} (hf : IntegrableOn f (cubeSet Q))
    (hR : R ∈ descendantsAtDepth Q n) {x : Vec d} (hx : x ∈ cubeSet R) :
    ‖cubeAverage R f - cubeAverage Q f‖ₑ ≤
      ENNReal.ofReal (3 ^ (d / p) * (2 * d) ^ (s + d / p) / ((3 : ℝ) ^ (d / p - s) - 1) *
        cubeScaleFactor Q ^ s * (((3 : ℝ) ^ (d / p - s)) ^ n - 1)) *
        fractionalESeminorm Q s p f := by
  have hQ : 0 < cubeScaleFactor Q := Gagliardo.cubeScaleFactor_pos' Q
  have hr1 : 1 < (3 : ℝ) ^ (d / p - s) := Real.one_lt_rpow (by norm_num) (by linarith)
  induction n generalizing R with
  | zero =>
    have : R = Q := by simpa [descendantsAtDepth] using hR
    simp [this]
  | succ n ih =>
    have hxQ := cubeSet_subset_of_mem_descendantsAtDepth hR hx
    obtain ⟨S, ⟨hS, hxS⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet n hxQ
    have h1 := enorm_cubeAverage_sub_le_fractionalESeminorm hs hp hf hS hR hxS hx
    rw [neg_sub] at h1
    have hsum := add_le_add h1 (ih hS hxS)
    rw [← add_mul] at hsum
    refine le_trans ?_ (hsum.trans (le_of_eq ?_))
    · rw [← sub_add_sub_cancel _ (cubeAverage S f)]
      exact enorm_add_le _ _
    · rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg (div_nonneg (by positivity)
        (by linarith)) (by positivity)) (by linarith [one_le_pow₀ (n := n) hr1.le]))]
      rw [geometric_step hr1]

/-- The pointwise interpolation. -/
private theorem enorm_sub_cubeAverage_le_interpolate (Q : TriadicCube d) {s p : ℝ} (hs : 0 < s)
    (hp : 1 ≤ p) (hsp : s < d / p) {f : Vec d → ℝ} (hf : IntegrableOn f (cubeSet Q)) {x : Vec d}
    (hx : x ∈ cubeSet Q) (hW0 : fractionalESeminorm Q s p f ≠ 0)
    (hW : fractionalESeminorm Q s p f ≠ ∞) (hg : innerSeminorm Q s p f x ≠ ∞) :
    ‖f x - cubeAverage Q f‖ₑ ≤
      ENNReal.ofReal (fractionalSobolevConstant d s p * cubeScaleFactor Q ^ s) *
        ((innerSeminorm Q s p f x ^ (1 / p)) ^ (1 - s / (d / p)) *
          fractionalESeminorm Q s p f ^ (s / (d / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hQ : 0 < cubeScaleFactor Q := Gagliardo.cubeScaleFactor_pos' Q
  have hr1 : 1 < (3 : ℝ) ^ (d / p - s) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hδ : 0 < d / p := hs.trans hsp
  have hd0 : (0 : ℝ) < d := by rwa [lt_div_iff₀ hp0, zero_mul] at hδ
  have hθ : 0 < 1 - s / (d / p) := by rw [sub_pos, div_lt_one hδ]; exact hsp
  have hg' : innerSeminorm Q s p f x ^ (1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hg
  obtain ⟨g, hg0, hge⟩ : ∃ g : ℝ, 0 ≤ g ∧ innerSeminorm Q s p f x ^ (1 / p) = ENNReal.ofReal g :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hg').symm⟩
  obtain ⟨W, hWpos, hWe⟩ : ∃ W : ℝ, 0 < W ∧ fractionalESeminorm Q s p f = ENNReal.ofReal W :=
    ⟨_, ENNReal.toReal_pos hW0 hW, (ENNReal.ofReal_toReal hW).symm⟩
  set b : ℝ := 3 ^ (d / p) * (2 * d) ^ (s + d / p) / ((3 : ℝ) ^ (d / p - s) - 1) with hb
  have hb0 : 0 ≤ b := div_nonneg (by positivity) (by linarith)
  have hmain := le_interpolate (v := |f x - cubeAverage Q f|)
    (a := d ^ (s + d / p) * cubeScaleFactor Q ^ s) (b := b * cubeScaleFactor Q ^ s)
    (by positivity) (by positivity) hg0 hWpos hs hsp fun n ↦ ?_
  · rw [hge, hWe, ENNReal.ofReal_rpow_of_nonneg hg0 hθ.le,
      ENNReal.ofReal_rpow_of_pos hWpos, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (fractionalSobolevConstant_pos hd0 hsp).le (by positivity)),
      Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (hmain.trans (le_of_eq ?_))
    rw [fractionalSobolevConstant, ← hb]
    ring
  · obtain ⟨R, ⟨hR, hxR⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet n hx
    have h1 := enorm_sub_cubeAverage_le hs hp hf hR hxR
    have h2 := enorm_cubeAverage_sub_cubeAverage_le hs hp hsp hf hR hxR
    have hpow1 : 0 ≤ ((3 : ℝ) ^ (d / p - s)) ^ n - 1 := by linarith [one_le_pow₀ (n := n) hr1.le]
    rw [hge, ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs] at h1
    rw [hWe, ← hb, ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs] at h2
    have h1' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    have h2' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have h3 : (cubeScaleFactor Q / 3 ^ n) ^ s = cubeScaleFactor Q ^ s * ((3 : ℝ) ^ (-s)) ^ n := by
      rw [Real.div_rpow hQ.le (by positivity), Real.rpow_neg (by norm_num), inv_pow,
        div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm s]
    rw [h3] at h1'
    calc |f x - cubeAverage Q f|
        ≤ |f x - cubeAverage R f| + |cubeAverage R f - cubeAverage Q f| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1' h2'
      _ = _ := by ring

/-- ABK26, (C.5), on every triadic cube `Q` and for every `s > 0` and `1 ≤ p < d/s`: with
`p* = pd/(d - sp)` and `3^m = cubeScaleFactor Q`, the normalized `L^{p*}` norm of `f - (f)_Q` is at
most `C(s, p, d) 3^{sm} [f]_{W^{s,p}(Q)}`. This has content only for `s < 1`: for `s ≥ 1` the
Gagliardo seminorm is infinite unless `f` is constant almost everywhere. For `s = 1`, with the norm
of the gradient on the right, see `exists_eLpNorm_sub_cubeAverage_le_grad`. -/
theorem eLpNorm_sub_cubeAverage_le_fractionalESeminorm (Q : TriadicCube d) {s p : ℝ} (hs : 0 < s)
    (hp : 1 ≤ p) (hsp : p < d / s) {f : Vec d → ℝ} (hf : IntegrableOn f (cubeSet Q)) :
    eLpNorm (fun x ↦ f x - cubeAverage Q f) (ENNReal.ofReal (p * d / (d - s * p)))
        (normalizedCubeMeasure Q) ≤
      ENNReal.ofReal (fractionalSobolevConstant d s p * cubeScaleFactor Q ^ s) *
        fractionalESeminorm Q s p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hQ : 0 < cubeScaleFactor Q := Gagliardo.cubeScaleFactor_pos' Q
  have hspd : s * p < d := by rw [lt_div_iff₀ hs] at hsp; linarith
  have hd : (0 : ℝ) < d := (by positivity : 0 < s * p).trans hspd
  have hsp' : s < d / p := by rwa [lt_div_iff₀ hp0]
  set P : ℝ := p * d / (d - s * p) with hP
  have hP0 : 0 < P := div_pos (by positivity) (by linarith)
  have hθP : 1 / p * ((1 - s / (d / p)) * P) = 1 := by
    have : d - s * p ≠ 0 := by linarith
    have h : (1 - s / (d / p)) * d = d - s * p := by field_simp
    calc 1 / p * ((1 - s / (d / p)) * P)
        = (1 / p * p) * ((1 - s / (d / p)) * d) / (d - s * p) := by rw [hP]; ring
      _ = 1 := by rw [h, one_div_mul_cancel hp0.ne', one_mul, div_self this]
  have hθP' : s / (d / p) * P + p = P := by
    have : d - s * p ≠ 0 := by linarith
    rw [hP]
    field_simp
    ring
  set K : ℝ := fractionalSobolevConstant d s p * cubeScaleFactor Q ^ s with hK
  have hK0 : 0 < K := mul_pos (fractionalSobolevConstant_pos hd hsp') (by positivity)
  set W := fractionalESeminorm Q s p f with hWdef
  rcases eq_or_ne W ∞ with hW | hW
  · rw [hW, ENNReal.mul_top (by simpa using hK0)]
    exact le_top
  have hfN : AEStronglyMeasurable f (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure]
    exact hf.1.smul_measure _
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - cubeAverage Q f) (normalizedCubeMeasure Q) :=
    hfN.sub aestronglyMeasurable_const
  have hint := lintegral_innerSeminorm Q (s := s) hp0 hf
  have hmem : ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ cubeSet Q := by
    rw [normalizedCubeMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cubeSet Q)) _
  have hδ : 0 < d / p := hs.trans hsp'
  have hθ : 0 < 1 - s / (d / p) := by rw [sub_pos, div_lt_one hδ]; exact hsp'
  have hpt : ∀ᵐ x ∂normalizedCubeMeasure Q, ‖f x - cubeAverage Q f‖ₑ ^ P ≤
      ENNReal.ofReal K ^ P * W ^ (s / (d / p) * P) * innerSeminorm Q s p f x := by
    rcases eq_or_ne W 0 with hW0 | hW0
    · filter_upwards [hmem, innerSeminorm_eq_zero Q hp0 hf hW0] with x hx hx0
      have h := enorm_sub_cubeAverage_le (n := 0) hs hp hf (by simp [descendantsAtDepth]) hx
      rw [hx0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero, nonpos_iff_eq_zero] at h
      rw [h, ENNReal.zero_rpow_of_pos hP0]
      exact bot_le
    · filter_upwards [hmem] with x hx
      rcases eq_or_ne (innerSeminorm Q s p f x) ∞ with hg | hg
      · rw [hg, ENNReal.mul_top]
        · exact le_top
        · refine mul_ne_zero ?_ ?_
          · exact (ENNReal.rpow_pos (by simpa using hK0) ENNReal.ofReal_ne_top).ne'
          · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hW0) hW).ne'
      · refine (ENNReal.rpow_le_rpow
          (enorm_sub_cubeAverage_le_interpolate Q hs hp hsp' hf hx hW0 hW hg) hP0.le).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ENNReal.mul_rpow_of_nonneg _ _ hP0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hθP, ENNReal.rpow_one,
          mul_comm (innerSeminorm Q s p f x), mul_assoc]
  have hPE : ENNReal.ofReal P ≠ 0 := by simpa using hP0
  have hC : ENNReal.ofReal K ^ P * W ^ (s / (d / p) * P) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hW)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hPE ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hP0.le]
  calc (∫⁻ x, ‖f x - cubeAverage Q f‖ₑ ^ P ∂normalizedCubeMeasure Q) ^ (1 / P)
      ≤ (ENNReal.ofReal K ^ P * W ^ (s / (d / p) * P) * W ^ p) ^ (1 / P) := by
        refine ENNReal.rpow_le_rpow ((lintegral_mono_ae hpt).trans (le_of_eq ?_)) (by positivity)
        rw [lintegral_const_mul' _ _ hC, hint]
    _ = ((ENNReal.ofReal K * W) ^ P) ^ (1 / P) := by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hp0.le, hθP',
          ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
    _ = ENNReal.ofReal K * W := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

end AnomalousScaling
