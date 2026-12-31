module

public import Homogenization.Ambient.Euclidean
public import Homogenization.Sobolev.Fractional.Definitions
import Homogenization.Besov.Poincare.Projection
import Homogenization.Multiscale.ProjectionConvergence
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The fractional Morrey inequality on cubes

Display (C.6) of ABK26: for `s ∈ (0, 1)` and `p > d/s`, the oscillation of `f` on a triadic cube
`Q` in `L^∞` is at most `C(s, p, d) 3^{sm} [f]_{W^{s,p}(Q)}`, with an explicit constant.

ABK26 states the display for `p ∈ [d/s, ∞)`. At the endpoint `p = d/s > 1` it is false: the space
`W^{s,d/s}` contains unbounded functions, such as `log log (e / |x|)` near the origin. The constant
below blows up as `p` decreases to `d/s`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The seminorm `[f]_{W^{s,p}(Q)}` of ABK26, (C.1), with values in `[0, ∞]`: the first integral is
normalized, the second is not, and `|x - y|` is the Euclidean distance. -/
@[expose] noncomputable def fractionalESeminorm (Q : TriadicCube d) (s p : ℝ) (f : Vec d → ℝ) :
    ℝ≥0∞ :=
  (∫⁻ z, ‖f z.1 - f z.2‖ₑ ^ p * ENNReal.ofReal (euclideanDist z.1 z.2) ^ (-(d + s * p))
    ∂Gagliardo.gagliardoCubeMeasure Q) ^ (1 / p)

/-- The constant in the fractional Morrey inequality. -/
@[expose] noncomputable def morreyConstant (d : ℕ) (s p : ℝ) : ℝ :=
  (3 : ℝ) ^ (d / p) * (2 * d) ^ (s + d / p) / (1 - (3 : ℝ) ^ (-(s - d / p)))

private theorem prod_normalizedCubeMeasure_le {Q R R' : TriadicCube d}
    (hR : cubeSet R ⊆ cubeSet Q) (hR' : cubeSet R' ⊆ cubeSet Q) :
    (normalizedCubeMeasure R').prod (normalizedCubeMeasure R) ≤
      ENNReal.ofReal ((cubeVolume R')⁻¹ * cubeVolume Q * (cubeVolume R)⁻¹) •
        Gagliardo.gagliardoCubeMeasure Q := by
  have h1 : normalizedCubeMeasure R' ≤
      ENNReal.ofReal ((cubeVolume R')⁻¹ * cubeVolume Q) • normalizedCubeMeasure Q := by
    rw [normalizedCubeMeasure, normalizedCubeMeasure, smul_smul,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (cubeVolume_nonneg _)) (cubeVolume_nonneg _)),
      mul_assoc, mul_inv_cancel₀ (cubeVolume_pos Q).ne', mul_one]
    gcongr
    exact Measure.restrict_mono hR' le_rfl
  have h2 : normalizedCubeMeasure R ≤ ENNReal.ofReal (cubeVolume R)⁻¹ • cubeMeasure Q := by
    rw [normalizedCubeMeasure]
    gcongr
    exact Measure.restrict_mono hR le_rfl
  have : SFinite (cubeMeasure Q) := by unfold cubeMeasure; infer_instance
  refine (Measure.prod_mono h1 h2).trans (le_of_eq ?_)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul]
  · rfl
  · exact mul_nonneg (inv_nonneg.2 (cubeVolume_nonneg _)) (cubeVolume_nonneg _)

private theorem step_constant {L l D s p : ℝ} (hL : 0 < L) (hl : 0 < l) (hD : 0 ≤ D) (hp : 0 < p) :
    (((l / 3) ^ d)⁻¹ * L ^ d * (l ^ d)⁻¹ * (D * l) ^ (d + s * p)) ^ (1 / p) =
      3 ^ (d / p) * D ^ (s + d / p) * (L ^ (d / p) * l ^ (s - d / p)) := by
  have h : ((l / 3) ^ d)⁻¹ * L ^ d * (l ^ d)⁻¹ * (D * l) ^ (d + s * p) =
      (3 ^ (d / p) * D ^ (s + d / p) * (L ^ (d / p) * l ^ (s - d / p))) ^ p := by
    have hA : (0 : ℝ) ≤ 3 ^ (d / p) := by positivity
    have hB : 0 ≤ D ^ (s + d / p) := by positivity
    have hC : 0 ≤ L ^ (d / p) := by positivity
    have hE : 0 ≤ l ^ (s - d / p) := by positivity
    rw [Real.mul_rpow (mul_nonneg hA hB) (mul_nonneg hC hE), Real.mul_rpow hA hB,
      Real.mul_rpow hC hE,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hD, ← Real.rpow_mul hL.le,
      ← Real.rpow_mul hl.le, div_mul_cancel₀ _ hp.ne', add_mul, sub_mul,
      div_mul_cancel₀ _ hp.ne', Real.mul_rpow hD hl.le, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_sub hl, Real.rpow_add hl, Real.rpow_natCast, add_comm (s * p), div_pow]
    field_simp
  rw [h, one_div, Real.rpow_rpow_inv (by positivity) hp.ne']

private theorem ae_mem_cubeSet (R : TriadicCube d) :
    ∀ᵐ x ∂normalizedCubeMeasure R, x ∈ cubeSet R := by
  rw [normalizedCubeMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cubeSet R)) _

/-- The means of `f` over two cubes of consecutive scales with a common point differ by at most
`C(s, p, d) 3^{sm - (s - d/p)n} [f]_{W^{s,p}(Q)}` at the depth `n`. -/
theorem enorm_cubeAverage_sub_le_fractionalESeminorm {Q R R' : TriadicCube d} {n : ℕ}
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) {f : Vec d → ℝ} (hf : IntegrableOn f (cubeSet Q))
    (hR : R ∈ descendantsAtDepth Q n) (hR' : R' ∈ descendantsAtDepth Q (n + 1)) {x : Vec d}
    (hx : x ∈ cubeSet R) (hx' : x ∈ cubeSet R') :
    ‖cubeAverage R' f - cubeAverage R f‖ₑ ≤
      ENNReal.ofReal (3 ^ (d / p) * (2 * d) ^ (s + d / p) * (cubeScaleFactor Q ^ s *
        ((3 : ℝ) ^ (-(s - d / p))) ^ n)) * fractionalESeminorm Q s p f := by
  set μ' := normalizedCubeMeasure R'
  set μ := normalizedCubeMeasure R
  have : IsProbabilityMeasure μ' := ⟨normalizedCubeMeasure_apply_univ R'⟩
  have : IsProbabilityMeasure μ := ⟨normalizedCubeMeasure_apply_univ R⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hQ : 0 < cubeScaleFactor Q := Gagliardo.cubeScaleFactor_pos' Q
  set l : ℝ := cubeScaleFactor Q / 3 ^ n with hl
  have hlpos : 0 < l := by positivity
  have hRl : cubeScaleFactor R = l := cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR
  have hRl' : cubeScaleFactor R' = l / 3 := by
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR', hl, pow_succ, div_div]
  have hsub := cubeSet_subset_of_mem_descendantsAtDepth hR
  have hsub' := cubeSet_subset_of_mem_descendantsAtDepth hR'
  have hint : ∀ {S : TriadicCube d}, cubeSet S ⊆ cubeSet Q →
      Integrable f (normalizedCubeMeasure S) := by
    intro S hS
    rw [normalizedCubeMeasure]
    exact Integrable.smul_measure (hf.mono_set hS) ENNReal.ofReal_ne_top
  set G : Vec d × Vec d → ℝ := fun z ↦ f z.1 - f z.2 with hG
  have hG1 : Integrable (fun z : Vec d × Vec d ↦ f z.1) (μ'.prod μ) := (hint hsub').comp_fst μ
  have hG2 : Integrable (fun z : Vec d × Vec d ↦ f z.2) (μ'.prod μ) := (hint hsub).comp_snd μ'
  have hdiff : cubeAverage R' f - cubeAverage R f = ∫ z, G z ∂(μ'.prod μ) := by
    rw [integral_sub hG1 hG2, integral_fun_fst, integral_fun_snd, probReal_univ, probReal_univ,
      one_smul, one_smul, cubeAverage_eq_integral_normalizedCubeMeasure,
      cubeAverage_eq_integral_normalizedCubeMeasure]
  have hmem' : ∀ᵐ z ∂(μ'.prod μ), z.1 ∈ cubeSet R' :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_cubeSet R')
  have hmem : ∀ᵐ z ∂(μ'.prod μ), z.2 ∈ cubeSet R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_cubeSet R)
  have hsp : 0 < d + s * p := by positivity
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 * d * l) ^ (d + s * p)) with hK
  have hpoint : ∀ᵐ z ∂(μ'.prod μ), ‖G z‖ₑ ^ p ≤
      K * (‖G z‖ₑ ^ p * ENNReal.ofReal (euclideanDist z.1 z.2) ^ (-(d + s * p))) := by
    filter_upwards [hmem', hmem] with z hz1 hz2
    rcases eq_or_ne z.1 z.2 with heq | hne
    · simp [hG, heq, hp0]
    have hdist : euclideanDist z.1 z.2 ≤ 2 * d * l := by
      have h1 := Gagliardo.dist_le_cubeScaleFactor_of_mem_cubeSet hz1 hx'
      have h2 := Gagliardo.dist_le_cubeScaleFactor_of_mem_cubeSet hx hz2
      rw [hRl'] at h1
      rw [hRl] at h2
      have h3 : dist z.1 z.2 ≤ 2 * l := by linarith [dist_triangle z.1 x z.2]
      calc euclideanDist z.1 z.2 ≤ d * dist z.1 z.2 := euclideanDist_le_dimension_mul_dist _ _
        _ ≤ d * (2 * l) := by gcongr
        _ = 2 * d * l := by ring
    have hpos : 0 < euclideanDist z.1 z.2 :=
      lt_of_le_of_ne (euclideanDist_nonneg _ _) fun h ↦ hne (euclideanDist_eq_zero_iff.1 h.symm)
    have hone : 1 ≤ K * ENNReal.ofReal (euclideanDist z.1 z.2) ^ (-(d + s * p)) := by
      rw [ENNReal.ofReal_rpow_of_pos hpos, hK, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.one_le_ofReal, Real.rpow_neg hpos.le, ← div_eq_mul_inv,
        one_le_div (by positivity)]
      gcongr
    calc ‖G z‖ₑ ^ p = ‖G z‖ₑ ^ p * 1 := (mul_one _).symm
      _ ≤ ‖G z‖ₑ ^ p * (K * ENNReal.ofReal (euclideanDist z.1 z.2) ^ (-(d + s * p))) := by gcongr
      _ = _ := by ring
  have hpow : ∫⁻ z, ‖G z‖ₑ ^ p ∂(μ'.prod μ) ≤
      ENNReal.ofReal (((l / 3) ^ d)⁻¹ * cubeScaleFactor Q ^ d * (l ^ d)⁻¹ *
        (2 * d * l) ^ (d + s * p)) *
        ∫⁻ z, ‖f z.1 - f z.2‖ₑ ^ p * ENNReal.ofReal (euclideanDist z.1 z.2) ^ (-(d + s * p))
          ∂Gagliardo.gagliardoCubeMeasure Q := by
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right
      (lintegral_mono' (prod_normalizedCubeMeasure_le hsub hsub') le_rfl) _).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      cubeVolume_eq_scaleFactor_pow, cubeVolume_eq_scaleFactor_pow, cubeVolume_eq_scaleFactor_pow,
      hRl, hRl', mul_comm ((2 * d * l) ^ (d + s * p))]
  have hGm : AEStronglyMeasurable G (μ'.prod μ) := (hG1.sub hG2).1
  have hpE : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  calc ‖cubeAverage R' f - cubeAverage R f‖ₑ = ‖∫ z, G z ∂(μ'.prod μ)‖ₑ := by rw [hdiff]
    _ ≤ ∫⁻ z, ‖G z‖ₑ ∂(μ'.prod μ) := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm G 1 (μ'.prod μ) := (eLpNorm_one_eq_lintegral_enorm hGm).symm
    _ ≤ eLpNorm G (ENNReal.ofReal p) (μ'.prod μ) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp)
    _ = (∫⁻ z, ‖G z‖ₑ ^ p ∂(μ'.prod μ)) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpE ENNReal.ofReal_ne_top hGm,
          ENNReal.toReal_ofReal hp0.le]
    _ ≤ _ := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          step_constant hQ hlpos (by positivity) hp0, fractionalESeminorm]
        congr 3
        rw [hl, Real.div_rpow hQ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← mul_div_assoc,
          ← Real.rpow_add hQ, add_sub_cancel, neg_mul, Real.rpow_neg (by norm_num),
          mul_comm (n : ℝ), div_eq_mul_inv]

/-- ABK26, (C.6), on every triadic cube `Q` and for every `s` and `p` with `p > d/s`: with
`3^m = cubeScaleFactor Q`, the norm `‖f - (f)_Q‖_{L^∞(Q)}` is at most
`C(s, p, d) 3^{sm} [f]_{W^{s,p}(Q)}`. For the endpoint `p = d/s` see the module docstring. -/
theorem eLpNorm_top_sub_cubeAverage_le (Q : TriadicCube d) {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    (hsp : d / s < p) {f : Vec d → ℝ} (hf : IntegrableOn f (cubeSet Q)) :
    eLpNorm (fun x ↦ f x - cubeAverage Q f) ∞ (volume.restrict (cubeSet Q)) ≤
      ENNReal.ofReal (morreyConstant d s p * cubeScaleFactor Q ^ s) *
        fractionalESeminorm Q s p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hexp : 0 < s - d / p := by
    rw [div_lt_iff₀ hs] at hsp
    rw [sub_pos, div_lt_iff₀ hp0]
    linarith
  set r : ℝ := (3 : ℝ) ^ (-(s - d / p)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hQ : 0 < cubeScaleFactor Q := Gagliardo.cubeScaleFactor_pos' Q
  set A : ℝ := 3 ^ (d / p) * (2 * d) ^ (s + d / p) with hA
  have hA0 : 0 ≤ A := by positivity
  set W := fractionalESeminorm Q s p f
  have hsum : HasSum (fun n : ℕ ↦ A * (cubeScaleFactor Q ^ s * r ^ n))
      (morreyConstant d s p * cubeScaleFactor Q ^ s) := by
    convert ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (cubeScaleFactor Q ^ s)).mul_left A
      using 1
    rw [morreyConstant]
    ring
  have hmeas : AEStronglyMeasurable (fun x ↦ f x - cubeAverage Q f)
      (volume.restrict (cubeSet Q)) := hf.1.sub aestronglyMeasurable_const
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_tendsto_cubeProjection_of_integrableOn Q f hf,
    ae_restrict_mem (measurableSet_cubeSet Q)] with x hx hxQ
  have hlim : Filter.Tendsto (fun n ↦ ‖cubeProjection Q n f x - cubeAverage Q f‖ₑ) Filter.atTop
      (nhds ‖f x - cubeAverage Q f‖ₑ) := (hx.sub_const _).enorm
  refine le_of_tendsto' hlim fun n ↦ ?_
  have h0 : cubeProjection Q 0 f x = cubeAverage Q f :=
    cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth f (by simp) hxQ
  have hstep : ∀ k, ‖cubeProjection Q (k + 1) f x - cubeProjection Q k f x‖ₑ ≤
      ENNReal.ofReal (A * (cubeScaleFactor Q ^ s * r ^ k)) * W := by
    intro k
    obtain ⟨R, ⟨hR, hxR⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet k hxQ
    obtain ⟨R', ⟨hR', hxR'⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet (k + 1) hxQ
    rw [cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth f hR hxR,
      cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth f hR' hxR']
    exact enorm_cubeAverage_sub_le_fractionalESeminorm hs hp hf hR hR' hxR hxR'
  rw [← h0, ← Finset.sum_range_sub (fun k ↦ cubeProjection Q k f x)]
  calc ‖∑ k ∈ Finset.range n, (cubeProjection Q (k + 1) f x - cubeProjection Q k f x)‖ₑ
      ≤ ∑ k ∈ Finset.range n, ‖cubeProjection Q (k + 1) f x - cubeProjection Q k f x‖ₑ :=
        enorm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (A * (cubeScaleFactor Q ^ s * r ^ k)) * W :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ENNReal.ofReal (∑ k ∈ Finset.range n, A * (cubeScaleFactor Q ^ s * r ^ k)) * W := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, Finset.sum_mul]
    _ ≤ _ := by
        gcongr
        exact sum_le_hasSum _ (fun k _ ↦ by positivity) hsum

end AnomalousScaling
