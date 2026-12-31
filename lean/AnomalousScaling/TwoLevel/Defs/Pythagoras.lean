module

public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Prelim.Defs.Seminorms
import Algsuperdiff.Section4.Provider.ExcessDecay.QuasiMonotone
import Mathlib.MeasureTheory.Integral.Pi

/-!
# `(e.two.pyth)` and volume comparison

AZ `sections/09-two-levels.tex:13-19`. The excess `E(F,U)` of a box of scale `i` is ABK26's
`affineExcessScaled i U F`, the fit `ℓ(F,U)` is a pair satisfying `IsAffineMinimizer`, and the
oscillation `M(U;F)` is `AnomalousScaling.cubeOscillation U i F`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {U V : Set (Vec d)} {i j : ℤ}

private theorem integral_Ioo_sub_mid {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Ioo a b, (t - (a + b) / 2) = 0 ∧
      ∫ t in Set.Ioo a b, (t - (a + b) / 2) ^ 2 = (b - a) ^ 3 / 12 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun t ↦ t),
    intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ 2), integral_id, integral_pow]
  norm_num
  constructor <;> ring

/-- The first and second centred moments of a box. -/
private theorem box_moments (a b : Vec d) (hab : ∀ k, a k ≤ b k) (p q : Fin d) :
    let U := Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)
    ∫ x in U, (x p - (a p + b p) / 2) = 0 ∧
      ∫ x in U, (x p - (a p + b p) / 2) * (x q - (a q + b q) / 2) =
        if p = q then (volume U).toReal * ((b p - a p) ^ 2 / 12) else 0 := by
  intro U
  have hprod (f : Fin d → ℝ → ℝ) :
      ∫ x in U, ∏ k, f k (x k) = ∏ k, ∫ t in Set.Ioo (a k) (b k), f k t := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod f
  set g : Fin d → ℝ → ℝ := fun k t ↦ t - (a k + b k) / 2 with hg
  have hone (r : Fin d) : ∫ x in U, g r (x r) = 0 := by
    have h := hprod fun k t ↦ if k = r then g r t else 1
    simp only [Fintype.prod_ite_eq'] at h
    rw [h]
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    simp only [ite_true]
    exact (integral_Ioo_sub_mid (hab r)).1
  refine ⟨hone p, ?_⟩
  have h := hprod fun k t ↦ (if k = p then g p t else 1) * (if k = q then g q t else 1)
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  change ∫ x in U, g p (x p) * g q (x q) = _
  rw [h]
  split_ifs with hpq
  · subst hpq
    have hvol : (volume U).toReal = ∏ k, (b k - a k) := Real.volume_pi_Ioo_toReal hab
    rw [hvol, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p),
      ← Finset.prod_erase_mul _ (fun k ↦ b k - a k) (Finset.mem_univ p)]
    have hrest : ∀ k ∈ Finset.univ.erase p,
        ∫ t in Set.Ioo (a k) (b k), (if k = p then g p t else 1) *
          (if k = p then g p t else 1) = b k - a k := fun k hk ↦ by
      simp [Finset.ne_of_mem_erase hk, Real.volume_real_Ioo_of_le (hab k)]
    rw [Finset.prod_congr rfl hrest]
    simp only [ite_true, ← pow_two, hg]
    rw [(integral_Ioo_sub_mid (hab p)).2]
    ring
  · refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    simp only [ite_true, ite_eq_right hpq, mul_one]
    exact (integral_Ioo_sub_mid (hab p)).1

private theorem memLp_two_of_continuous (hU : Bornology.IsBounded U) {f : Vec d → ℝ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))

private theorem memLp_affineEval (hU : Bornology.IsBounded U) (c : ℝ) (g : Vec d) :
    MemLp (affineEval c g) 2 (volume.restrict U) :=
  memLp_two_of_continuous hU (by unfold affineEval vecDot; fun_prop)

/-- The residual of an affine minimizer is orthogonal to the affine functions. -/
private theorem integral_residual_mul_affine (hU : Bornology.IsBounded U) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict U)) (hpos : 0 < (volume U).toReal) {c : ℝ} {g : Vec d}
    (hmin : IsAffineMinimizer U F c g) (c' : ℝ) (g' : Vec d) :
    ∫ x in U, (F x - affineEval c g x) * affineEval c' g' x = 0 := by
  have hr := hF.sub (memLp_affineEval hU c g)
  have hq := memLp_affineEval hU c' g'
  set A := ∫ x in U, (F x - affineEval c g x) * affineEval c' g' x with hA
  set B := ∫ x in U, affineEval c' g' x ^ 2 with hB
  set R := ∫ x in U, (F x - affineEval c g x) ^ 2 with hR
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * B - 2 * t * A := by
    have hle : affineDistOn U F c g ≤ affineDistOn U F (c + t * c') (g + t • g') :=
      hmin.le.trans (affineExcessRaw_le_affineDistOn U F _ _)
    have h2 := pow_le_pow_left₀ (affineDistOn_nonneg _ _ _ _) hle 2
    rw [affineDistOn, affineDistOn, normalizedL2On_sq, normalizedL2On_sq, volumeAverage,
      volumeAverage] at h2
    have h3 := le_of_mul_le_mul_left h2 (inv_pos.2 hpos)
    have hexp : (fun x ↦ (F x - affineEval (c + t * c') (g + t • g') x) ^ 2) = fun x ↦
        (F x - affineEval c g x) ^ 2 - 2 * t * ((F x - affineEval c g x) * affineEval c' g' x) +
          t ^ 2 * affineEval c' g' x ^ 2 := by
      funext x
      have : affineEval (c + t * c') (g + t • g') x =
          affineEval c g x + t * affineEval c' g' x := by
        change c + t * c' + dotProduct (g + t • g') x =
          c + dotProduct g x + t * (c' + dotProduct g' x)
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        ring
      rw [this]
      ring
    have h1 : Integrable (fun x ↦ (F x - affineEval c g x) ^ 2) (volume.restrict U) :=
      hr.integrable_sq
    have h2' : Integrable (fun x ↦ 2 * t * ((F x - affineEval c g x) * affineEval c' g' x))
        (volume.restrict U) := (hr.integrable_mul hq).const_mul _
    have h4 : Integrable (fun x ↦ t ^ 2 * affineEval c' g' x ^ 2) (volume.restrict U) :=
      hq.integrable_sq.const_mul _
    have h5 : Integrable (fun x ↦ (F x - affineEval c g x) ^ 2 -
        2 * t * ((F x - affineEval c g x) * affineEval c' g' x)) (volume.restrict U) := h1.sub h2'
    rw [hexp, integral_add h5 h4, integral_sub h1 h2', integral_const_mul, integral_const_mul,
      ← hR, ← hA, ← hB] at h3
    linarith only [h3]
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have h := hquad (A / (B + 1))
  have hB1 : 0 < B + 1 := by linarith only [hB0]
  have heq : (A / (B + 1)) ^ 2 * B - 2 * (A / (B + 1)) * A =
      -(A ^ 2 * (B + 2) / (B + 1) ^ 2) := by
    field_simp
    ring
  rw [heq, neg_nonneg, div_le_iff₀ (pow_pos hB1 2), zero_mul] at h
  have hA2 : A ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_left h (by linarith only [hB0])
  exact sq_eq_zero_iff.1 (le_antisymm hA2 (sq_nonneg _))

/-- The orthogonal decomposition of the oscillation of `F` on a box. -/
private theorem osc_sq_eq (a b : Vec d) (hab : ∀ k, a k < b k) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)))) {c : ℝ}
    {g : Vec d} (hmin : IsAffineMinimizer (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) F c g) :
    let U := Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)
    normalizedL2On U (fun x ↦ F x - volumeAverage U F) ^ 2 =
      affineDistOn U F c g ^ 2 + ∑ p, g p ^ 2 * ((b p - a p) ^ 2 / 12) := by
  intro U
  have hab' (k) := (hab k).le
  have hU : Bornology.IsBounded U := Bornology.IsBounded.pi fun k ↦ Metric.isBounded_Ioo _ _
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hpos : 0 < (volume U).toReal := by
    rw [Real.volume_pi_Ioo_toReal hab']
    exact Finset.prod_pos fun k _ ↦ sub_pos.2 (hab k)
  set m : Vec d := fun k ↦ (a k + b k) / 2 with hm
  set s : Vec d → ℝ := affineEval (-vecDot g m) g with hs
  have hs' (x : Vec d) : s x = ∑ p, g p * (x p - m p) := by
    simp only [hs, affineEval, vecDot, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsL : MemLp s 2 (volume.restrict U) := memLp_affineEval hU _ _
  have hr : MemLp (fun x ↦ F x - affineEval c g x) 2 (volume.restrict U) :=
    hF.sub (memLp_affineEval hU c g)
  have hcoord (p : Fin d) : MemLp (fun x : Vec d ↦ x p - m p) 2 (volume.restrict U) :=
    memLp_two_of_continuous hU (by fun_prop)
  have hs1 : ∫ x in U, s x = 0 := by
    simp only [hs']
    rw [integral_finsetSum _ fun p _ ↦ ((hcoord p).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_const_mul, (box_moments a b hab' p p).1, mul_zero]
  have hs2 : ∫ x in U, s x ^ 2 = (volume U).toReal * ∑ p, g p ^ 2 * ((b p - a p) ^ 2 / 12) := by
    have hexp : (fun x ↦ s x ^ 2) = fun x ↦
        ∑ p, ∑ q, g p * g q * ((x p - m p) * (x q - m q)) := by
      funext x
      rw [hs', pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hint (p q : Fin d) : Integrable (fun x ↦ g p * g q * ((x p - m p) * (x q - m q)))
        (volume.restrict U) := ((hcoord p).integrable_mul (hcoord q)).const_mul _
    rw [hexp, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hint p q]
    have h (q : Fin d) : ∫ x in U, g p * g q * ((x p - m p) * (x q - m q)) =
        if p = q then g p * g q * ((volume U).toReal * ((b p - a p) ^ 2 / 12)) else 0 := by
      rw [integral_const_mul, (box_moments a b hab' p q).2, mul_ite, mul_zero]
    simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have horth := integral_residual_mul_affine hU hF hpos hmin
  have hr1 : ∫ x in U, (F x - affineEval c g x) = 0 := by
    have h := horth 1 0
    simpa [affineEval, vecDot] using h
  have hdec (x : Vec d) : F x = (F x - affineEval c g x) + s x + affineEval c g m := by
    have : affineEval c g x = s x + affineEval c g m := by
      simp only [hs, affineEval]
      ring
    rw [this]
    ring
  have havg : volumeAverage U F = affineEval c g m := by
    have h : ∫ x in U, F x = (volume U).toReal * affineEval c g m := by
      have h1 : Integrable (fun x ↦ F x - affineEval c g x) (volume.restrict U) :=
        hr.integrable one_le_two
      have h2 : Integrable s (volume.restrict U) := hsL.integrable one_le_two
      have h12 : Integrable (fun x ↦ F x - affineEval c g x + s x) (volume.restrict U) :=
        h1.add h2
      rw [integral_congr_ae (Filter.Eventually.of_forall hdec),
        integral_add h12 (integrable_const _), integral_add h1 h2, hr1, hs1, setIntegral_const,
        measureReal_def, smul_eq_mul, zero_add, zero_add]
    rw [volumeAverage, h, inv_mul_cancel_left₀ hpos.ne']
  have hsq : ∫ x in U, (F x - volumeAverage U F) ^ 2 =
      (∫ x in U, (F x - affineEval c g x) ^ 2) + ∫ x in U, s x ^ 2 := by
    have hexp : (fun x ↦ (F x - volumeAverage U F) ^ 2) = fun x ↦
        (F x - affineEval c g x) ^ 2 + 2 * ((F x - affineEval c g x) * s x) + s x ^ 2 := by
      funext x
      rw [havg]
      conv_lhs => rw [hdec x]
      ring
    have h1 : Integrable (fun x ↦ (F x - affineEval c g x) ^ 2) (volume.restrict U) :=
      hr.integrable_sq
    have h2 : Integrable (fun x ↦ 2 * ((F x - affineEval c g x) * s x)) (volume.restrict U) :=
      (hr.integrable_mul hsL).const_mul _
    have h12 : Integrable (fun x ↦ (F x - affineEval c g x) ^ 2 +
        2 * ((F x - affineEval c g x) * s x)) (volume.restrict U) := h1.add h2
    have hcross : ∫ x in U, (F x - affineEval c g x) * s x = 0 := horth _ _
    rw [hexp, integral_add h12 hsL.integrable_sq, integral_add h1 h2, integral_const_mul,
      hcross, mul_zero, add_zero]
  rw [havg] at hsq ⊢
  rw [affineDistOn, normalizedL2On_sq, normalizedL2On_sq, volumeAverage, volumeAverage, hsq, hs2,
    mul_add, inv_mul_cancel_left₀ hpos.ne']

/-- **`(e.two.pyth)`** (`09:14-16`): for a box `U` of scale `i`, `F ∈ L²(U)` and an affine
function `(c, g) = ℓ(F,U)` closest to `F` in `L²(U)`,
`E(F,U)² + |g|²/192 ≤ M(U;F)² ≤ E(F,U)² + |g|²/12`. -/
theorem two_pyth (hU : IsBox U i) {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) {c : ℝ}
    {g : Vec d} (hmin : IsAffineMinimizer U F c g) :
    affineExcessScaled i U F ^ 2 + vecNormSq g / 192 ≤ cubeOscillation U i F ^ 2 ∧
      cubeOscillation U i F ^ 2 ≤ affineExcessScaled i U F ^ 2 + vecNormSq g / 12 := by
  obtain ⟨a, b, rfl, hlen⟩ := hU
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
  have hab (k : Fin d) : a k < b k := by linarith only [h3, (hlen k).1]
  have h := osc_sq_eq a b hab hF hmin
  simp only at h
  have hE : affineExcessScaled i (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) F =
      (3 : ℝ) ^ (-i) * affineDistOn (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) F c g := by
    rw [affineExcessScaled, hmin]
  have hsum : vecNormSq g = ∑ p, g p ^ 2 := by
    simp only [vecNormSq, vecDot, pow_two]
  have hbounds (p : Fin d) :
      g p ^ 2 / 192 ≤ ((3 : ℝ) ^ (-i)) ^ 2 * (g p ^ 2 * ((b p - a p) ^ 2 / 12)) ∧
        ((3 : ℝ) ^ (-i)) ^ 2 * (g p ^ 2 * ((b p - a p) ^ 2 / 12)) ≤ g p ^ 2 / 12 := by
    set t := (3 : ℝ) ^ (-i) * (b p - a p) with ht
    have h31 : (3 : ℝ) ^ (-i) * (3 : ℝ) ^ i = 1 := by
      rw [zpow_neg, inv_mul_cancel₀ h3.ne']
    have h3n : (0 : ℝ) ≤ (3 : ℝ) ^ (-i) := (zpow_pos three_pos _).le
    have hlo : 1 / 4 ≤ t := by
      have := mul_le_mul_of_nonneg_left (hlen p).1 h3n
      rw [← mul_div_assoc, h31] at this
      exact this
    have hhi : t ≤ 1 := (mul_le_mul_of_nonneg_left (hlen p).2 h3n).trans_eq h31
    have heq : ((3 : ℝ) ^ (-i)) ^ 2 * (g p ^ 2 * ((b p - a p) ^ 2 / 12)) =
        g p ^ 2 * t ^ 2 / 12 := by
      rw [ht]
      ring
    rw [heq]
    have h1 : (1 / 4) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
    have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hlo) hhi
    constructor
    · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (g p))
      linarith only [this]
    · have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (g p))
      linarith only [this]
  have hM : cubeOscillation (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) i F ^ 2 =
      affineExcessScaled i (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) F ^ 2 +
        ∑ p, ((3 : ℝ) ^ (-i)) ^ 2 * (g p ^ 2 * ((b p - a p) ^ 2 / 12)) := by
    rw [cubeOscillation, mul_pow, h, hE, mul_pow, mul_add, Finset.mul_sum]
  rw [hM, hsum, Finset.sum_div, Finset.sum_div]
  exact ⟨add_le_add_right (Finset.sum_le_sum fun p _ ↦ (hbounds p).1) _,
    add_le_add_right (Finset.sum_le_sum fun p _ ↦ (hbounds p).2) _⟩

/-! ### Volume comparison (`09:17-19`) -/

private theorem three_zpow_sub_mul (i j : ℤ) (r X : ℝ) :
    (3 : ℝ) ^ (-j) * (r * X) = (3 : ℝ) ^ (i - j) * r * ((3 : ℝ) ^ (-i) * X) := by
  have h : (3 : ℝ) ^ (-j) = (3 : ℝ) ^ (i - j) * (3 : ℝ) ^ (-i) := by
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    ring
  rw [h]
  ring

/-- Volume comparison of the excesses: `E(F,V) ≤ 3^{i-j} (|U|/|V|)^{1/2} E(F,U)` for boxes
`V ⊆ U` of scales `j`, `i`. -/
theorem excess_le_of_subset_box (hU : IsBox U i) (hV : IsBox V j) (hVU : V ⊆ U)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) :
    affineExcessScaled j V F ≤
      (3 : ℝ) ^ (i - j) * Real.sqrt ((volume U).toReal / (volume V).toReal) *
        affineExcessScaled i U F := by
  have h := Algsuperdiff.Section4.Provider.ExcessDecay.affineExcessRaw_le_of_subset (u := F) hVU
    hU.volume_toReal_pos hV.volume_toReal_pos
    fun c g ↦ (hF.sub (memLp_affineEval hU.isBounded c g)).integrable_sq
  refine (mul_le_mul_of_nonneg_left h (zpow_nonneg (by norm_num) _)).trans_eq ?_
  exact three_zpow_sub_mul i j _ _

private theorem normalizedL2On_sub_le (hU : IsBox U i) (hV : IsBox V j) (hVU : V ⊆ U)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) :
    normalizedL2On V F ≤
      Real.sqrt ((volume U).toReal / (volume V).toReal) * normalizedL2On U F :=
  normalizedL2On_le_of_subset hVU hU.volume_toReal_pos hV.volume_toReal_pos hF.integrable_sq

private theorem average_sub_const (hV : IsBox V j) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict V)) (m : ℝ) :
    volumeAverage V (fun x ↦ F x - m) = volumeAverage V F - m := by
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hV.isBounded.measure_lt_top.ne
  rw [volumeAverage, volumeAverage, integral_sub (hF.integrable one_le_two) (integrable_const _),
    setIntegral_const, measureReal_def, smul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hV.volume_toReal_pos.ne']

private theorem average_sq_add (hV : IsBox V j) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict V)) :
    normalizedL2On V (fun x ↦ F x - volumeAverage V F) ^ 2 + volumeAverage V F ^ 2 =
      normalizedL2On V F ^ 2 := by
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hV.isBounded.measure_lt_top.ne
  have hpos := hV.volume_toReal_pos
  set m := volumeAverage V F with hm
  have hint : ∫ x in V, F x = (volume V).toReal * m := by
    rw [hm, volumeAverage, mul_inv_cancel_left₀ hpos.ne']
  have h1 : Integrable (fun x ↦ F x ^ 2) (volume.restrict V) := hF.integrable_sq
  have h2 : Integrable (fun x ↦ 2 * m * F x) (volume.restrict V) :=
    (hF.integrable one_le_two).const_mul _
  have h12 : Integrable (fun x ↦ F x ^ 2 - 2 * m * F x) (volume.restrict V) := h1.sub h2
  have hexp : (fun x ↦ (F x - m) ^ 2) = fun x ↦ F x ^ 2 - 2 * m * F x + m ^ 2 := by
    funext x
    ring
  rw [normalizedL2On_sq, normalizedL2On_sq, volumeAverage, volumeAverage, hexp,
    integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul, hint,
    setIntegral_const, measureReal_def, smul_eq_mul]
  field_simp
  ring

/-- Volume comparison of the oscillations: `M(V;F) ≤ 3^{i-j} (|U|/|V|)^{1/2} M(U;F)`. -/
theorem cubeOscillation_le_of_subset_box (hU : IsBox U i) (hV : IsBox V j) (hVU : V ⊆ U)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) :
    cubeOscillation V j F ≤
      (3 : ℝ) ^ (i - j) * Real.sqrt ((volume U).toReal / (volume V).toReal) *
        cubeOscillation U i F := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hV.isBounded.measure_lt_top.ne
  have hFV : MemLp F 2 (volume.restrict V) := hF.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hsub : MemLp (fun x ↦ F x - volumeAverage U F) 2 (volume.restrict U) :=
    hF.sub (memLp_const _)
  have h : normalizedL2On V (fun x ↦ F x - volumeAverage V F) ≤
      Real.sqrt ((volume U).toReal / (volume V).toReal) *
        normalizedL2On U (fun x ↦ F x - volumeAverage U F) := by
    refine le_trans ?_ (normalizedL2On_sub_le hU hV hVU hsub)
    have h1 := average_sq_add hV (F := fun x ↦ F x - volumeAverage U F)
      (hFV.sub (memLp_const _))
    have hshift : (fun x ↦ (F x - volumeAverage U F) -
        volumeAverage V (fun x ↦ F x - volumeAverage U F)) = fun x ↦ F x - volumeAverage V F := by
      funext x
      rw [average_sub_const hV hFV]
      ring
    rw [hshift] at h1
    refine le_of_pow_le_pow_left₀ two_ne_zero (normalizedL2On_nonneg _ _) ?_
    rw [← h1]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (zpow_nonneg (by norm_num) _)).trans_eq ?_
  exact three_zpow_sub_mul i j _ _

/-- Volume comparison of the slopes:
`|∇ℓ(F,V) - ∇ℓ(F,U)| ≤ 14 · 3^{i-j} (|U|/|V|)^{1/2} E(F,U)`. -/
theorem vecNorm_slope_sub_le_of_subset_box (hU : IsBox U i) (hV : IsBox V j) (hVU : V ⊆ U)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) {c c' : ℝ} {g g' : Vec d}
    (hmin : IsAffineMinimizer U F c g) (hmin' : IsAffineMinimizer V F c' g') :
    vecNorm (g' - g) ≤ 14 * ((3 : ℝ) ^ (i - j) *
      Real.sqrt ((volume U).toReal / (volume V).toReal) * affineExcessScaled i U F) := by
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hV.isBounded.measure_lt_top.ne
  set G : Vec d → ℝ := fun x ↦ F x - affineEval c g x with hG
  have hGU : MemLp G 2 (volume.restrict U) := hF.sub (memLp_affineEval hU.isBounded c g)
  have hGV : MemLp G 2 (volume.restrict V) := hGU.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hshift (c'' : ℝ) (g'' : Vec d) :
      affineDistOn V G c'' g'' = affineDistOn V F (c'' + c) (g'' + g) := by
    unfold affineDistOn
    congr 1
    funext x
    have : affineEval (c'' + c) (g'' + g) x = affineEval c'' g'' x + affineEval c g x := by
      change c'' + c + dotProduct (g'' + g) x = c'' + dotProduct g'' x + (c + dotProduct g x)
      rw [add_dotProduct]
      ring
    rw [hG, this]
    ring
  have hminG : IsAffineMinimizer V G (c' - c) (g' - g) := by
    refine le_antisymm ?_ (affineExcessRaw_le_affineDistOn V G _ _)
    refine le_csInf (affineDistSet_nonempty V G) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    rw [hshift, hshift, sub_add_cancel, sub_add_cancel, hmin']
    exact affineExcessRaw_le_affineDistOn V F _ _
  set X := (3 : ℝ) ^ (i - j) * Real.sqrt ((volume U).toReal / (volume V).toReal) *
    affineExcessScaled i U F with hX
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _))
    (mul_nonneg (zpow_nonneg (by norm_num) _) (affineExcessRaw_nonneg _ _))
  have hM0 : 0 ≤ cubeOscillation V j G :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  have hM : cubeOscillation V j G ≤ X := by
    have h1 : normalizedL2On V (fun x ↦ G x - volumeAverage V G) ≤ normalizedL2On V G := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (normalizedL2On_nonneg _ _) ?_
      rw [← average_sq_add hV hGV]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (normalizedL2On_sub_le hU hV hVU hGU))
      (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-j))
    refine h2.trans_eq ?_
    rw [three_zpow_sub_mul i j, hX, affineExcessScaled, ← hmin]
    rfl
  have h := (two_pyth hV hGV hminG).1
  have hsq : vecNorm (g' - g) ^ 2 ≤ (14 * X) ^ 2 := by
    rw [vecNorm_sq_eq_vecNormSq]
    have h2 := pow_le_pow_left₀ hM0 hM 2
    have h3 := sq_nonneg (affineExcessScaled j V G)
    have h4 := sq_nonneg X
    nlinarith only [h, h2, h3, h4]
  exact (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (by norm_num) hX0)).1 hsq

/-- For cubes the factor of volume comparison is `3^{(1+d/2)(i-j)}`. -/
theorem three_zpow_mul_sqrt_volume_cube (x y : Vec d) (i j : ℤ) :
    (3 : ℝ) ^ (i - j) *
        Real.sqrt ((volume (cube x i)).toReal / (volume (cube y j)).toReal) =
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) := by
  have hvol (z : Vec d) (l : ℤ) : (volume (cube z l)).toReal = ((3 : ℝ) ^ l) ^ d := by
    rw [cube, measure_vadd, volume_openCubeSet_toReal]
    rfl
  rw [hvol, hvol, ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), Real.sqrt_eq_rpow,
    ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add three_pos]
  congr 1
  push_cast
  ring

end AnomalousScaling.TwoLevel
