module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldSmooth
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldTail
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # A linear functional of the shell which sees one isolated point

`shellTest ζ j = ∫ ∇ζ · (j e₀)`, up to sign the mollified divergence `(ζ * ∇·(j e₀))(0)` for an even
`ζ`. If the noise near the origin is a single light point `(x, E)`, its value on the shell is
`A isolatedValue ζ x E`, and for a suitable small `ζ` this is not zero at some `(x, E)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions AnomalousScaling.TwoLevel
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ} [NeZero d]

/-- The functional `∫ ∇ζ · (j e₀)`. -/
@[expose] noncomputable def shellTest (ζ : Vec d → ℝ) (j : ShellField d) : ℝ :=
  ∫ t, ∑ a, coordDeriv a ζ t * j t a 0

/-- The value of `shellTest ζ` on the shell of amplitude one of an isolated point `(x, E)`. -/
@[expose] noncomputable def isolatedValue (ζ : Vec d → ℝ) (p : Vec d × Mat d) : ℝ :=
  ∑ a, skewPart p.2 a 0 * ∫ t, coordDeriv a ζ t * lapProfile (t - p.1)

theorem continuous_isolatedValue {ζ : Vec d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    Continuous (isolatedValue ζ) := by
  have h (a : Fin d) : Continuous fun x : Vec d ↦ ∫ t, coordDeriv a ζ t * lapProfile (t - x) := by
    have h1 := (contDiff_mollify (contDiff_coordDeriv hζ a) (hasCompactSupport_coordDeriv hc a)
      ((contDiff_lapProfile (d := d)).continuous.comp continuous_neg)).continuous
    refine h1.congr fun x ↦ ?_
    simp only [mollify, Function.comp_apply, neg_sub]
  exact continuous_finsetSum _ fun a _ ↦
    ((continuous_skewPart.comp continuous_snd).matrix_elem a 0).mul ((h a).comp continuous_fst)

omit [NeZero d] in
/-- A smooth even kernel with small support for which one partial derivative sees the Laplacian of
the profile. -/
private theorem exists_kernel (c : Fin d) :
    ∃ (ζ : Vec d → ℝ) (x : Vec d), ContDiff ℝ ∞ ζ ∧ (∀ t, 1 / 10 ≤ vecNorm t → ζ t = 0) ∧
      (∀ t, ζ (-t) = ζ t) ∧ ∫ t, coordDeriv c ζ t * lapProfile (t - x) ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_coordDeriv_lapProfile_ne_zero c
  set b := coordDeriv c lapProfile y
  have hL := contDiff_lapProfile (d := d)
  have hcont : Continuous fun t : Vec d ↦ b * coordDeriv c lapProfile (t + y) :=
    continuous_const.mul ((contDiff_coordDeriv hL c).continuous.comp
      (continuous_id.add continuous_const))
  have hpos : 0 < b * coordDeriv c lapProfile (0 + y) := by
    rw [zero_add]
    exact mul_self_pos.2 hy
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually
    (lt_mem_nhds hpos))
  let r : ℝ := 1 + 1 / δ
  have hr1 : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hrδ : 1 ≤ r * δ := by
    have : r * δ = δ + 1 := by
      dsimp only [r]
      field_simp
    linarith only [this, hδ]
  let ζ (t : Vec d) : ℝ := bumpKernel (r • t)
  have hnorm (t : Vec d) : vecNorm (r • t) = r * vecNorm t := by
    rw [vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hr1]), vecNorm]
  have hζ : ContDiff ℝ ∞ ζ := contDiff_bumpKernel.comp (contDiff_const_smul r)
  have hzero (t : Vec d) (ht : 1 / 10 ≤ vecNorm t) : ζ t = 0 := by
    refine (bumpKernel_eq_zero_iff _).2 ?_
    rw [hnorm]
    exact ht.trans (le_mul_of_one_le_left (vecNorm_nonneg t) hr1)
  have hfar (t : Vec d) (ht : δ ≤ ‖t‖) : ζ t = 0 := by
    refine (bumpKernel_eq_zero_iff _).2 ?_
    rw [hnorm]
    have h1 := mul_le_mul_of_nonneg_left (ht.trans (ShellField.norm_vec_le_vecNorm t))
      (by linarith only [hr1] : 0 ≤ r)
    linarith only [h1, hrδ]
  have hc : HasCompactSupport ζ := HasCompactSupport.intro (isCompact_vecNorm_le (1 / 10))
    fun t ht ↦ hzero t (not_le.1 ht).le
  refine ⟨ζ, -y, hζ, hzero, fun t ↦ ?_, fun h0 ↦ ?_⟩
  · simp only [ζ, bumpKernel, smul_neg, Pi.neg_apply, neg_sq]
  have hLy : ContDiff ℝ ∞ fun t : Vec d ↦ lapProfile (t - -y) :=
    hL.comp (contDiff_id.sub contDiff_const)
  have hder (t : Vec d) : fderiv ℝ (fun t : Vec d ↦ lapProfile (t - -y)) t (Pi.single c 1) =
      coordDeriv c lapProfile (t + y) := by
    rw [fderiv_comp_sub, sub_neg_eq_add, coordDeriv]
  have hparts : ∫ t, ζ t * coordDeriv c lapProfile (t + y) = 0 := by
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ζ)
      (g := fun t : Vec d ↦ lapProfile (t - -y)) (v := (Pi.single c 1 : Vec d))
      (((contDiff_coordDeriv hζ c).continuous.mul hLy.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hc c).mul_right)
      ((hζ.continuous.mul (contDiff_coordDeriv hLy c).continuous).integrable_of_hasCompactSupport
        hc.mul_right)
      ((hζ.continuous.mul hLy.continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ ↦ hζ.differentiable (by simp) x) (fun x _ ↦ hLy.differentiable (by simp) x)
    simp only [hder] at h1
    rw [h1]
    exact neg_eq_zero.2 h0
  have hnn : 0 < ∫ t, ζ t * (b * coordDeriv c lapProfile (t + y)) := by
    refine (hζ.continuous.mul hcont).integral_pos_of_hasCompactSupport_nonneg_nonzero hc.mul_right
      (fun t ↦ ?_) (x := 0) (mul_ne_zero ?_ hpos.ne')
    · by_cases ht : ‖t‖ < δ
      · exact mul_nonneg (bumpKernel_nonneg _) (hball (by rwa [dist_zero_right])).le
      · exact (mul_eq_zero_of_left (hfar t (not_lt.1 ht)) _).ge
    · change bumpKernel (r • (0 : Vec d)) ≠ 0
      rw [smul_zero, Ne, bumpKernel_eq_zero_iff]
      simp [vecNorm]
  simp only [mul_left_comm (ζ _) b] at hnn
  rw [integral_const_mul, hparts, mul_zero] at hnn
  exact lt_irrefl _ hnn

/-- There are an even kernel `ζ` supported in the ball of radius `1/10`, a point `x` and a skew
matrix `E` of Frobenius norm less than one with `isolatedValue ζ (x, E) ≠ 0`. -/
theorem exists_isolatedValue_ne_zero (hd : 2 ≤ d) :
    ∃ (ζ : Vec d → ℝ) (x : Vec d) (E : Mat d), ContDiff ℝ ∞ ζ ∧
      (∀ t, 1 / 10 ≤ vecNorm t → ζ t = 0) ∧ (∀ t, ζ (-t) = ζ t) ∧
      (∀ a b, E a b = -E b a) ∧ matrixFrobeniusNorm E < 1 ∧ isolatedValue ζ (x, E) ≠ 0 := by
  let c : Fin d := ⟨1, by omega⟩
  have hc0 : c ≠ 0 := fun h ↦ by simpa [c] using congrArg Fin.val h
  obtain ⟨ζ, x, hζ, hzero, heven, hne⟩ := exists_kernel c
  let E : Mat d := (1 / 4 : ℝ) • (Matrix.single c 0 1 - Matrix.single 0 c 1)
  have hE (a b : Fin d) : E a b = -E b a := by
    simp only [E, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul,
      and_comm (a := c = a), and_comm (a := (0 : Fin d) = a)]
    ring
  refine ⟨ζ, x, E, hζ, hzero, heven, hE, ?_, ?_⟩
  · have h1 : matrixFrobeniusNorm (Matrix.single c 0 1 - Matrix.single 0 c 1 : Mat d) ≤ 2 := by
      refine (matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_
      have h2 (i j : Fin d) (a b : Fin d) : |(Matrix.single i j (1 : ℝ) : Mat d) a b| =
          if i = a then (if j = b then 1 else 0) else 0 := by
        rw [Matrix.single_apply]
        split_ifs <;> simp_all
      refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        (abs_sub (Matrix.single c 0 (1 : ℝ) a b) (Matrix.single 0 c (1 : ℝ) a b))).trans ?_
      simp only [h2, Finset.sum_add_distrib]
      simp
      norm_num
    rw [matrixFrobeniusNorm_smul, abs_of_pos (by norm_num)]
    linarith only [h1]
  · have h1 (a : Fin d) : E a 0 = if a = c then 1 / 4 else 0 := by
      simp only [E, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, hc0,
        and_false, ite_false, sub_zero, and_true, eq_comm (a := c)]
      split_ifs <;> simp
    simp only [isolatedValue, skewPart_eq_self hE, h1, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact mul_ne_zero (by norm_num) hne

omit [NeZero d] in
private theorem coordDeriv_eq_zero_of_far {ζ : Vec d → ℝ}
    (hzero : ∀ t, 1 / 10 ≤ vecNorm t → ζ t = 0) (a : Fin d) {t : Vec d}
    (ht : ¬vecNorm t ≤ 1 / 10) : coordDeriv a ζ t = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ht ?_
  have hsub : Function.support ζ ⊆ {u | vecNorm u ≤ 1 / 10} :=
    fun u hu ↦ not_lt.1 fun h ↦ hu (hzero u h.le)
  exact closure_minimal hsub (isCompact_vecNorm_le (1 / 10)).isClosed
    (tsupport_coordDeriv_subset ζ a h)

/-- The functional does not see the points at distance at least `3/10` from the origin. -/
theorem isolatedValue_eq_zero_of_far {ζ : Vec d → ℝ} (hzero : ∀ t, 1 / 10 ≤ vecNorm t → ζ t = 0)
    {p : Vec d × Mat d} (hp : 3 / 10 ≤ vecNorm p.1) : isolatedValue ζ p = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _
    (integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_))
  change coordDeriv a ζ t * lapProfile (t - p.1) = 0
  by_cases ht : vecNorm t ≤ 1 / 10
  · have h := chain_vecNorm_add_le t (p.1 - t)
    rw [add_sub_cancel, vecNorm_sub_rev p.1 t] at h
    rw [lapProfile_eq_zero (by linarith only [h, hp, ht]), mul_zero]
  · rw [coordDeriv_eq_zero_of_far hzero a ht, zero_mul]

/-- The value of the functional on the shell if the noise near the origin is one light point. -/
theorem shellTest_clipShell_of_isolated (A amp : ℝ) {H : NoiseField d} {ζ : Vec d → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hzero : ∀ t, 1 / 10 ≤ vecNorm t → ζ t = 0) {x : Vec d} {E : Mat d}
    (hE : matrixFrobeniusNorm (skewPart E) ≤ 1)
    (hlight : ∀ y, vecNorm y ≤ 1 / 5 → H.1 y 0 = spreadKernel (y - x) • E)
    (hheavy : ∀ y, vecNorm y ≤ 1 / 5 → H.1 y 1 = 0) :
    shellTest ζ (clipShell A amp H) = A * isolatedValue ζ (x, E) := by
  have hc : HasCompactSupport ζ := HasCompactSupport.intro (isCompact_vecNorm_le (1 / 10))
    fun t ht ↦ hzero t (not_le.1 ht).le
  have hclip (y : Vec d) (hy : vecNorm y ≤ 1 / 5) (a b : Fin d) :
      clipEntry amp H a b y = skewPart E a b * spreadKernel (y - x) := by
    have h1 : skewPart (spreadKernel (y - x) • E) = spreadKernel (y - x) • skewPart E := by
      funext a b
      simp only [skewPart, Matrix.smul_apply, smul_eq_mul]
      ring
    have h2 : matrixFrobeniusNorm (spreadKernel (y - x) • skewPart E) ≤ 1 := by
      rw [matrixFrobeniusNorm_smul, abs_of_nonneg (spreadKernel_nonneg _)]
      exact (mul_le_of_le_one_left (matrixFrobeniusNorm_nonneg _) (spreadKernel_le_one _)).trans hE
    rw [clipEntry, clipPair, hlight y hy, hheavy y hy, h1, clip_eq_self h2, skewPart_zero,
      clip_zero, smul_zero, add_zero, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hval (t : Vec d) (ht : vecNorm t ≤ 1 / 10) (a b : Fin d) :
      clipShell A amp H t a b = A * (skewPart E a b * lapProfile (t - x)) := by
    rw [clipShell_apply, lapProfile, mollify, mollify]
    refine congrArg (A * ·) ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    by_cases hs : vecNorm s ≤ 1 / 10
    · have h1 := chain_vecNorm_add_le t (-s)
      rw [vecNorm_neg, ← sub_eq_add_neg] at h1
      rw [hclip _ (by linarith only [h1, hs, ht]), sub_right_comm]
      ring
    · simp only [lapKernel_eq_zero hs, zero_mul, mul_zero]
  have hint (a : Fin d) : Integrable fun t ↦ coordDeriv a ζ t * lapProfile (t - x) :=
    ((contDiff_coordDeriv hζ a).continuous.mul (contDiff_lapProfile.continuous.comp
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hc a).mul_right
  have hpoint (t : Vec d) : ∑ a, coordDeriv a ζ t * clipShell A amp H t a 0 =
      ∑ a, A * skewPart E a 0 * (coordDeriv a ζ t * lapProfile (t - x)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ht : vecNorm t ≤ 1 / 10
    · rw [hval t ht]
      ring
    · rw [coordDeriv_eq_zero_of_far hzero a ht]
      ring
  rw [shellTest, integral_congr_ae (ae_of_all _ hpoint),
    integral_finsetSum _ fun a _ ↦ (hint a).const_mul _, isolatedValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul]
  ring

end QuenchedIntermittency.ShellGrowth
