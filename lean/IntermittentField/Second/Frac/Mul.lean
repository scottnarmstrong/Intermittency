module

public import IntermittentField.Second.Frac.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import IntermittentField.Inviscid.Negative.Cells

/-!
# Multiplication by a Lipschitz field on `W^{s,2}(D)`

For a scalar `h` and a vector field `F` on `D` with `|F| ≤ M` and Lipschitz constant `L` (a `C¹(D̄)`
field has both bounded by its norm, `D` being convex), the Gagliardo seminorm of `h F` is bounded by
`M 𝔥_s(h) + L ‖h‖_{L²(D)}` up to a constant `K(d, s)` (`sofrac_mul_le`); the second term uses
`∫_D |x - y|^{2-d-2s} dx ≤ J(d, s) < ∞`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Metric
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)

/-- Local integrability of `‖z‖^{-b}` for `b < d`. -/
private theorem sofrac_ball_finite [NeZero d] {b R : ℝ} (hb : b < d) :
    ∫⁻ z in ball (0 : Eucl d) R, ENNReal.ofReal (‖z‖ ^ (-b)) < ⊤ := by
  have hd : 1 ≤ Module.finrank ℝ (Eucl d) := by
    simpa using Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hint : IntegrableOn (fun z : Eucl d => ‖z‖ ^ (-b)) (ball 0 R) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) hd (by simpa using hb) ?_ ?_
    · exact Filter.Eventually.of_forall fun x => by
        rw [one_mul]; exact le_of_eq (by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  exact hint.lintegral_lt_top


/-- The uniform bound `∫_D |x - y|^{2-d-2s} dx ≤ J < ∞` for `s < 1`. -/
private theorem sofrac_kernel_integral [NeZero d] {s : ℝ} (hs1 : s < 1) :
    ∃ J : ℝ≥0∞, J < ⊤ ∧ ∀ y ∈ cube (0 : Vec d) 0,
      ∫⁻ x in cube (0 : Vec d) 0,
        ENNReal.ofReal (vecNorm (x - y) ^ (2 - ((d : ℝ) + 2 * s))) ≤ J := by
  set R : ℝ := Real.sqrt d + 1 with hR
  refine ⟨∫⁻ z in ball (0 : Eucl d) R, ENNReal.ofReal (‖z‖ ^ (2 - ((d : ℝ) + 2 * s))),
    ?_, fun y hy => ?_⟩
  · have := sofrac_ball_finite (d := d) (R := R) (b := (d : ℝ) + 2 * s - 2) (by linarith)
    simpa [neg_sub] using this
  · set g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (2 - ((d : ℝ) + 2 * s))) with hg
    set c : Eucl d := WithLp.toLp 2 y with hc
    have h1 : ∫⁻ x in cube (0 : Vec d) 0, g (vecNorm (x - y)) =
        ∫⁻ x in (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (Eucl d)), g ‖x - c‖ := by
      rw [← (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
        sofrac_measurableEmbedding_ofLp (fun x => g (vecNorm (x - y))) (cube (0 : Vec d) 0)]
      refine lintegral_congr fun x => ?_
      simp [vecNorm, hc]
    have h2 : ∫⁻ x in (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (Eucl d)), g ‖x - c‖ ≤
        ∫⁻ x in ball c R, g ‖x - c‖ := by
      refine lintegral_mono_set fun x hx => ?_
      rw [mem_ball, dist_eq_norm]
      have := sofrac_vecNorm_sub_sq_le (d := d) hx hy
      have h3 : ‖x - c‖ = vecNorm (WithLp.ofLp x - y) := by simp [vecNorm, hc]
      rw [h3]
      refine lt_of_le_of_lt (Real.le_sqrt_of_sq_le this) ?_
      linarith
    have h4 : ∫⁻ x in ball c R, g ‖x - c‖ = ∫⁻ z in ball (0 : Eucl d) R, g ‖z‖ := by
      have hmp := measurePreserving_sub_right (volume : Measure (Eucl d)) c
      have hemb : MeasurableEmbedding (fun x : Eucl d => x - c) := (MeasurableEquiv.subRight c).measurableEmbedding
      rw [← hmp.setLIntegral_comp_preimage_emb hemb (fun z => g ‖z‖) (ball 0 R)]
      refine setLIntegral_congr (Filter.EventuallyEq.of_eq ?_)
      ext x
      simp [mem_ball, dist_eq_norm]
    rw [h1]
    exact h2.trans h4.le

/-- Elementary vector bound. -/
private theorem sofrac_vecNormSq_le {a b : ℝ} {F : Vec d → Vec d} {x y : Vec d} {M L : ℝ}
    (hM : vecNorm (F x) ≤ M) (hL : vecNorm (F x - F y) ≤ L * vecNorm (x - y)) :
    vecNormSq (a • F x - b • F y) ≤ 2 * M ^ 2 * (a - b) ^ 2 + 2 * L ^ 2 * b ^ 2 * vecNorm (x - y) ^ 2 := by
  have hsub : a • F x - b • F y = (a - b) • F x + b • (F x - F y) := by
    funext i; simp [Pi.sub_apply]; ring
  have htri : vecNorm (a • F x - b • F y) ≤ |a - b| * vecNorm (F x) + |b| * vecNorm (F x - F y) := by
    rw [hsub]
    calc _ ≤ vecNorm ((a - b) • F x) + vecNorm (b • (F x - F y)) := by
          simpa [vecNorm] using norm_add_le (WithLp.toLp 2 ((a - b) • F x)) (WithLp.toLp 2 (b • (F x - F y)))
      _ = _ := by simp [vecNorm, norm_smul]
  have h1 : vecNorm (a • F x - b • F y) ≤ |a - b| * M + |b| * (L * vecNorm (x - y)) :=
    htri.trans (add_le_add (mul_le_mul_of_nonneg_left hM (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hL (abs_nonneg _)))
  rw [← vecNorm_sq_eq_vecNormSq]
  have h0 := vecNorm_nonneg (a • F x - b • F y)
  calc vecNorm (a • F x - b • F y) ^ 2 ≤ (|a - b| * M + |b| * (L * vecNorm (x - y))) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ 2 * (|a - b| * M) ^ 2 + 2 * (|b| * (L * vecNorm (x - y))) ^ 2 := by
        nlinarith [sq_nonneg (|a - b| * M - |b| * (L * vecNorm (x - y)))]
    _ = _ := by
        simp only [mul_pow, sq_abs]; ring


/-- The pointwise kernel inequality for `h F`. -/
private theorem sofrac_mul_pointwise {s : ℝ} (h : Vec d → ℝ) (F : Vec d → Vec d) {M L : ℝ}
    (x y : Vec d) (hM : vecNorm (F x) ≤ M) (hL : vecNorm (F x - F y) ≤ L * vecNorm (x - y)) :
    ENNReal.ofReal (vecNormSq (h x • F x - h y • F y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (2 * M ^ 2) * (ENNReal.ofReal ((h x - h y) ^ 2) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) +
      ENNReal.ofReal (2 * L ^ 2) * (ENNReal.ofReal (h y ^ 2) *
        ENNReal.ofReal (vecNorm (x - y) ^ (2 - ((d : ℝ) + 2 * s)))) := by
  have hq := sofrac_vecNormSq_le (a := h x) (b := h y) hM hL
  have hxy : vecNorm (x - y) = 0 → x = y := fun h0 => by
    have : WithLp.toLp 2 (x - y) = 0 := norm_eq_zero.1 h0
    exact sub_eq_zero.1 ((WithLp.toLp_injective 2) (by simpa using this))
  have hq0 : 0 ≤ vecNormSq (h x • F x - h y • F y) := by
    rw [← vecNorm_sq_eq_vecNormSq]; positivity
  have h0 := vecNorm_nonneg (x - y)
  rcases h0.eq_or_lt with h00 | hpos
  · have := hxy h00.symm
    subst this
    have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    simp [h0]
  · generalize vecNorm (x - y) = r at *
    have hpow : 0 ≤ r ^ (-((d : ℝ) + 2 * s)) := by positivity
    have h2 : r ^ (2 - ((d : ℝ) + 2 * s)) = r ^ 2 * r ^ (-((d : ℝ) + 2 * s)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; ring_nf
    rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right hq hpow]

private theorem sofrac_measurable_A1 (a : ℝ) {h : Vec d → ℝ} (hh : Measurable h) :
    Measurable (Function.uncurry fun x y : Vec d => ENNReal.ofReal ((h x - h y) ^ 2) *
      ENNReal.ofReal (vecNorm (x - y)) ^ a) := by
  unfold vecNorm Function.uncurry
  fun_prop

private theorem sofrac_measurable_A2 (a : ℝ) {h : Vec d → ℝ} (hh : Measurable h) :
    Measurable (Function.uncurry fun x y : Vec d => ENNReal.ofReal (h y ^ 2) *
      ENNReal.ofReal (vecNorm (x - y) ^ a)) := by
  unfold vecNorm Function.uncurry
  fun_prop

/-- The scalar energy: `𝔥_s(h e)² = ∬ (h x - h y)² |x - y|^{-d-2s}` for a unit vector `e`. -/
private theorem sofrac_scalar_sq {s : ℝ} (h : Vec d → ℝ) (e : Vec d) (he : e ⬝ᵥ e = 1) :
    fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • e) ^ 2 =
      ∫⁻ x in cube (0 : Vec d) 0, ∫⁻ y in cube (0 : Vec d) 0,
        ENNReal.ofReal ((h x - h y) ^ 2) *
          ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) := by
  rw [sofrac_seminorm_sq]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  congr 2
  rw [← sub_smul, vecNormSq, vecDot]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ i, (h x - h y) * e i * ((h x - h y) * e i) = (h x - h y) ^ 2 * ∑ i, e i * e i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [show ∑ i, e i * e i = 1 from he, mul_one]

/-- Splitting the double integral of a sum of two kernels. -/
private theorem sofrac_split {h : Vec d → ℝ} (hh : Measurable h) (a b : ℝ) (c1 c2 : ℝ≥0∞)
    (hc1 : c1 ≠ ⊤) (hc2 : c2 ≠ ⊤) :
    ∫⁻ x in cube (0 : Vec d) 0, ∫⁻ y in cube (0 : Vec d) 0,
      (c1 * (ENNReal.ofReal ((h x - h y) ^ 2) * ENNReal.ofReal (vecNorm (x - y)) ^ a) +
        c2 * (ENNReal.ofReal (h y ^ 2) * ENNReal.ofReal (vecNorm (x - y) ^ b))) =
    c1 * (∫⁻ x in cube (0 : Vec d) 0, ∫⁻ y in cube (0 : Vec d) 0,
        ENNReal.ofReal ((h x - h y) ^ 2) * ENNReal.ofReal (vecNorm (x - y)) ^ a) +
      c2 * (∫⁻ x in cube (0 : Vec d) 0, ∫⁻ y in cube (0 : Vec d) 0,
        ENNReal.ofReal (h y ^ 2) * ENNReal.ofReal (vecNorm (x - y) ^ b)) := by
  have hA1 := sofrac_measurable_A1 a hh
  have hmx : ∀ x, Measurable fun y => ENNReal.ofReal ((h x - h y) ^ 2) *
      ENNReal.ofReal (vecNorm (x - y)) ^ a := fun x => by unfold vecNorm; fun_prop
  have h1 : ∀ x : Vec d, ∫⁻ y in cube (0 : Vec d) 0,
      (c1 * (ENNReal.ofReal ((h x - h y) ^ 2) * ENNReal.ofReal (vecNorm (x - y)) ^ a) +
        c2 * (ENNReal.ofReal (h y ^ 2) * ENNReal.ofReal (vecNorm (x - y) ^ b))) =
      c1 * (∫⁻ y in cube (0 : Vec d) 0,
          ENNReal.ofReal ((h x - h y) ^ 2) * ENNReal.ofReal (vecNorm (x - y)) ^ a) +
        c2 * (∫⁻ y in cube (0 : Vec d) 0,
          ENNReal.ofReal (h y ^ 2) * ENNReal.ofReal (vecNorm (x - y) ^ b)) := fun x => by
    rw [lintegral_add_left ((hmx x).const_mul c1), lintegral_const_mul' _ _ hc1,
      lintegral_const_mul' _ _ hc2]
  have hm1 : Measurable fun x : Vec d => ∫⁻ y in cube (0 : Vec d) 0,
      ENNReal.ofReal ((h x - h y) ^ 2) * ENNReal.ofReal (vecNorm (x - y)) ^ a :=
    hA1.lintegral_prod_right'
  simp only [h1]
  rw [lintegral_add_left (hm1.const_mul c1), lintegral_const_mul' _ _ hc1,
    lintegral_const_mul' _ _ hc2]

/-- The cross term: `∬ h(y)² |x - y|^{2-d-2s} ≤ J ‖h‖²_{L²(D)}`. -/
private theorem sofrac_cross_le {h : Vec d → ℝ} (hh : Measurable h) {a : ℝ} {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hJb : ∀ y ∈ cube (0 : Vec d) 0,
      ∫⁻ x in cube (0 : Vec d) 0, ENNReal.ofReal (vecNorm (x - y) ^ (2 - a)) ≤ J) :
    ∫⁻ x in cube (0 : Vec d) 0, ∫⁻ y in cube (0 : Vec d) 0,
        ENNReal.ofReal (h y ^ 2) * ENNReal.ofReal (vecNorm (x - y) ^ (2 - a)) ≤
      J * ∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (h y ^ 2) := by
  have hA2 := sofrac_measurable_A2 (2 - a) hh
  rw [lintegral_lintegral_swap hA2.aemeasurable, mul_comm, ← lintegral_mul_const' _ _ hJ]
  refine lintegral_mono_ae ?_
  refine (ae_restrict_iff' ivneg_measurableSet_cube).2 (Filter.Eventually.of_forall fun y hy => ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (hJb y hy)

/-- `𝔥_s(h F)² ≤ 2M² 𝔥_s(h e)² + 2L² J ‖h‖²_{L²(D)}`. -/
private theorem sofrac_mul_sq_le [NeZero d] {s : ℝ} (hs1 : s < 1) :
    ∃ J : ℝ≥0∞, J < ⊤ ∧ ∀ (h : Vec d → ℝ) (F : Vec d → Vec d) (e : Vec d) (M L : ℝ),
      e ⬝ᵥ e = 1 → Measurable h → (∀ x ∈ cube (0 : Vec d) 0, vecNorm (F x) ≤ M) →
      (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
        vecNorm (F x - F y) ≤ L * vecNorm (x - y)) →
      fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • F x) ^ 2 ≤
        ENNReal.ofReal (2 * M ^ 2) * fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • e) ^ 2 +
        ENNReal.ofReal (2 * L ^ 2) *
          (J * ∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (h y ^ 2)) := by
  obtain ⟨J, hJ, hJb⟩ := sofrac_kernel_integral (d := d) hs1
  refine ⟨J, hJ, fun h F e M L he hh hM hL => ?_⟩
  have h1 : ∫⁻ x in cube (0 : Vec d) 0, ∫⁻ y in cube (0 : Vec d) 0,
      ENNReal.ofReal (vecNormSq ((fun x ↦ h x • F x) x - (fun x ↦ h x • F x) y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) ≤
      ∫⁻ x in cube (0 : Vec d) 0, ∫⁻ y in cube (0 : Vec d) 0,
        (ENNReal.ofReal (2 * M ^ 2) * (ENNReal.ofReal ((h x - h y) ^ 2) *
          ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) +
        ENNReal.ofReal (2 * L ^ 2) * (ENNReal.ofReal (h y ^ 2) *
          ENNReal.ofReal (vecNorm (x - y) ^ (2 - ((d : ℝ) + 2 * s))))) :=
    setLIntegral_mono' ivneg_measurableSet_cube fun x hx =>
      setLIntegral_mono' ivneg_measurableSet_cube fun y hy =>
        sofrac_mul_pointwise h F x y (hM x hx) (hL x hx y hy)
  rw [sofrac_split hh _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at h1
  rw [sofrac_seminorm_sq, sofrac_scalar_sq h e he]
  exact h1.trans (add_le_add le_rfl (mul_le_mul' le_rfl (sofrac_cross_le hh hJ.ne hJb)))

private theorem sofrac_vecNormSq_smul (a : ℝ) (v : Vec d) : vecNormSq (a • v) = a ^ 2 * vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sofrac_volumeAverage (g : Vec d → ℝ) :
    volumeAverage (cube (0 : Vec d) 0) g = ∫ x in cube (0 : Vec d) 0, g x := by
  rw [volumeAverage, sofrac_volume_cube]; simp

/-- From the squared energy inequality to the real bound. -/
private theorem sofrac_sq_to_real {X Y J N : ℝ≥0∞} {M L : ℝ} (hX : X ≠ ⊤) (hJ : J ≠ ⊤) (hN : N ≠ ⊤)
    (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hsq : Y ^ 2 ≤ ENNReal.ofReal (2 * M ^ 2) * X ^ 2 + ENNReal.ofReal (2 * L ^ 2) * (J * N)) :
    Y ≠ ⊤ ∧ Y.toReal ≤ Real.sqrt 2 * M * X.toReal +
      Real.sqrt (2 * J.toReal) * L * Real.sqrt N.toReal := by
  have hrhs : ENNReal.ofReal (2 * M ^ 2) * X ^ 2 + ENNReal.ofReal (2 * L ^ 2) * (J * N) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hX),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hJ hN)⟩
  have hYfin : Y ≠ ⊤ := fun h0 => hrhs (top_le_iff.1 (by rw [h0] at hsq; simpa using hsq))
  refine ⟨hYfin, ?_⟩
  have h1 := ENNReal.toReal_mono hrhs hsq
  rw [ENNReal.toReal_pow, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hX)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hJ hN)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul] at h1
  have hNr0 : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  have hJr0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  have hXr0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have hY0 : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  have hA := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hB := Real.sq_sqrt (show 0 ≤ 2 * J.toReal by positivity)
  have hC := Real.sq_sqrt hNr0
  have hA0 : 0 ≤ Real.sqrt 2 * M * X.toReal := by positivity
  have hB0 : 0 ≤ Real.sqrt (2 * J.toReal) * L * Real.sqrt N.toReal := by positivity
  have hA2 : (Real.sqrt 2 * M * X.toReal) ^ 2 = 2 * M ^ 2 * X.toReal ^ 2 := by
    rw [mul_pow, mul_pow, hA]
  have hB2 : (Real.sqrt (2 * J.toReal) * L * Real.sqrt N.toReal) ^ 2 =
      2 * L ^ 2 * (J.toReal * N.toReal) := by
    rw [mul_pow, mul_pow, hB, hC]; ring
  by_contra hlt
  replace hlt := not_le.1 hlt
  nlinarith [mul_nonneg hA0 hB0]

/-- Real arithmetic of the final assembly. -/
private theorem sofrac_arith {a Y M L X Nr Jr : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hX : 0 ≤ X)
    (ha : a ≤ M * Real.sqrt Nr)
    (hY : Y ≤ Real.sqrt 2 * M * X + Real.sqrt (2 * Jr) * L * Real.sqrt Nr) :
    a + Y ≤ (1 + Real.sqrt 2 + Real.sqrt (2 * Jr)) * (M + L) * (Real.sqrt Nr + X) := by
  have hS := Real.sqrt_nonneg Nr
  have h2 := Real.sqrt_nonneg 2
  have hJ := Real.sqrt_nonneg (2 * Jr)
  set K := 1 + Real.sqrt 2 + Real.sqrt (2 * Jr) with hK
  have e1 : M * Real.sqrt Nr ≤ K * M * Real.sqrt Nr := by nlinarith [mul_nonneg hM0 hS]
  have e2 : Real.sqrt 2 * M * X ≤ K * M * X := by
    have : Real.sqrt 2 ≤ K := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hM0 hX); nlinarith
  have e3 : Real.sqrt (2 * Jr) * L * Real.sqrt Nr ≤ K * L * Real.sqrt Nr := by
    have : Real.sqrt (2 * Jr) ≤ K := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hL0 hS); nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by nlinarith : (0 : ℝ) ≤ K) hL0) hX]

/-- Multiplication by a Lipschitz field, for measurable `h`. -/
private theorem sofrac_mul_le_aux [NeZero d] {s : ℝ} (hs1 : s < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : Vec d → ℝ) (F : Vec d → Vec d) (e : Vec d) (M L : ℝ),
      e ⬝ᵥ e = 1 → 0 ≤ M → 0 ≤ L → Measurable h → MemLp h 2 (volume.restrict (cube (0 : Vec d) 0)) →
      (∀ x ∈ cube (0 : Vec d) 0, vecNorm (F x) ≤ M) →
      (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
        vecNorm (F x - F y) ≤ L * vecNorm (x - y)) →
      fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • e) ≠ ⊤ →
      fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • F x) ≠ ⊤ ∧
      fracFullNorm s 0 (cube (0 : Vec d) 0) (fun x ↦ h x • F x) ≤
        K * (M + L) * fracFullNorm s 0 (cube (0 : Vec d) 0) (fun x ↦ h x • e) := by
  obtain ⟨J, hJ, H⟩ := sofrac_mul_sq_le (d := d) hs1
  refine ⟨1 + Real.sqrt 2 + Real.sqrt (2 * J.toReal), by positivity,
    fun h F e M L he hM0 hL0 hh hL2 hM hL hX => ?_⟩
  have hsq := H h F e M L he hh hM hL
  have hint : Integrable (fun y => h y ^ 2) (volume.restrict (cube (0 : Vec d) 0)) := hL2.integrable_sq
  have hNfin : (∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (h y ^ 2)) ≠ ⊤ := hint.lintegral_lt_top.ne
  have hNr : ∫ y in cube (0 : Vec d) 0, h y ^ 2 =
      (∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (h y ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => sq_nonneg _)
      hint.aestronglyMeasurable
  have hee : vecNormSq e = 1 := he
  have havg_e : volumeAverage (cube (0 : Vec d) 0) (fun y => vecNormSq (h y • e)) =
      (∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (h y ^ 2)).toReal := by
    rw [sofrac_volumeAverage, ← hNr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [sofrac_vecNormSq_smul, hee]
  have havg_F : volumeAverage (cube (0 : Vec d) 0) (fun y => vecNormSq (h y • F y)) ≤
      M ^ 2 * (∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (h y ^ 2)).toReal := by
    rw [sofrac_volumeAverage, ← hNr, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_) (hint.const_mul _)
      ((ae_restrict_iff' ivneg_measurableSet_cube).2 (Filter.Eventually.of_forall fun y hy => ?_))
    · simp only [Pi.zero_apply, sofrac_vecNormSq_smul]
      exact mul_nonneg (sq_nonneg _) (by rw [vecNormSq, vecDot]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    · simp only [sofrac_vecNormSq_smul]
      have := pow_le_pow_left₀ (vecNorm_nonneg (F y)) (hM y hy) 2
      rw [vecNorm_sq_eq_vecNormSq] at this
      nlinarith [sq_nonneg (h y)]
  obtain ⟨hYfin, hYr⟩ := sofrac_sq_to_real hX hJ.ne hNfin hM0 hL0 hsq
  refine ⟨hYfin, ?_⟩
  unfold fracFullNorm
  simp only [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
  rw [havg_e]
  exact sofrac_arith hM0 hL0 ENNReal.toReal_nonneg
    ((Real.sqrt_le_sqrt havg_F).trans (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM0])) hYr

/-- **Multiplication by a Lipschitz field is bounded on `W^{s,2}(D)`** (`s < 1`; 10:40). For a
scalar `h ∈ L²(D)` (measured through the vector field `h e`, `e` a unit vector) and a field `F` with
`|F| ≤ M` and Lipschitz constant `L` on `D` (e.g. `F ∈ C¹(D̄)`, `M, L ≤ ‖F‖_{C¹(D̄)}`, `D` being
convex), `‖h F‖_{W^{s,2}(D)} ≤ K (M + L) ‖h e‖_{W^{s,2}(D)}`, `K = K(d, s)`. -/
theorem sofrac_mul_le [NeZero d] {s : ℝ} (hs1 : s < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : Vec d → ℝ) (F : Vec d → Vec d) (e : Vec d) (M L : ℝ),
      e ⬝ᵥ e = 1 → 0 ≤ M → 0 ≤ L → MemLp h 2 (volume.restrict (cube (0 : Vec d) 0)) →
      (∀ x ∈ cube (0 : Vec d) 0, vecNorm (F x) ≤ M) →
      (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
        vecNorm (F x - F y) ≤ L * vecNorm (x - y)) →
      fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • e) ≠ ⊤ →
      fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • F x) ≠ ⊤ ∧
      fracFullNorm s 0 (cube (0 : Vec d) 0) (fun x ↦ h x • F x) ≤
        K * (M + L) * fracFullNorm s 0 (cube (0 : Vec d) 0) (fun x ↦ h x • e) := by
  obtain ⟨K, hK, H⟩ := sofrac_mul_le_aux (d := d) hs1
  refine ⟨K, hK, fun h F e M L he hM0 hL0 hL2 hM hL hX => ?_⟩
  have hmeas := hL2.aestronglyMeasurable
  set h' := hmeas.mk h with hh'
  have hae : h =ᵐ[volume.restrict (cube (0 : Vec d) 0)] h' := hmeas.ae_eq_mk
  have hF : (fun x ↦ h x • F x) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ h' x • F x := by
    filter_upwards [hae] with x hx; rw [hx]
  have he' : (fun x ↦ h x • e) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ h' x • e := by
    filter_upwards [hae] with x hx; rw [hx]
  rw [sofrac_seminorm_congr hF, sofrac_fullNorm_congr hF, sofrac_fullNorm_congr he']
  rw [sofrac_seminorm_congr he'] at hX
  exact H h' F e M L he hM0 hL0 hmeas.stronglyMeasurable_mk.measurable (hL2.ae_eq hae) hM hL hX

end IntermittentField
