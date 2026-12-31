module

public import Algsuperdiff.Section4.Support.AffineExcess
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.TriadicCube
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The dipole density and its representer (AZ Lemma `l.two.dipole`, 09:364-370, 09:407)

On the cube `z + (-s/2, s/2)^d` (the ball of radius `s/2` for the sup norm of `Vec d`) the slope
of the affine fit of `w` is the integral of `w` against `12 s^{-(d+2)} (x - z)`. For `w ∈ H¹₀` of a
larger domain, an integration by parts against the weight `(s/2)² - (x - z)_i²` turns this integral
into an integral of `∇w` against a bounded field.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise Topology

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The cube `z + □_l` is the sup-norm ball of radius `3^l / 2` about `z`. -/
theorem azDipole_cube_eq_ball (z : Vec d) (l : ℤ) :
    z +ᵥ openCubeSet (originCube d l) = Metric.ball z ((3 : ℝ) ^ l / 2) := by
  have hr : 0 < (3 : ℝ) ^ l / 2 := by positivity
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, Metric.mem_ball, dist_pi_lt_iff hr]
  refine forall_congr' fun i => ?_
  simp only [originCube, cubeScaleFactor, Pi.zero_apply, Int.cast_zero, vadd_eq_add,
    Pi.add_apply, Pi.neg_apply, Real.dist_eq, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The volume of the cube of side `s`. -/
theorem azDipole_volume_real_ball (z : Vec d) {s : ℝ} (hs : 0 < s) :
    volume.real (Metric.ball z (s / 2)) = s ^ d := by
  rw [measureReal_def, Real.volume_pi_ball z (half_pos hs), Fintype.card_fin,
    show 2 * (s / 2) = s by ring, ENNReal.toReal_ofReal (pow_nonneg hs.le d)]

/-- Cauchy–Schwarz against the constant function. -/
theorem azDipole_sq_setIntegral_le {A : Set (Vec d)} (hA : volume A ≠ ⊤) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict A)) :
    (∫ x in A, g x) ^ 2 ≤ volume.real A * ∫ x in A, g x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  rcases eq_or_ne (volume.real A) 0 with h0 | h0
  · have hz : volume.restrict A = 0 :=
      Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff hA).mp h0)
    simp [hz]
  have hpos : 0 < volume.real A := lt_of_le_of_ne measureReal_nonneg h0.symm
  set t := (∫ x in A, g x) / volume.real A with ht
  have h1 : Integrable g (volume.restrict A) := hg.integrable one_le_two
  have h2 : Integrable (fun x => g x ^ 2) (volume.restrict A) := hg.integrable_sq
  have h3 : 0 ≤ ∫ x in A, (g x ^ 2 - 2 * t * g x + t ^ 2) :=
    integral_nonneg fun x => by
      have : g x ^ 2 - 2 * t * g x + t ^ 2 = (g x - t) ^ 2 := by ring
      simp only [Pi.zero_apply, this, sq_nonneg]
  have h4 : Integrable (fun x => g x ^ 2 - 2 * t * g x) (volume.restrict A) :=
    h2.sub (h1.const_mul _)
  rw [integral_add h4 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul,
    setIntegral_const, smul_eq_mul] at h3
  have h5 : t * volume.real A = ∫ x in A, g x := by rw [ht]; field_simp
  have h6 := mul_nonneg hpos.le h3
  rw [← h5] at h6 ⊢
  nlinarith [h6]

/-- Integration by parts against the weight `r² - (x - z)_i²`, which vanishes on the two faces
of the cube normal to `e_i`. -/
private theorem azDipole_byParts_smooth (z : Vec d) {r : ℝ} (hr : 0 < r) (i : Fin d)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Metric.ball z r, (x i - z i) * ψ x =
      (1 / 2) * ∫ x in Metric.ball z r, (r ^ 2 - (x i - z i) ^ 2) * fderiv ℝ ψ x (basisVec i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  set a : Vec (n + 1) := fun j => z j - r
  set b : Vec (n + 1) := fun j => z j + r
  have hab : a ≤ b := fun j => show z j - r ≤ z j + r by linarith
  set q : Vec (n + 1) → ℝ := fun x => r ^ 2 - (x i - z i) ^ 2 with hq
  have hqd : ∀ x, HasFDerivAt q
      (-((2 • (x i - z i) ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) => ℝ) i)) x := fun x =>
    (((hasFDerivAt_apply i x).sub_const (z i)).pow 2).const_sub (r ^ 2)
  set F : Vec (n + 1) → ℝ := fun x => q x * ψ x with hF
  have hFd : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    (((hqd x).differentiableAt).mul (hψ.differentiable one_ne_zero x)).hasFDerivAt
  have hFx : ∀ x, fderiv ℝ F x (Pi.single i 1) =
      q x * fderiv ℝ ψ x (basisVec i) - 2 * ((x i - z i) * ψ x) := by
    intro x
    have h := (hqd x).mul (hψ.differentiable one_ne_zero x).hasFDerivAt
    have hb : (basisVec i : Vec (n + 1)) = Pi.single i 1 := by
      funext j; simp [basisVec, Pi.single_apply]
    rw [show fderiv ℝ F x = _ from h.fderiv, hb]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hqc : Continuous q := by fun_prop
  have hψ' : Continuous fun x => fderiv ℝ ψ x (basisVec i) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont1 : Continuous fun x => q x * fderiv ℝ ψ x (basisVec i) := hqc.mul hψ'
  have hcont2 : Continuous fun x : Vec (n + 1) => (x i - z i) * ψ x :=
    ((continuous_apply i).sub continuous_const).mul hψ.continuous
  have hsum : ∀ x, (∑ j, (if j = i then fderiv ℝ F x else 0) (Pi.single j 1)) =
      fderiv ℝ F x (Pi.single i 1) := by
    intro x
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), ite_eq_left rfl]
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun j x => if j = i then F x else 0) (fun j x => if j = i then fderiv ℝ F x else 0) ∅
    Set.countable_empty
    (fun j => by
      split
      · exact (hqc.mul hψ.continuous).continuousOn
      · exact continuousOn_const)
    (fun x _ j => by
      split
      · exact hFd x
      · exact hasFDerivAt_const (0 : ℝ) x)
    (by
      simp only [hsum, hFx]
      exact (hcont1.sub (continuous_const.mul hcont2)).integrableOn_Icc)
  have hface : ∀ (j : Fin (n + 1)) (c : ℝ), c = z i - r ∨ c = z i + r → ∀ y : Fin n → ℝ,
      (if j = i then F (j.insertNth c y) else 0) = 0 := by
    intro j c hc y
    split
    next h =>
      subst h
      have : q (j.insertNth c y) = 0 := by
        simp only [hq, Fin.insertNth_apply_same]
        rcases hc with rfl | rfl <;> ring
      simp [hF, this]
    next => rfl
  have hzero : ∫ x in Set.Icc a b, (q x * fderiv ℝ ψ x (basisVec i)
      - 2 * ((x i - z i) * ψ x)) = 0 := by
    simp only [hsum, hFx] at hdiv
    rw [hdiv]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : ∀ c : ℝ, (j = i → c = z i - r ∨ c = z i + r) →
        ∫ y in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          (if j = i then F (j.insertNth c y) else 0) = 0 := by
      intro c hc
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hj : j = i
      · exact hface j c (hc hj) y
      · simp [hj]
    rw [h (b j) (fun hj => Or.inr (by rw [hj])), h (a j) (fun hj => Or.inl (by rw [hj])),
      sub_self]
  have hae : (Metric.ball z r : Set (Vec (n + 1))) =ᵐ[volume] Set.Icc a b := by
    rw [ball_pi z hr]
    simp only [Real.ball_eq_Ioo]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have h1 : IntegrableOn (fun x => q x * fderiv ℝ ψ x (basisVec i)) (Set.Icc a b) :=
    hcont1.integrableOn_Icc
  have h2 : IntegrableOn (fun x => 2 * ((x i - z i) * ψ x)) (Set.Icc a b) :=
    (continuous_const.mul hcont2).integrableOn_Icc
  rw [integral_sub h1 h2, integral_const_mul] at hzero
  rw [setIntegral_congr_set hae, setIntegral_congr_set hae]
  linarith

/-- Pairing with a fixed `L²` function is continuous for `L²` convergence. -/
private theorem azDipole_tendsto_integral_mul {μ : Measure (Vec d)} {g f : Vec d → ℝ}
    {F : ℕ → Vec d → ℝ} (hg : MemLp g 2 μ) (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g x * F n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  have hLp : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).mpr h
  have key : ∀ (k : Vec d → ℝ) (hk : MemLp k 2 μ),
      inner ℝ (hg.toLp g) (hk.toLp k) = ∫ x, g x * k x ∂μ := by
    intro k hk
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have := (tendsto_const_nhds (x := hg.toLp g)).inner (𝕜 := ℝ) hLp
  simpa only [key] using this

private theorem azDipole_memLp_ball {z : Vec d} {r : ℝ} {g : Vec d → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Metric.ball z r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hM x (Metric.ball_subset_closedBall hx)

private theorem azDipole_byParts_h10 {U : Set (Vec d)} {z : Vec d} {r : ℝ} (hr : 0 < r)
    (hU : Metric.ball z r ⊆ U) (ψ : H10Function U) (i : Fin d) :
    ∫ x in Metric.ball z r, (x i - z i) * ψ x =
      (1 / 2) * ∫ x in Metric.ball z r,
        (r ^ 2 - (x i - z i) ^ 2) * ψ.toH1Function.grad x i := by
  have hle := Measure.restrict_mono_set volume hU
  have hc : ∀ n, ContDiff ℝ 1 (ψ.approx n) := fun n => (ψ.approx_smooth n).of_le (by simp)
  have happ : ∀ n, MemLp (ψ.approx n) 2 (volume.restrict (Metric.ball z r)) := fun n =>
    azDipole_memLp_ball (hc n).continuous
  have happ' : ∀ n, MemLp (fun x => fderiv ℝ (ψ.approx n) x (basisVec i)) 2
      (volume.restrict (Metric.ball z r)) := fun n =>
    azDipole_memLp_ball (((hc n).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hl := azDipole_tendsto_integral_mul
    (azDipole_memLp_ball (g := fun x : Vec d => x i - z i)
      ((continuous_apply i).sub continuous_const))
    happ (ψ.toH1Function.memL2.mono_measure hle)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ψ.tendsto_approx
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hle)
  have hr' := azDipole_tendsto_integral_mul
    (azDipole_memLp_ball (g := fun x : Vec d => r ^ 2 - (x i - z i) ^ 2) (by fun_prop))
    happ' ((ψ.toH1Function.gradMemL2 i).mono_measure hle)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ψ.tendsto_approx_grad i)
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hle)
  exact tendsto_nhds_unique hl
    ((hr'.const_mul (1 / 2)).congr fun n => (azDipole_byParts_smooth z hr i (hc n)).symm)

/-- **The representer**: for `ψ ∈ H¹₀(U)` and a cube of side `s` inside `U`, the dipole pairing
of `ψ` is the pairing of `∇ψ` with the field `6 s^{-(d+2)} e_i ((s/2)² - (x - z)_i²)`. -/
theorem azDipole_pairing_eq {U : Set (Vec d)} {z : Vec d} {s : ℝ} (hs : 0 < s)
    (hU : Metric.ball z (s / 2) ⊆ U) (ψ : H10Function U) (e : Vec d) :
    ∫ x in Metric.ball z (s / 2), 12 / s ^ (d + 2) * vecDot e (x - z) * ψ x =
      ∫ x in Metric.ball z (s / 2),
        vecDot (fun i => 6 / s ^ (d + 2) * e i * ((s / 2) ^ 2 - (x i - z i) ^ 2))
          (ψ.toH1Function.grad x) := by
  have hle := Measure.restrict_mono_set volume hU
  have h1 : ∀ i : Fin d, Integrable (fun x => (x i - z i) * ψ x)
      (volume.restrict (Metric.ball z (s / 2))) := fun i =>
    (azDipole_memLp_ball (g := fun x : Vec d => x i - z i)
      ((continuous_apply i).sub continuous_const)).integrable_mul
      (ψ.toH1Function.memL2.mono_measure hle)
  have h2 : ∀ i : Fin d,
      Integrable (fun x => ((s / 2) ^ 2 - (x i - z i) ^ 2) * ψ.toH1Function.grad x i)
        (volume.restrict (Metric.ball z (s / 2))) := fun i =>
    (azDipole_memLp_ball (g := fun x : Vec d => (s / 2) ^ 2 - (x i - z i) ^ 2)
      (by fun_prop)).integrable_mul ((ψ.toH1Function.gradMemL2 i).mono_measure hle)
  have hL : ∀ x : Vec d, 12 / s ^ (d + 2) * vecDot e (x - z) * ψ x =
      ∑ i, 12 / s ^ (d + 2) * e i * ((x i - z i) * ψ x) := by
    intro x
    simp only [vecDot, Pi.sub_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∀ x : Vec d,
      vecDot (fun i => 6 / s ^ (d + 2) * e i * ((s / 2) ^ 2 - (x i - z i) ^ 2))
          (ψ.toH1Function.grad x) =
        ∑ i, 6 / s ^ (d + 2) * e i *
          (((s / 2) ^ 2 - (x i - z i) ^ 2) * ψ.toH1Function.grad x i) :=
    fun x => Finset.sum_congr rfl fun i _ => by ring
  simp only [hL, hR]
  rw [integral_finsetSum _ fun i _ => (h1 i).const_mul _,
    integral_finsetSum _ fun i _ => (h2 i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, azDipole_byParts_h10 (half_pos hs) hU ψ i]
  ring

/-- The dipole pairing is controlled by the `L¹` norm of the gradient on the small cube. -/
theorem azDipole_abs_pairing_le {U : Set (Vec d)} {z : Vec d} {s : ℝ} (hs : 0 < s)
    (hU : Metric.ball z (s / 2) ⊆ U) (ψ : H10Function U) {e : Vec d} (he : vecNormSq e = 1) :
    |∫ x in Metric.ball z (s / 2), 12 / s ^ (d + 2) * vecDot e (x - z) * ψ x| ≤
      3 / 2 / s ^ d * ∫ x in Metric.ball z (s / 2),
        Real.sqrt (vecNormSq (ψ.toH1Function.grad x)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z (s / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hg : MemLp (fun x => Real.sqrt (vecNormSq (ψ.toH1Function.grad x))) 2
      (volume.restrict (Metric.ball z (s / 2))) := by
    have hi : ∀ i, MemLp (fun x => ψ.toH1Function.grad x i) 2
        (volume.restrict (Metric.ball z (s / 2))) := fun i =>
      (ψ.toH1Function.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hU)
    have hsq : Integrable (fun x => vecNormSq (ψ.toH1Function.grad x))
        (volume.restrict (Metric.ball z (s / 2))) := by
      simp only [vecNormSq, vecDot]
      exact integrable_finsetSum _ fun i _ => (hi i).integrable_mul (hi i)
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hsq.aestronglyMeasurable)).mpr ?_
    refine hsq.congr (Eventually.of_forall fun x => ?_)
    exact (Real.sq_sqrt (vecNormSq_nonneg _)).symm
  rw [azDipole_pairing_eq hs hU ψ e, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.integrable one_le_two).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  set G : Vec d := fun i => 6 / s ^ (d + 2) * e i * ((s / 2) ^ 2 - (x i - z i) ^ 2) with hG
  have hGsq : vecNormSq G ≤ (3 / 2 / s ^ d) ^ 2 := by
    have hGi : ∀ i, G i * G i ≤ (3 / 2 / s ^ d) ^ 2 * (e i * e i) := by
      intro i
      have hxi : |x i - z i| ≤ s / 2 := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist x z i).trans (Metric.mem_ball.mp hx).le
      have hw0 : 0 ≤ (s / 2) ^ 2 - (x i - z i) ^ 2 := by
        have := sq_le_sq' (abs_le.mp hxi).1 (abs_le.mp hxi).2
        linarith
      have hw : (s / 2) ^ 2 - (x i - z i) ^ 2 ≤ (s / 2) ^ 2 := by
        linarith [sq_nonneg (x i - z i)]
      have heq : (3 / 2 / s ^ d) ^ 2 * (e i * e i) =
          (6 / s ^ (d + 2) * e i * (s / 2) ^ 2) ^ 2 := by
        rw [pow_add]; field_simp; ring
      rw [heq, ← sq, hG, mul_pow, mul_pow (6 / s ^ (d + 2) * e i)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw 2) (sq_nonneg _)
    simp only [vecNormSq, vecDot] at he ⊢
    refine (Finset.sum_le_sum fun i _ => hGi i).trans_eq ?_
    rw [← Finset.mul_sum, he, mul_one]
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt (sq_vecDot_le_vecNormSq_mul_vecNormSq G _) |>.trans ?_
  rw [Real.sqrt_mul (vecNormSq_nonneg G)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by positivity, hGsq⟩) (Real.sqrt_nonneg _)

/-- **The slope of the affine fit** (09:365): on the cube of side `s` about `z`, the integral of
`w` against the dipole density `12 s^{-(d+2)} e·(x - z)` is `e·∇ℓ(w, W)`. -/
theorem azDipole_integral_eq_affineSlope {z : Vec d} {s : ℝ} (hs : 0 < s) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict (Metric.ball z (s / 2)))) {c : ℝ} {g : Vec d}
    (hmin : IsAffineMinimizer (Metric.ball z (s / 2)) w c g) (e : Vec d) :
    ∫ x in Metric.ball z (s / 2), 12 / s ^ (d + 2) * vecDot e (x - z) * w x = vecDot e g := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z (s / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hr := half_pos hs
  have hvol := azDipole_volume_real_ball z hs
  have hh : ∀ i : Fin d, MemLp (fun x : Vec d => x i - z i) 2
      (volume.restrict (Metric.ball z (s / 2))) := fun i =>
    azDipole_memLp_ball ((continuous_apply i).sub continuous_const)
  have h0 : ∀ i : Fin d, ∫ x in Metric.ball z (s / 2), (x i - z i) = 0 := by
    intro i
    have := azDipole_byParts_smooth z hr i (ψ := fun _ => 1) contDiff_const
    simpa using this
  have hmom : ∀ i j : Fin d, ∫ x in Metric.ball z (s / 2), (x i - z i) * (x j - z j) =
      if i = j then s ^ (d + 2) / 12 else 0 := by
    intro i j
    have h := azDipole_byParts_smooth z hr i (ψ := fun x => x j - z j)
      ((contDiff_apply ℝ ℝ j).sub contDiff_const)
    have hD : ∀ x : Vec d, fderiv ℝ (fun y : Vec d => y j - z j) x (basisVec i) =
        if i = j then 1 else 0 := by
      intro x
      rw [((hasFDerivAt_apply j x).sub_const (z j)).fderiv]
      simp [basisVec, Pi.single_apply, eq_comm]
    simp only [hD] at h
    split
    next hij =>
      subst hij
      have hc : Integrable (fun _ : Vec d => (s / 2) ^ 2)
          (volume.restrict (Metric.ball z (s / 2))) := integrable_const _
      have hsq : Integrable (fun x : Vec d => (x i - z i) * (x i - z i))
          (volume.restrict (Metric.ball z (s / 2))) := (hh i).integrable_mul (hh i)
      simp only [ite_true, mul_one, sq (_ - _ : ℝ)] at h
      rw [integral_sub hc hsq, setIntegral_const, hvol, smul_eq_mul] at h
      rw [pow_add]
      linear_combination (2 / 3 : ℝ) * h
    next hij => simpa [hij] using h
  set res : Vec d → ℝ := fun x => w x - affineEval c g x with hres
  have haff : ∀ (c' : ℝ) (g' : Vec d), MemLp (affineEval c' g') 2
      (volume.restrict (Metric.ball z (s / 2))) := fun c' g' =>
    azDipole_memLp_ball (by unfold affineEval vecDot; fun_prop)
  have hresL : MemLp res 2 (volume.restrict (Metric.ball z (s / 2))) := hw.sub (haff c g)
  -- the residual is orthogonal to the centred coordinates
  have horth : ∀ i : Fin d, ∫ x in Metric.ball z (s / 2), res x * (x i - z i) = 0 := by
    intro i
    set A := ∫ x in Metric.ball z (s / 2), res x * (x i - z i) with hA
    have hB : ∫ x in Metric.ball z (s / 2), (x i - z i) * (x i - z i) = s ^ (d + 2) / 12 := by
      simpa using hmom i i
    set B := s ^ (d + 2) / 12 with hBdef
    have hBpos : 0 < B := by positivity
    set t := A / B with ht
    have haffEq : ∀ x, affineEval (c - t * z i) (g + Pi.single i t) x =
        affineEval c g x + t * (x i - z i) := by
      intro x
      have : vecDot (g + Pi.single i t) x = vecDot g x + t * x i := by
        simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [affineEval, this]; ring
    have hle : affineDistOn (Metric.ball z (s / 2)) w c g ≤
        affineDistOn (Metric.ball z (s / 2)) w (c - t * z i) (g + Pi.single i t) :=
      le_of_eq_of_le hmin (affineExcessRaw_le_affineDistOn _ _ _ _)
    rw [affineDistOn, affineDistOn, normalizedL2On, normalizedL2On,
      Real.sqrt_le_sqrt_iff (volumeAverage_sq_nonneg _ _)] at hle
    simp only [volumeAverage, ← measureReal_def, hvol, haffEq] at hle
    have hle' := le_of_mul_le_mul_left hle (inv_pos.mpr (pow_pos hs d))
    have e1 : (fun x => (w x - (affineEval c g x + t * (x i - z i))) ^ 2) =
        fun x => res x ^ 2 - 2 * t * (res x * (x i - z i))
          + t ^ 2 * ((x i - z i) * (x i - z i)) := by
      funext x; simp only [hres]; ring
    have i1 : Integrable (fun x => res x ^ 2) (volume.restrict (Metric.ball z (s / 2))) :=
      hresL.integrable_sq
    have i2 : Integrable (fun x => 2 * t * (res x * (x i - z i)))
        (volume.restrict (Metric.ball z (s / 2))) := (hresL.integrable_mul (hh i)).const_mul _
    have i3 : Integrable (fun x => t ^ 2 * ((x i - z i) * (x i - z i)))
        (volume.restrict (Metric.ball z (s / 2))) := ((hh i).integrable_mul (hh i)).const_mul _
    have i12 : Integrable (fun x => res x ^ 2 - 2 * t * (res x * (x i - z i)))
        (volume.restrict (Metric.ball z (s / 2))) := i1.sub i2
    rw [e1, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      ← hA, hB] at hle'
    have htB : t * B = A := by rw [ht]; field_simp
    have h2 : t ^ 2 * B ≤ 0 := by
      have : ∫ x in Metric.ball z (s / 2), (w x - affineEval c g x) ^ 2 =
          ∫ x in Metric.ball z (s / 2), res x ^ 2 := rfl
      rw [this, ← htB] at hle'
      linarith
    have ht0 : t = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left h2 hBpos) (sq_nonneg t))
    rw [← htB, ht0, zero_mul]
  have hslope : ∀ i : Fin d, ∫ x in Metric.ball z (s / 2), (x i - z i) * w x =
      g i * (s ^ (d + 2) / 12) := by
    intro i
    have hdec : (fun x => (x i - z i) * w x) = fun x => res x * (x i - z i)
        + ((c + vecDot g z) * (x i - z i) + ∑ j, g j * ((x j - z j) * (x i - z i))) := by
      funext x
      have : ∑ j, g j * ((x j - z j) * (x i - z i)) =
          (vecDot g x - vecDot g z) * (x i - z i) := by
        simp only [vecDot, ← Finset.sum_sub_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [hres, affineEval, this]; ring
    have i1 : Integrable (fun x => res x * (x i - z i))
        (volume.restrict (Metric.ball z (s / 2))) := hresL.integrable_mul (hh i)
    have i2 : Integrable (fun x : Vec d => (c + vecDot g z) * (x i - z i))
        (volume.restrict (Metric.ball z (s / 2))) := ((hh i).integrable one_le_two).const_mul _
    have i3 : ∀ j, Integrable (fun x : Vec d => g j * ((x j - z j) * (x i - z i)))
        (volume.restrict (Metric.ball z (s / 2))) := fun j =>
      ((hh j).integrable_mul (hh i)).const_mul _
    have i4 : Integrable (fun x : Vec d => ∑ j, g j * ((x j - z j) * (x i - z i)))
        (volume.restrict (Metric.ball z (s / 2))) := integrable_finsetSum _ fun j _ => i3 j
    have i24 : Integrable (fun x : Vec d => (c + vecDot g z) * (x i - z i)
          + ∑ j, g j * ((x j - z j) * (x i - z i)))
        (volume.restrict (Metric.ball z (s / 2))) := i2.add i4
    rw [hdec, integral_add i1 i24, integral_add i2 i4, integral_const_mul,
      integral_finsetSum _ fun j _ => i3 j, horth, h0]
    simp only [integral_const_mul, hmom, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, zero_add]
  have hL : ∀ x : Vec d, 12 / s ^ (d + 2) * vecDot e (x - z) * w x =
      ∑ i, 12 / s ^ (d + 2) * e i * ((x i - z i) * w x) := by
    intro x
    simp only [vecDot, Pi.sub_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have i5 : ∀ i : Fin d, Integrable (fun x => (x i - z i) * w x)
      (volume.restrict (Metric.ball z (s / 2))) := fun i => (hh i).integrable_mul hw
  simp only [hL]
  rw [integral_finsetSum _ fun i _ => (i5 i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hslope]
  field_simp

end AnomalousScaling.TwoLevel
