module

public import AnomalousScaling.Ext.Statements.NegativeBesov
public import Homogenization.Multiscale.NormalizedNorms
public import Homogenization.Sobolev.W1p.Definitions
import AnomalousScaling.Ext.Statements.GradientEmbedding
import AnomalousScaling.Ext.Statements.MeanDifference
import AnomalousScaling.Ext.Statements.TypeP
import Homogenization.Besov.Negative
import Homogenization.Besov.Poincare.Projection
import Homogenization.Sobolev.W1p.BasicLemmas
import Homogenization.Sobolev.Fractional.ShellGeometry

/-!
# The oscillation of a `W^{1,p}` function and the diagonal negative Besov norm of its gradient

On a triadic cube of side `L`, for `0 < s ≤ 1` and `1 ≤ p < ∞`,
`‖u - (u)‖_{L^p} ≤ C(d) p s^{-1} L^s [∇u]_{B^{s-1}_{p,p}}`.

For `p ≥ 2` this follows from (C.14) of ABK26 and Hölder's inequality over the scales. For `p ≤ 2`
the constant of (C.14) is not available; the increments of the means over the scales are bounded
through the gradient, and are summed with the inequality of von Bahr and Esseen for martingales.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The term of the scale `k` in the negative seminorm. -/
private noncomputable def scaleTerm (Q : TriadicCube d) (s p : ℝ) (F : Vec d → Vec d) (k : ℕ) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ (1 - s) * cubeMeansNorm Q p F k)

private theorem negBesov_eq (Q : TriadicCube d) (s p : ℝ) (F : Vec d → Vec d) :
    negBesovESeminorm Q (1 - s) p p F = (∑' k, scaleTerm Q s p F k ^ p) ^ (1 / p) := rfl

/-! ### Exponents `p ≥ 2` -/

private theorem exists_of_two_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (s p : ℝ), 0 < s → s ≤ 1 → 2 ≤ p →
      ∀ u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p),
      eLpNorm (cubeFluctuation Q u) (ENNReal.ofReal p) (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * p / s * cubeScaleFactor Q ^ s) *
          negBesovESeminorm Q (1 - s) p p u.grad := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fluctuation_le_negBesov_one d
  refine ⟨C * 3, by positivity, fun Q s p hs hs1 hp u ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  have hfin : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp
  let w : H1Function (openCubeSet Q) :=
    { toFun := u.toFun
      grad := u.grad
      memL2 := u.memLp.mono_exponent h2
      gradMemL2 := fun i ↦ (u.gradMemLp i).mono_exponent h2
      hasWeakGradient := u.hasWeakGradient }
  refine (h Q w p hp).trans ?_
  rw [negBesovESeminorm_one, negBesov_eq]
  set G := ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s))
  have hG : G ≤ ENNReal.ofReal (3 / s) := tsum_three_rpow_neg_le hs hs1
  have hG1 : 1 ≤ ENNReal.ofReal (3 / s) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ hs]
    linarith
  have hterm : ∀ k, ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ (1 : ℝ) *
      cubeMeansNorm Q p w.grad k) = ENNReal.ofReal (cubeScaleFactor Q ^ s) *
        (ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s)) * scaleTerm Q s p u.grad k) := by
    intro k
    rw [scaleTerm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : (cubeScaleFactor Q / 3 ^ k) ^ (1 : ℝ) =
        cubeScaleFactor Q ^ s * ((3 : ℝ) ^ k) ^ (-s) * (cubeScaleFactor Q / 3 ^ k) ^ (1 - s) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow hQ.le (by positivity),
        ← Real.rpow_add (by positivity), add_sub_cancel]
    rw [h1]
    ring
  simp only [hterm]
  rw [ENNReal.tsum_mul_left]
  have hJ : ∑' k, ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s)) * scaleTerm Q s p u.grad k ≤
      ENNReal.ofReal (3 / s) * (∑' k, scaleTerm Q s p u.grad k ^ p) ^ (1 / p) := by
    have h1 := tsum_mul_rpow_le (p := p) (by linarith)
      (fun k : ℕ ↦ ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s))) (scaleTerm Q s p u.grad)
    have h2 : (∑' k, ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s)) * scaleTerm Q s p u.grad k) ^ p ≤
        (ENNReal.ofReal (3 / s) * (∑' k, scaleTerm Q s p u.grad k ^ p) ^ (1 / p)) ^ p := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
      refine h1.trans (mul_le_mul' ?_ (ENNReal.tsum_le_tsum fun k ↦ ?_))
      · exact (ENNReal.rpow_le_rpow hG (by linarith)).trans
          (ENNReal.rpow_le_rpow_of_exponent_le hG1 (by linarith))
      · refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
        exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
    exact (ENNReal.rpow_le_rpow_iff hp0).1 h2
  calc ENNReal.ofReal (C * p) * (ENNReal.ofReal (cubeScaleFactor Q ^ s) *
        ∑' k, ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s)) * scaleTerm Q s p u.grad k)
      ≤ ENNReal.ofReal (C * p) * (ENNReal.ofReal (cubeScaleFactor Q ^ s) *
        (ENNReal.ofReal (3 / s) * (∑' k, scaleTerm Q s p u.grad k ^ p) ^ (1 / p))) := by gcongr
    _ = _ := by
        rw [show C * 3 * p / s * cubeScaleFactor Q ^ s =
            C * p * (cubeScaleFactor Q ^ s * (3 / s)) by ring,
          ENNReal.ofReal_mul (p := C * p) (by positivity),
          ENNReal.ofReal_mul (p := cubeScaleFactor Q ^ s) (by positivity)]
        ring

/-! ### Exponents `p ≤ 2` -/

private noncomputable def stepConstant (d : ℕ) : ℝ := 3 ^ d * d * (12 * d + 1)

/-- The mean of the `p`-th powers of the increments between the scales `k` and `k + 1`. -/
private noncomputable def increment (Q : TriadicCube d) (p : ℝ) (v : Vec d → ℝ) (k : ℕ) : ℝ :=
  descendantsAverage Q k fun R ↦
    descendantsAverage R 1 fun S ↦ |cubeAverage S v - cubeAverage R v| ^ p

private theorem mean_abs_le (Q : TriadicCube d) {p : ℝ} (hp : 1 ≤ p) (F : Vec d → Vec d) (k : ℕ) :
    descendantsAverage Q k (fun T ↦ vecNorm (cubeAverageVec T F)) ≤ cubeMeansNorm Q p F k := by
  have h := cubeMeansNorm_le_mul (p := p) (q := 1) (θ := 0) (d := d) (by linarith) one_pos le_rfl
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (by
      rw [div_one, sub_nonpos]
      exact (div_le_one (by linarith)).2 hp)) Q F k
  rw [Real.rpow_zero, one_mul] at h
  refine le_trans (le_of_eq ?_) h
  simp only [cubeMeansNorm, Real.rpow_one, div_one]

private theorem abs_sub_rpow_le {R S : TriadicCube d} (hS : S ∈ descendantsAtDepth R 1) {s p : ℝ}
    (hs : 0 < s) (hp : 1 ≤ p) (u : W1pFunction (openCubeSet R) (ENNReal.ofReal p)) :
    ENNReal.ofReal (|cubeAverage S u - cubeAverage R u| ^ p) ≤
      ENNReal.ofReal (stepConstant d * cubeScaleFactor R) ^ p *
        (∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s))) ^ (p - 1) *
        ∑' n : ℕ, ENNReal.ofReal ((((3 : ℝ) ^ n) ^ (-(1 - s))) ^ p *
          cubeMeansNorm R p u.grad (n + 1) ^ p) := by
  have hp0 : 0 < p := by linarith
  have h1 := abs_cubeAverage_child_sub_le hS (by simpa using hp) ENNReal.ofReal_ne_top u
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  refine (ENNReal.rpow_le_rpow h1 hp0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc (ENNReal.ofReal _ ^ p)]
  refine mul_le_mul' le_rfl ?_
  have h2 : ∀ n : ℕ, ENNReal.ofReal ((3 ^ n)⁻¹ *
      descendantsAverage R (n + 1) fun T ↦ vecNorm (cubeAverageVec T u.grad)) ≤
      ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s)) *
        ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-(1 - s)) * cubeMeansNorm R p u.grad (n + 1)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add (by positivity),
      show -s + -(1 - s) = -1 by ring, Real.rpow_neg_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mean_abs_le R hp _ _)
      (by positivity))
  refine (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum h2) hp0.le).trans
    ((tsum_mul_rpow_le hp _ _).trans (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n ↦ ?_)))
  have h0 := cubeMeansNorm_nonneg R p u.grad (n + 1)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) h0) hp0.le,
    Real.mul_rpow (by positivity) h0]
  refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)

private theorem increment_le {Q : TriadicCube d} {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    (u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p)) (k : ℕ) :
    ENNReal.ofReal (increment Q p u k) ≤
      ENNReal.ofReal (3 * stepConstant d * cubeScaleFactor Q ^ s) ^ p *
        (∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s))) ^ (p - 1) *
        (ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s)) * ∑' n, scaleTerm Q s p u.grad n ^ p) := by
  have hp0 : 0 < p := by linarith
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  have hK : 0 ≤ stepConstant d := by unfold stepConstant; positivity
  set G := ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s))
  set l := cubeScaleFactor Q / 3 ^ k with hl
  have hl0 : 0 < l := by positivity
  have hM : ∀ (R : TriadicCube d) (n : ℕ), 0 ≤ (((3 : ℝ) ^ n) ^ (-(1 - s))) ^ p *
      cubeMeansNorm R p u.grad (n + 1) ^ p := fun R n ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (cubeMeansNorm_nonneg _ _ _ _) _)
  have hF : ∀ R : TriadicCube d, 0 ≤ descendantsAverage R 1 fun S ↦
      |cubeAverage S u - cubeAverage R u| ^ p := fun R ↦
    descendantsAverage_nonneg R 1 _ fun S _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  -- the mean over the children
  have h1 : ∀ R ∈ descendantsAtDepth Q k,
      ENNReal.ofReal (descendantsAverage R 1 fun S ↦ |cubeAverage S u - cubeAverage R u| ^ p) ≤
        ENNReal.ofReal (stepConstant d * l) ^ p * G ^ (p - 1) *
          ∑' n : ℕ, ENNReal.ofReal ((((3 : ℝ) ^ n) ^ (-(1 - s))) ^ p *
            cubeMeansNorm R p u.grad (n + 1) ^ p) := by
    intro R hR
    have hlR : cubeScaleFactor R = l := cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR
    have hD : ((descendantsAtDepth R 1).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (descendantsAtDepth_nonempty R 1))
    refine (ofReal_mean_le_tsum (c := ENNReal.ofReal (stepConstant d * l) ^ p * G ^ (p - 1))
      (fun S _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (G := fun n _ ↦ (((3 : ℝ) ^ n) ^ (-(1 - s))) ^ p * cubeMeansNorm R p u.grad (n + 1) ^ p)
      (fun n _ _ ↦ hM R n) fun S hS ↦ ?_).trans (le_of_eq ?_)
    · have h2 := abs_sub_rpow_le hS hs hp (u.restrict (isOpen_openCubeSet R)
        (openCubeSet_subset_of_mem_descendantsAtDepth hR))
      rw [hlR] at h2
      exact h2
    · refine congrArg _ (tsum_congr fun n ↦ ?_)
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hD]
  refine (ofReal_mean_le_tsum (fun R _ ↦ hF R) (fun n R _ ↦ hM R n) h1).trans ?_
  rw [mul_right_comm, mul_right_comm _ (G ^ (p - 1))]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.tsum_mul_left]
  have h3 : ∀ n, ENNReal.ofReal (stepConstant d * l) ^ p *
      ENNReal.ofReal (((descendantsAtDepth Q k).card : ℝ)⁻¹ * ∑ R ∈ descendantsAtDepth Q k,
        (((3 : ℝ) ^ n) ^ (-(1 - s))) ^ p * cubeMeansNorm R p u.grad (n + 1) ^ p) ≤
      ENNReal.ofReal (3 * stepConstant d * cubeScaleFactor Q ^ s) ^ p *
        ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s)) * scaleTerm Q s p u.grad (k + (n + 1)) ^ p := by
    intro n
    set M := cubeMeansNorm Q p u.grad (k + (n + 1)) with hMdef
    have hM0 : 0 ≤ M := cubeMeansNorm_nonneg _ _ _ _
    have hmean : ((descendantsAtDepth Q k).card : ℝ)⁻¹ * ∑ R ∈ descendantsAtDepth Q k,
        (((3 : ℝ) ^ n) ^ (-(1 - s))) ^ p * cubeMeansNorm R p u.grad (n + 1) ^ p =
        ((((3 : ℝ) ^ n) ^ (-(1 - s))) * M) ^ p := by
      rw [← Finset.mul_sum, mul_left_comm, Real.mul_rpow (by positivity) hM0, hMdef,
        cubeMeansNorm_rpow Q hp0, descendantsAverage_add_eq_descendantsAverage_descendantsAverage]
      simp only [cubeMeansNorm_rpow _ hp0]
      rfl
    have hw : 0 ≤ ((3 : ℝ) ^ k) ^ (-s) := by positivity
    have hw1 : ((3 : ℝ) ^ k) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
    have hreal : stepConstant d * l * (((3 : ℝ) ^ n) ^ (-(1 - s)) * M) ≤
        3 * stepConstant d * cubeScaleFactor Q ^ s * ((3 : ℝ) ^ k) ^ (-s) *
          ((cubeScaleFactor Q / 3 ^ (k + (n + 1))) ^ (1 - s) * M) := by
      have e1 : l = cubeScaleFactor Q ^ s * ((3 : ℝ) ^ k) ^ (-s) * l ^ (1 - s) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          ← Real.div_rpow hQ.le (by positivity), ← hl, ← Real.rpow_add hl0, add_sub_cancel,
          Real.rpow_one]
      have e2 : l ^ (1 - s) * ((3 : ℝ) ^ n) ^ (-(1 - s)) ≤
          3 * (cubeScaleFactor Q / 3 ^ (k + (n + 1))) ^ (1 - s) := by
        have e3 : cubeScaleFactor Q / 3 ^ (k + (n + 1)) = l / 3 ^ n / 3 := by
          rw [hl, pow_add, pow_succ]
          field_simp
        rw [e3, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          ← Real.div_rpow hl0.le (by positivity), Real.div_rpow (x := l / 3 ^ n) (by positivity)
            (by norm_num)]
        have e4 : (3 : ℝ) ^ (1 - s) ≤ 3 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
            (by linarith : 1 - s ≤ 1)
        rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
        gcongr
      calc stepConstant d * l * (((3 : ℝ) ^ n) ^ (-(1 - s)) * M)
          = stepConstant d * (cubeScaleFactor Q ^ s * ((3 : ℝ) ^ k) ^ (-s)) *
              (l ^ (1 - s) * ((3 : ℝ) ^ n) ^ (-(1 - s))) * M := by
            conv_lhs => rw [e1]
            ring
        _ ≤ stepConstant d * (cubeScaleFactor Q ^ s * ((3 : ℝ) ^ k) ^ (-s)) *
              (3 * (cubeScaleFactor Q / 3 ^ (k + (n + 1))) ^ (1 - s)) * M := by gcongr
        _ = _ := by ring
    rw [hmean, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) hM0) hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hreal) hp0.le).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
    exact (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.2 hw1) hp).trans_eq
      (ENNReal.rpow_one _)
  refine (ENNReal.tsum_le_tsum h3).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ ↦ k + (n + 1)) (fun a b h ↦ by simpa using h)
    fun i ↦ scaleTerm Q s p u.grad i ^ p

private theorem means_le_sum_increment {Q : TriadicCube d} {v : Vec d → ℝ}
    (hv : IntegrableOn v (cubeSet Q)) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (n : ℕ) :
    descendantsAverage Q n (fun S ↦ |cubeAverage S v - cubeAverage Q v| ^ p) ≤
      4 * ∑ k ∈ Finset.range n, increment Q p v k := by
  induction n with
  | zero =>
    have hp0 : p ≠ 0 := by linarith
    simp [descendantsAverage, descendantsAtDepth, hp0]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, increment, ← descendantsAverage_mul_left,
      descendantsAverage_add_eq_descendantsAverage_descendantsAverage]
    have hstep : descendantsAverage Q n (fun R ↦ descendantsAverage R 1 fun S ↦
        |cubeAverage S v - cubeAverage Q v| ^ p) ≤
        descendantsAverage Q n fun R ↦ |cubeAverage R v - cubeAverage Q v| ^ p +
          4 * descendantsAverage R 1 fun S ↦ |cubeAverage S v - cubeAverage R v| ^ p := by
      refine descendantsAverage_le_descendantsAverage Q n fun R hR ↦ ?_
      have hvR := hv.mono_set (cubeSet_subset_of_mem_descendantsAtDepth hR)
      have hD : (0 : ℝ) < (descendantsAtDepth R 1).card :=
        Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty R 1))
      have hx : ∑ S ∈ descendantsAtDepth R 1, (cubeAverage S v - cubeAverage R v) = 0 := by
        have h1 := cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R 1 _ hvR
        simp only [descendantsAverage] at h1
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h1,
          mul_inv_cancel_left₀ hD.ne', sub_self]
      have h2 := sum_abs_add_rpow_le (descendantsAtDepth R 1) hp hp2
        (cubeAverage R v - cubeAverage Q v) hx
      simp only [sub_add_sub_cancel'] at h2
      simp only [descendantsAverage]
      rw [inv_mul_le_iff₀ hD, mul_add]
      refine h2.trans (le_of_eq ?_)
      field_simp
    refine hstep.trans ?_
    have hadd : ∀ F G : TriadicCube d → ℝ, descendantsAverage Q n (fun R ↦ F R + G R) =
        descendantsAverage Q n F + descendantsAverage Q n G := fun F G ↦ by
      simp only [descendantsAverage, Finset.sum_add_distrib, mul_add]
    rw [hadd]
    gcongr

private theorem eLpNorm_le_of_le_two {Q : TriadicCube d} {s p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p)) :
    eLpNorm (cubeFluctuation Q u) (ENNReal.ofReal p) (normalizedCubeMeasure Q) ≤
      ENNReal.ofReal (36 * stepConstant d / s * cubeScaleFactor Q ^ s) *
        negBesovESeminorm Q (1 - s) p p u.grad := by
  have hp0 : 0 < p := by linarith
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  have hK : 0 ≤ stepConstant d := by unfold stepConstant; positivity
  have hv : IntegrableOn u (cubeSet Q) := by
    have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
      rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact u.memLp.integrable (by simpa using hp)
  rw [negBesov_eq]
  set G := ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s)) with hGdef
  set Y := ∑' n, scaleTerm Q s p u.grad n ^ p
  set A := ENNReal.ofReal (3 * stepConstant d * cubeScaleFactor Q ^ s)
  have hG : G ≤ ENNReal.ofReal (3 / s) := tsum_three_rpow_neg_le hs hs1
  have hG0 : G ≠ 0 := by
    have h1 : (1 : ℝ≥0∞) ≤ G := by
      have := ENNReal.le_tsum (f := fun n : ℕ ↦ ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s))) 0
      simpa using this
    exact (zero_lt_one.trans_le h1).ne'
  have hGtop : G ≠ ∞ := (hG.trans_lt ENNReal.ofReal_lt_top).ne
  have hbound : ∀ n, ENNReal.ofReal (descendantsAverage Q n fun S ↦
      |cubeAverage S u - cubeAverage Q u| ^ p) ≤ (4 * A * G) ^ p * Y := by
    intro n
    have h0 : ∀ k, 0 ≤ increment Q p u k := fun k ↦ descendantsAverage_nonneg Q k _ fun R _ ↦
      descendantsAverage_nonneg R 1 _ fun S _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc ENNReal.ofReal (descendantsAverage Q n fun S ↦
          |cubeAverage S u - cubeAverage Q u| ^ p)
        ≤ ENNReal.ofReal (4 * ∑ k ∈ Finset.range n, increment Q p u k) :=
          ENNReal.ofReal_le_ofReal (means_le_sum_increment hv hp hp2 n)
      _ = 4 * ∑ k ∈ Finset.range n, ENNReal.ofReal (increment Q p u k) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h0 k]
          norm_num
      _ ≤ 4 * ∑ k ∈ Finset.range n, A ^ p * G ^ (p - 1) *
            (ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-s)) * Y) := by
          gcongr with k
          exact increment_le hs hp u k
      _ ≤ 4 * (A ^ p * G ^ (p - 1) * (G * Y)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          gcongr
          exact ENNReal.sum_le_tsum _
      _ = 4 * A ^ p * G ^ p * Y := by
          have : G ^ p = G ^ (p - 1) * G := by
            conv_rhs => rw [← ENNReal.rpow_one G, ← ENNReal.rpow_mul, one_mul]
            rw [← ENNReal.rpow_add _ _ hG0 hGtop, sub_add_cancel]
          rw [this]
          ring
      _ ≤ (4 * A * G) ^ p * Y := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          gcongr
          simpa using ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 4) hp
  refine (eLpNorm_fluctuation_le_of_means hv hp0 hbound).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine mul_le_mul' ?_ le_rfl
  calc 4 * A * G ≤ 4 * A * ENNReal.ofReal (3 / s) := by gcongr
    _ = _ := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- On every triadic cube `Q`, for `0 < s ≤ 1`, `1 ≤ p < ∞` and `u ∈ W^{1,p}(Q)`:
`‖u - (u)_Q‖_{L^p(Q)} ≤ C(d) p s^{-1} 3^{sm} [∇u]_{B^{s-1}_{p,p}(Q)}`. -/
theorem exists_eLpNorm_fluctuation_le_negBesov_diagonal (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (s p : ℝ), 0 < s → s ≤ 1 → 1 ≤ p →
      ∀ u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p),
      eLpNorm (cubeFluctuation Q u) (ENNReal.ofReal p) (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * p / s * cubeScaleFactor Q ^ s) *
          negBesovESeminorm Q (1 - s) p p u.grad := by
  obtain ⟨C, hC, h⟩ := exists_of_two_le d
  have hK : 0 ≤ stepConstant d := by unfold stepConstant; positivity
  refine ⟨C + 36 * stepConstant d, by positivity, fun Q s p hs hs1 hp u ↦ ?_⟩
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  rcases le_total p 2 with hp2 | hp2
  · refine (eLpNorm_le_of_le_two hs hs1 hp hp2 u).trans (mul_le_mul' ?_ le_rfl)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hs.le) (by positivity))
    calc 36 * stepConstant d ≤ (C + 36 * stepConstant d) * 1 := by linarith
      _ ≤ _ := by gcongr
  · refine (h Q s p hs hs1 hp2 u).trans (mul_le_mul' ?_ le_rfl)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hs.le) (by positivity))
    gcongr
    linarith

end AnomalousScaling
