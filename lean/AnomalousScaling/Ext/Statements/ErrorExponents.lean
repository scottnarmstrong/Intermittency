module

public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import AnomalousScaling.Ext.Statements.GeometricNorm
import AnomalousScaling.Prelim.HomogDet.Identities
import Algsuperdiff.Section3.Provider.ErrorComparison.InftyToQ
import Algsuperdiff.Section3.Provider.ErrorComparison.MaxFormInfinity
import Algsuperdiff.Section3.Provider.ErrorComparison.OneCube
import Homogenization.Besov.Poincare.Projection

/-!
# The homogenization error for general exponents

The elementary displays of ABK26, Section 2.5, on `ℰ_{s,p,q}(□_m, n; a, a₀)`, which Lemma 5.2(j)
cites, for general exponents and every family of uniformly elliptic coefficients on the triadic
cubes. The library has them for `p = ∞` and finite `q` only.

* (2.54): `rpow_normalizedBlockResponseMax_le_homogenizationErrorOnCube` and
  `homogenizationErrorOnCube_le_of_lt`, for `p ∈ [2, ∞]` and `q ∈ [1, ∞]`;
* (2.55): `homogenizationErrorOnCube_infinity_le_of_mem_descendantsAtScale` for `q ∈ [1, ∞]`, and
  `descendantsAverage_homogenizationErrorOnCube_le` for `1 ≤ q ≤ p < ∞`;
* (2.56): `homogenizationError_infinity_finite_le` and `homogenizationError_infinity_infinity_le`;
* (2.57): `homogenizationErrorOnCube_infinity_finite_le_of_le`.

The second line of (2.55) is printed for all `q ∈ [1, ∞]`, but it is false for `q > p`: if the
subcubes have errors concentrated at different depths, the mean of their `ℓ^q(L^p)` norms is not
bounded by the `ℓ^q(L^p)` norm on the large cube. The condition `q ≤ p` is therefore needed.
-/

public section

open Homogenization hiding MultiscaleExponent scaleResponseAtScale HomogenizationErrorOnCube
  HomogenizationError geometricWeight geometricDiscount normalizedBlockResponseMax
  maxDescendantNormalizedBlockResponseAtScale scaleResponseAtScale_finite_eq
  normalizedBlockResponseMax_nonneg scaleResponseAtScale_infinity_eq
open Homogenization.Book.Ch02 Algsuperdiff.Section3.Provider.ErrorComparison

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

private theorem error_eq (Q : TriadicCube d) (n : ℤ) (s : ℝ) (p q : MultiscaleExponent)
    (F : TriadicCoeffFamily d) (a0 : Mat d) :
    HomogenizationError Q n s p q F a0 =
      geometricNorm s q fun l : ℕ ↦ scaleResponseAtScale Q (n - l) p F a0 := by
  cases q <;> rfl

omit [NeZero d] in
private theorem sub_le_scale {Q : TriadicCube d} {n : ℤ} (hn : n ≤ Q.scale) (l : ℕ) :
    n - (l : ℤ) ≤ Q.scale := (sub_le_self n (by positivity)).trans hn

private theorem response_nonneg (Q : TriadicCube d) {k : ℤ} (hk : k ≤ Q.scale)
    (p : MultiscaleExponent) (F : TriadicCoeffFamily d) (a0 : Mat d) :
    0 ≤ scaleResponseAtScale Q k p F a0 := by
  cases p with
  | finite p => exact Real.rpow_nonneg (finsetAverage_normalizedBlockResponseMax_rpow_nonneg ..) _
  | infinity => exact scaleResponseAtScale_infinity_nonneg Q hk F a0

/-- The mean over the subcubes of one scale is at most the maximum. -/
private theorem response_finite_le_infinity (Q : TriadicCube d) {k : ℤ} (hk : k ≤ Q.scale)
    {p : ℝ} (hp : 0 < p) (F : TriadicCoeffFamily d) (a0 : Mat d) :
    scaleResponseAtScale Q k (.finite p) F a0 ≤ scaleResponseAtScale Q k .infinity F a0 := by
  have h0 := maxDescendantNormalizedBlockResponseAtScale_nonneg Q hk F a0
  rw [scaleResponseAtScale_finite_eq, scaleResponseAtScale_infinity_eq]
  refine (Real.rpow_le_rpow (finsetAverage_normalizedBlockResponseMax_rpow_nonneg ..)
    (finsetAverageReal_le _ (Real.rpow_nonneg h0 (p / 2)) fun R hR ↦
      Real.rpow_le_rpow (normalizedBlockResponseMax_nonneg ..)
        (le_finsetSupReal _ (fun R ↦ normalizedBlockResponseMax R F a0) hR) (by positivity))
    (by positivity)).trans_eq ?_
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul h0]
  congr 1
  field_simp

private theorem response_le_uniform (Q : TriadicCube d) {k : ℤ} (hk : k ≤ Q.scale)
    {p : MultiscaleExponent} (hp : p.IsAdmissible) (F : TriadicCoeffFamily d) (a0 : Mat d) :
    scaleResponseAtScale Q k p F a0 ≤
      Real.rpow (normalizedBlockResponseUniformBound Q F a0) (1 / 2 : ℝ) := by
  cases p with
  | finite p =>
    exact (response_finite_le_infinity Q hk (one_pos.trans_le hp) F a0).trans
      (scaleResponseAtScale_infinity_le_uniform Q hk F a0)
  | infinity => exact scaleResponseAtScale_infinity_le_uniform Q hk F a0

/-- The finite-`p` response as a mean over the descendants of a given depth. -/
private theorem response_finite_rpow (Q : TriadicCube d) (l : ℕ) {p : ℝ} (hp : 0 < p)
    (F : TriadicCoeffFamily d) (a0 : Mat d) :
    scaleResponseAtScale Q (Q.scale - l) (.finite p) F a0 ^ p =
      descendantsAverage Q l fun R ↦ normalizedBlockResponseMax R F a0 ^ (p / 2) := by
  have hD : descendantsAtScale Q (Q.scale - (l : ℤ)) = descendantsAtDepth Q l := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (sub_le_scale le_rfl l)]
    congr 1
    lia
  have h := finsetAverage_normalizedBlockResponseMax_rpow_nonneg Q (Q.scale - l) F a0 p
  rw [scaleResponseAtScale_finite_eq, Real.rpow_eq_pow, one_div, Real.rpow_inv_rpow h hp.ne',
    hD]
  rfl

omit [NeZero d] in
private theorem descendantsAverage_mono' (Q : TriadicCube d) (l : ℕ) {f g : TriadicCube d → ℝ}
    (h : ∀ R ∈ descendantsAtDepth Q l, f R ≤ g R) :
    descendantsAverage Q l f ≤ descendantsAverage Q l g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

omit [NeZero d] in
/-- Jensen's inequality for the mean over the descendants. -/
private theorem descendantsAverage_rpow_le (Q : TriadicCube d) (l : ℕ) {f : TriadicCube d → ℝ}
    (h0 : ∀ R, 0 ≤ f R) {r : ℝ} (hr : 1 ≤ r) :
    descendantsAverage Q l f ^ r ≤ descendantsAverage Q l fun R ↦ f R ^ r := by
  have hc : (0 : ℝ) < (descendantsAtDepth Q l).card := by
    rw [descendantsAtDepth_card]
    positivity
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (descendantsAtDepth Q l)
    (fun _ ↦ ((descendantsAtDepth Q l).card : ℝ)⁻¹) f (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) (fun R _ ↦ h0 R) hr
  simpa only [descendantsAverage, Finset.mul_sum] using h

/-- For `p ∈ [2, ∞]` the response grows as the scale decreases, by subadditivity. -/
private theorem response_monotone (Q : TriadicCube d) {p : MultiscaleExponent}
    (hp : ∀ r, p = .finite r → 2 ≤ r) (F : TriadicCoeffFamily d) (a0 : Mat d) :
    Monotone fun l : ℕ ↦ scaleResponseAtScale Q (Q.scale - l) p F a0 := by
  cases p with
  | infinity => exact scaleResponse_depth_monotone Q F a0
  | finite p =>
    have hp2 : 2 ≤ p := hp p rfl
    have hp0 : 0 < p := two_pos.trans_le hp2
    refine monotone_nat_of_le_succ fun l ↦ ?_
    refine (Real.rpow_le_rpow_iff (response_nonneg Q (sub_le_scale le_rfl l) _ F a0)
      (response_nonneg Q (sub_le_scale le_rfl (l + 1)) _ F a0) hp0).1 ?_
    rw [response_finite_rpow Q l hp0, response_finite_rpow Q (l + 1) hp0,
      descendantsAverage_add_eq_descendantsAverage_descendantsAverage]
    refine descendantsAverage_mono' Q l fun R _ ↦ ?_
    exact (Real.rpow_le_rpow (normalizedBlockResponseMax_nonneg ..)
      (normalizedBlockResponseMax_le_descendantsAverage F R 1 a0) (by positivity)).trans
      (descendantsAverage_rpow_le R 1 (fun P ↦ normalizedBlockResponseMax_nonneg P F a0)
        (by linarith))

/-- **ABK26 (2.54), first inequality**: `max_{|e|=1} 𝔍(□_m, A₀^{-1/2} e, A₀^{1/2} e)^{1/2}` is at
most `ℰ_{s,p,q}(□_m)`, for `p ∈ [2, ∞]` and `q ∈ [1, ∞]`. -/
theorem rpow_normalizedBlockResponseMax_le_homogenizationErrorOnCube (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (a0 : Mat d) {s : ℝ} (hs : 0 < s) {p q : MultiscaleExponent}
    (hpa : p.IsAdmissible) (hp : ∀ r, p = .finite r → 2 ≤ r) (hq : q.IsAdmissible) :
    normalizedBlockResponseMax Q F a0 ^ (1 / 2 : ℝ) ≤
      HomogenizationErrorOnCube Q s p q F a0 := by
  have h0 := normalizedBlockResponseMax_nonneg Q F a0
  have hroot : normalizedBlockResponseMax Q F a0 ^ (1 / 2 : ℝ) =
      scaleResponseAtScale Q (Q.scale - (0 : ℕ)) p F a0 := by
    cases p with
    | infinity => simp
    | finite p =>
      have hp0 : 0 < p := two_pos.trans_le (hp p rfl)
      have h := response_finite_rpow Q 0 hp0 F a0
      rw [descendantsAverage] at h
      simp only [descendantsAtDepth_zero, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
        Finset.sum_singleton] at h
      rw [← Real.rpow_rpow_inv (response_nonneg Q (sub_le_scale le_rfl 0) (.finite p) F a0)
        hp0.ne', h, ← Real.rpow_mul h0]
      congr 1
      field_simp
  rw [HomogenizationErrorOnCube, error_eq, hroot]
  exact le_geometricNorm_of_monotone (H := fun l : ℕ ↦ scaleResponseAtScale Q (Q.scale - l) p F a0)
    hs hq (fun l ↦ response_nonneg Q (sub_le_scale le_rfl l) p F a0)
    (fun l ↦ response_le_uniform Q (sub_le_scale le_rfl l) hpa F a0) (response_monotone Q hp F a0)

/-- **ABK26 (2.54), second inequality**: `ℰ_{s,p,q}(□_m) ≤ ℰ_{t,p,q}(□_m)` for `t < s`,
`p ∈ [2, ∞]` and `q ∈ [1, ∞]`. -/
theorem homogenizationErrorOnCube_le_of_lt (Q : TriadicCube d) (F : TriadicCoeffFamily d)
    (a0 : Mat d) {t s : ℝ} (ht : 0 < t) (hts : t < s) {p q : MultiscaleExponent}
    (hpa : p.IsAdmissible) (hp : ∀ r, p = .finite r → 2 ≤ r) (hq : q.IsAdmissible) :
    HomogenizationErrorOnCube Q s p q F a0 ≤ HomogenizationErrorOnCube Q t p q F a0 := by
  rw [HomogenizationErrorOnCube, HomogenizationErrorOnCube, error_eq, error_eq]
  exact geometricNorm_antitone_of_monotone ht hts hq
    (fun l ↦ response_nonneg Q (sub_le_scale le_rfl l) p F a0)
    (fun l ↦ response_le_uniform Q (sub_le_scale le_rfl l) hpa F a0) (response_monotone Q hp F a0)

/-- **ABK26 (2.55), first line**: `ℰ_{s,∞,q}(z + □_k) ≤ 3^{s(m-k)} ℰ_{s,∞,q}(□_m)` for every
subcube and `q ∈ [1, ∞]`. -/
theorem homogenizationErrorOnCube_infinity_le_of_mem_descendantsAtScale {Q R : TriadicCube d}
    {k : ℤ} (hR : R ∈ descendantsAtScale Q k) (F : TriadicCoeffFamily d) (a0 : Mat d) {s : ℝ}
    (hs : 0 < s) {q : MultiscaleExponent} (hq : q.IsAdmissible) :
    HomogenizationErrorOnCube R s .infinity q F a0 ≤
      (3 : ℝ) ^ (s * ((Q.scale - k : ℤ) : ℝ)) * HomogenizationErrorOnCube Q s .infinity q F a0 := by
  have hk : k ≤ Q.scale := descendant_scale_le_of_mem_descendantsAtScale hR
  have h0 : ∀ l : ℕ, 0 ≤ scaleResponseAtScale Q (Q.scale - l) .infinity F a0 := fun l ↦
    response_nonneg Q (sub_le_scale le_rfl l) .infinity F a0
  have hC : ∀ l : ℕ, scaleResponseAtScale Q (Q.scale - l) .infinity F a0 ≤ _ := fun l ↦
    response_le_uniform Q (sub_le_scale le_rfl l) (p := .infinity) trivial F a0
  have hcast : ((Q.scale - k : ℤ) : ℝ) = ((Q.scale - k).toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.2 hk)).symm
  rw [HomogenizationErrorOnCube, HomogenizationErrorOnCube, error_eq, error_eq, hcast]
  exact (geometricNorm_mono hs hq (fun l ↦ response_nonneg R (sub_le_scale le_rfl l) .infinity F a0)
    (fun l ↦ scaleResponse_depth_descendant_le F a0 hR l) (fun l ↦ hC _)).trans
    (geometricNorm_shift_le hs hq h0 hC (Q.scale - k).toNat)

/-- **ABK26 (2.55), second line**, for `1 ≤ q ≤ p < ∞`: the mean over the subcubes of size `3^k`
of `ℰ_{s,p,q}(z + □_k)` is at most `3^{s(m-k)} ℰ_{s,p,q}(□_m)`; here `j = m - k`. -/
theorem descendantsAverage_homogenizationErrorOnCube_le (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (a0 : Mat d) {s p q : ℝ} (hs : 0 < s) (hq : 1 ≤ q) (hqp : q ≤ p)
    (j : ℕ) :
    descendantsAverage Q j
        (fun R ↦ HomogenizationErrorOnCube R s (.finite p) (.finite q) F a0) ≤
      (3 : ℝ) ^ (s * (j : ℝ)) * HomogenizationErrorOnCube Q s (.finite p) (.finite q) F a0 := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hp0 : 0 < p := hq0.trans_le hqp
  have hp1 : 1 ≤ p := hq.trans hqp
  have hS0 : ∀ (R : TriadicCube d) (l : ℕ),
      0 ≤ scaleResponseAtScale R (R.scale - l) (.finite p) F a0 := fun R l ↦
    response_nonneg R (sub_le_scale le_rfl l) _ F a0
  have hSC : ∀ (R : TriadicCube d) (l : ℕ),
      scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ≤ _ := fun R l ↦
    response_le_uniform R (sub_le_scale le_rfl l) (p := .finite p) hp1 F a0
  have hE0 : ∀ R : TriadicCube d,
      0 ≤ HomogenizationErrorOnCube R s (.finite p) (.finite q) F a0 := fun R ↦ by
    rw [HomogenizationErrorOnCube, error_eq]
    exact geometricNorm_nonneg hs hq (hS0 R)
  have hw : ∀ l, 0 ≤ geometricWeight s q l := fun l ↦
    Homogenization.geometricWeight_nonneg l (mul_pos hs hq0).le
  -- the mean over the subcubes, at one scale
  have hscale : ∀ l : ℕ, (descendantsAverage Q j fun R ↦
      scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q) ≤
        scaleResponseAtScale Q (Q.scale - (l + j : ℕ)) (.finite p) F a0 ^ q := fun l ↦ by
    have h1 := descendantsAverage_rpow_le Q j
      (f := fun R ↦ scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q)
      (fun R ↦ Real.rpow_nonneg (hS0 R l) q) ((one_le_div hq0).2 hqp)
    have h2 : (descendantsAverage Q j fun R ↦
        (scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q) ^ (p / q)) =
          scaleResponseAtScale Q (Q.scale - (l + j : ℕ)) (.finite p) F a0 ^ p := by
      rw [response_finite_rpow Q (l + j) hp0, Nat.add_comm l j,
        descendantsAverage_add_eq_descendantsAverage_descendantsAverage]
      congr 1
      funext R
      rw [← Real.rpow_mul (hS0 R l), mul_div_cancel₀ _ hq0.ne', response_finite_rpow R l hp0]
    rw [h2] at h1
    have h3 : 0 ≤ descendantsAverage Q j fun R ↦
        scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q :=
      descendantsAverage_nonneg _ _ _ fun R _ ↦ Real.rpow_nonneg (hS0 R l) q
    refine (Real.rpow_le_rpow_iff h3 (Real.rpow_nonneg (hS0 Q _) q)
      (div_pos hp0 hq0)).1 (h1.trans_eq ?_)
    rw [← Real.rpow_mul (hS0 Q _), mul_div_cancel₀ _ hq0.ne']
  -- the mean of the `q`-th powers of the errors
  have hpow : ∀ R : TriadicCube d,
      HomogenizationErrorOnCube R s (.finite p) (.finite q) F a0 ^ q =
        ∑' l : ℕ, geometricWeight s q l *
          scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q := fun R ↦ by
    rw [HomogenizationErrorOnCube, error_eq, geometricNorm_finite, one_div,
      Real.rpow_inv_rpow (tsum_nonneg fun l ↦ mul_nonneg (hw l) (Real.rpow_nonneg (hS0 R l) q))
        hq0.ne']
  have hsum : ∀ R : TriadicCube d, Summable fun l : ℕ ↦ geometricWeight s q l *
      scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q := fun R ↦
    summable_geometricWeight_mul_rpow hs hq0 (hS0 R) (hSC R)
  have hmean : (descendantsAverage Q j fun R ↦
      HomogenizationErrorOnCube R s (.finite p) (.finite q) F a0 ^ q) =
        ∑' l : ℕ, geometricWeight s q l * descendantsAverage Q j fun R ↦
          scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q := by
    simp only [descendantsAverage, hpow]
    rw [← Summable.tsum_finsetSum fun R _ ↦ hsum R, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [← Finset.mul_sum]
    ring
  have hE : (descendantsAverage Q j fun R ↦
      HomogenizationErrorOnCube R s (.finite p) (.finite q) F a0 ^ q) ≤
        geometricNorm s (.finite q) (fun l : ℕ ↦
          scaleResponseAtScale Q (Q.scale - (l + j : ℕ)) (.finite p) F a0) ^ q := by
    have h1 : Summable fun l : ℕ ↦ geometricWeight s q l *
        scaleResponseAtScale Q (Q.scale - (l + j : ℕ)) (.finite p) F a0 ^ q :=
      summable_geometricWeight_mul_rpow hs hq0 (fun l ↦ hS0 Q (l + j)) fun l ↦ hSC Q (l + j)
    have hle : ∀ l : ℕ, geometricWeight s q l * (descendantsAverage Q j fun R ↦
        scaleResponseAtScale R (R.scale - l) (.finite p) F a0 ^ q) ≤ geometricWeight s q l *
          scaleResponseAtScale Q (Q.scale - (l + j : ℕ)) (.finite p) F a0 ^ q := fun l ↦
      mul_le_mul_of_nonneg_left (hscale l) (hw l)
    rw [hmean, geometricNorm_finite, one_div, Real.rpow_inv_rpow (tsum_nonneg fun l ↦
      mul_nonneg (hw l) (Real.rpow_nonneg (hS0 Q _) q)) hq0.ne']
    exact (Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (hw l)
      (descendantsAverage_nonneg _ _ _ fun R _ ↦ Real.rpow_nonneg (hS0 R l) q)) hle
        h1).tsum_le_tsum hle h1
  have hJ := (descendantsAverage_rpow_le Q j hE0 hq).trans hE
  have hfin := (Real.rpow_le_rpow_iff (descendantsAverage_nonneg _ _ _ fun R _ ↦ hE0 R)
    (geometricNorm_nonneg (q := .finite q) hs hq fun l ↦ hS0 Q (l + j)) hq0).1 hJ
  refine hfin.trans ?_
  rw [HomogenizationErrorOnCube, error_eq]
  exact geometricNorm_shift_le (q := .finite q)
    (H := fun l : ℕ ↦ scaleResponseAtScale Q (Q.scale - l) (.finite p) F a0) hs hq (hS0 Q)
      (hSC Q) j

/-- The one-scale step of (2.56). -/
private theorem response_infinity_le (Q : TriadicCube d) {n : ℤ} (hn : n ≤ Q.scale) {p : ℝ}
    (hp : 0 < p) (F : TriadicCoeffFamily d) (a0 : Mat d) (l : ℕ) :
    scaleResponseAtScale Q (n - l) .infinity F a0 ≤
      (3 : ℝ) ^ ((d : ℝ) / p * ((Q.scale - n : ℤ) : ℝ)) *
        ((3 : ℝ) ^ ((d : ℝ) / p * (l : ℝ)) * scaleResponseAtScale Q (n - l) (.finite p) F a0) := by
  have hk := sub_le_scale hn l
  have h := scaleResponseAtScale_infinity_rpow_le_card_mul_finite Q hk F a0 hp one_pos
  have hc : (((Q.scale - (n - (l : ℤ))).toNat : ℕ) : ℝ) = ((Q.scale - n : ℤ) : ℝ) + l := by
    have h1 : (((Q.scale - (n - (l : ℤ))).toNat : ℕ) : ℤ) = Q.scale - n + l := by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hk)]
      ring
    exact_mod_cast h1
  rw [card_descendantsAtScale_eq_rpow Q hk, hc] at h
  simp only [Real.rpow_eq_pow, Real.rpow_one] at h
  refine h.trans_eq ?_
  rw [← Real.rpow_mul (by norm_num), ← mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2
  ring

/-- **ABK26 (2.56) for finite `q`**:
`ℰ_{s,∞,q}(□_m,n) ≤ 3^{(d/p)(m-n)} (c_{sq}/c_{q(s-d/p)})^{1/q} ℰ_{s-d/p,p,q}(□_m,n)` for `n ≤ m`,
`p, q ∈ [1, ∞)` and `s > d/p`, with `c_{sq} = 1 - 3^{-sq}`. Neither `q ≤ p` nor `s < 1` is
needed, and for `p = ∞` the two sides agree. -/
theorem homogenizationError_infinity_finite_le (Q : TriadicCube d) {n : ℤ} (hn : n ≤ Q.scale)
    (F : TriadicCoeffFamily d) (a0 : Mat d) {s p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : (d : ℝ) / p < s) :
    HomogenizationError Q n s .infinity (.finite q) F a0 ≤
      (3 : ℝ) ^ ((d : ℝ) / p * ((Q.scale - n : ℤ) : ℝ)) *
        (geometricDiscount s q / geometricDiscount (s - d / p) q) ^ (1 / q) *
          HomogenizationError Q n (s - d / p) (.finite p) (.finite q) F a0 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  rw [error_eq, error_eq]
  exact geometricNorm_finite_le_of_le_rpow_mul (one_pos.trans_le hq)
    ((div_nonneg d.cast_nonneg hp0.le).trans_lt hs) hs (by positivity)
    (fun l ↦ response_nonneg Q (sub_le_scale hn l) .infinity F a0)
    (fun l ↦ response_nonneg Q (sub_le_scale hn l) _ F a0)
    (fun l ↦ response_le_uniform Q (sub_le_scale hn l) (p := .finite p) hp F a0)
    (response_infinity_le Q hn hp0 F a0)

/-- **ABK26 (2.56) for `q = ∞`**:
`ℰ_{s,∞,∞}(□_m,n) ≤ 3^{(d/p)(m-n)} ℰ_{s-d/p,p,∞}(□_m,n)`. -/
theorem homogenizationError_infinity_infinity_le (Q : TriadicCube d) {n : ℤ} (hn : n ≤ Q.scale)
    (F : TriadicCoeffFamily d) (a0 : Mat d) {s p : ℝ} (hp : 1 ≤ p) (hs : (d : ℝ) / p < s) :
    HomogenizationError Q n s .infinity .infinity F a0 ≤
      (3 : ℝ) ^ ((d : ℝ) / p * ((Q.scale - n : ℤ) : ℝ)) *
        HomogenizationError Q n (s - d / p) (.finite p) .infinity F a0 := by
  rw [error_eq, error_eq]
  exact geometricNorm_infinity_le_of_le_rpow_mul hs (by positivity)
    (fun l ↦ response_nonneg Q (sub_le_scale hn l) _ F a0)
    (fun l ↦ response_le_uniform Q (sub_le_scale hn l) (p := .finite p) hp F a0)
    (response_infinity_le Q hn (one_pos.trans_le hp) F a0)

/-- **ABK26 (2.57)**: `ℰ_{s,∞,q}(□_m) ≤ ℰ_{sq/p,∞,p}(□_m)` for `1 ≤ q ≤ p < ∞`. -/
theorem homogenizationErrorOnCube_infinity_finite_le_of_le (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (a0 : Mat d) {s p q : ℝ} (hs : 0 < s) (hq : 1 ≤ q) (hqp : q ≤ p) :
    HomogenizationErrorOnCube Q s .infinity (.finite q) F a0 ≤
      HomogenizationErrorOnCube Q (s * q / p) .infinity (.finite p) F a0 := by
  rw [HomogenizationErrorOnCube, HomogenizationErrorOnCube, error_eq, error_eq]
  exact geometricNorm_finite_le_of_le hs (one_pos.trans_le hq) hqp
    (fun l ↦ response_nonneg Q (sub_le_scale le_rfl l) .infinity F a0)
    (fun l ↦ response_le_uniform Q (sub_le_scale le_rfl l) (p := .infinity) trivial F a0)

end AnomalousScaling
