module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Ext.Statements.EllipticityExponents
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section24.Sensitivity.Provider.BigLambda.BMatrix
import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.CubeRatio
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section3.Provider.Multiscale.CrudeResponseBound
import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridComposeAssembly
import Homogenization.CoarseGraining.Translation
import Homogenization.Internal.Ch02.Adapters

/-!
# Stability of the coarse-grained ellipticity on cubes off the triadic grid

ABK26 (2.60) and (2.61), which Lemma 5.2(j) cites, for general cubes: if `y + w + □_k ⊆ y + □_n`,
then `λ_{t,q}^{-1}` and `Λ_{t,q}` of the smaller cube are at most
`12 d (1-2s)^{-1} 3^{2s(n-k)} (t/(t-s))^{2/q}` times `λ_{s,q}^{-1}` and `Λ_{s,q}` of the larger
one, for `0 < s < t` and `s < 1/2`, every `q ∈ [1, ∞]` and every bounded uniformly elliptic field.
The printed displays, with `x + □_{-1} ⊆ □_0`, are the case `n = 0`, `k = -1`, `C(d) = 36 d`:
`lowerEllipticity_inv_stability` and `upperEllipticity_stability`.

As in ABK26, a cube off the grid is decomposed into its maximal triadic subcubes; the response is
subadditive over them, and each is a subcube of the large cube.
-/

public section

open MeasureTheory
open Homogenization hiding MultiscaleExponent lambdaSq LambdaSq geometricDiscount
  geometricWeight
open Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.Multiscale Algsuperdiff.Section4.Provider.ExcessDecay

namespace AnomalousScaling

variable {d : ℕ}

/-- The power `x^{2/q}`, which is `1` for `q = ∞`. -/
@[expose] noncomputable def rpowTwoDiv (x : ℝ) : Ch02.MultiscaleExponent → ℝ
  | .finite q => x ^ (2 / q)
  | .infinity => 1

/-- The countable subadditivity: a bound `c 3^{2s(m-j)}` for the response of the subcubes of size
`3^j` of `K = □_m` passes to the cubes `w + R` off the grid. -/
private theorem responseJ_offGrid_le [NeZero d] {w : Vec d} {R K : TriadicCube d}
    {b : CoeffField d} {lam Lam : ℝ} (A : TriadicCoeffFamily d) {s c : ℝ} (hs : 0 < s)
    (hs2 : s < 1 / 2) (hc : 0 ≤ c) (hA : ∀ S, (A.coeffOn S).toCoeffField = b)
    (hEll : IsEllipticFieldOn lam Lam (offGridCube w R) b) (hsub : offGridCube w R ⊆ cubeSet K)
    (hRK : R.scale ≤ K.scale) {p q : Vec d}
    (hcap : ∀ Q ∈ descendantsAtScale K Q.scale,
      responseJ (cubeDomain Q) (A.coeffOn Q) p q ≤ multiscaleDescendantWeight K Q.scale s * c) :
    ResponseJ (offGridCube w R) p q b ≤
      12 * d / (1 - 2 * s) * (multiscaleDescendantWeight K R.scale s * c) := by
  classical
  have hw : ∀ j : ℤ, 0 ≤ multiscaleDescendantWeight K j s := fun j ↦
    Real.rpow_nonneg (by norm_num) _
  obtain ⟨e, he⟩ : ∃ e, e = multiscaleDescendantWeight K R.scale s * c := ⟨_, rfl⟩
  have he0 : 0 ≤ e := he ▸ mul_nonneg (hw _) hc
  obtain ⟨hsum, hle⟩ := summable_and_tsum_maximalCubes_cap_le w R hs hs2 he0
  have hB : ∀ Q : maximalCubes (offGridCube w R),
      ResponseJ (openCubeSet (Q : TriadicCube d)) p q b ≤
        e * (3 : ℝ) ^ (2 * s * (((R.scale - (Q : TriadicCube d).scale).toNat : ℕ) : ℝ)) := by
    intro Q
    have hQR : (Q : TriadicCube d).scale ≤ R.scale := scale_le_of_maximalCubeIn_offGridCube Q.2
    have h := hcap Q (mem_descendantsAtScale_of_maximalCubeIn hsub hRK Q.2)
    rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ, hA] at h
    refine h.trans_eq ?_
    have hcast : (((R.scale - (Q : TriadicCube d).scale).toNat : ℕ) : ℝ) =
        ((R.scale - (Q : TriadicCube d).scale : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hQR)
    rw [he, hcast, multiscaleDescendantWeight, multiscaleDescendantWeight, Real.rpow_eq_pow,
      Real.rpow_eq_pow, mul_right_comm _ c, ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    ring
  have h := responseJ_offGridCube_le_tsum_maximalCubes (p := p) (q := q) hEll
    (fun Q ↦ e * (3 : ℝ) ^ (2 * s * (((R.scale - Q.scale).toNat : ℕ) : ℝ))) hB hsum
  refine h.trans ((mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (cubeVolume_pos R).le)).trans_eq ?_)
  have hv : cubeVolume R ≠ 0 := (cubeVolume_pos R).ne'
  have hden : (1 : ℝ) - 2 * s ≠ 0 := by linarith
  rw [← he]
  field_simp

/-- The outer sum over the scales: growth `3^{2sl}` of the matrix norms costs the factor
`(t/(t-s))^{2/q}`. -/
private theorem geometricNorm_le_rpowTwoDiv {s t A : ℝ} (hs : 0 < s) (hst : s < t) (hA : 0 ≤ A)
    {q : Ch02.MultiscaleExponent} (hq : q.IsAdmissible) {H : ℕ → ℝ} (h0 : ∀ l, 0 ≤ H l)
    (hH : ∀ l : ℕ, H l ≤ A * (3 : ℝ) ^ (2 * s * (l : ℝ))) :
    geometricNorm (2 * t) (halfExponent q) H ≤ A * rpowTwoDiv (t / (t - s)) q := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.2 hst
  have hH' : ∀ l : ℕ, H l ≤ A * ((3 : ℝ) ^ (2 * s * (l : ℝ)) * 1) := fun l ↦ by
    rw [mul_one]
    exact hH l
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    have h := geometricNorm_finite_le_of_le_rpow_mul (K := fun _ ↦ 1) (D := 1) (half_pos hq0)
      (by positivity : 0 < 2 * t) (by linarith : 2 * s < 2 * t) hA h0 (fun _ ↦ one_pos.le)
      (fun _ ↦ le_rfl) hH'
    have h1 : geometricNorm (2 * t - 2 * s) (.finite (q / 2)) (fun _ ↦ (1 : ℝ)) = 1 := by
      have h2 : 0 < 2 * t - 2 * s := by linarith
      have h3 : ∑' l, geometricWeight (2 * t - 2 * s) (q / 2) l = 1 :=
        (tsum_congr fun l ↦ geometricWeight_eq_old _ _ l).trans
          (Homogenization.tsum_geometricWeight_eq_one (mul_pos h2 (half_pos hq0)))
      simp only [geometricNorm_finite, Real.one_rpow, mul_one, h3]
    rw [h1, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hA)
    -- `c_{tq} / c_{(t-s)q} ≤ t/(t-s)`, by convexity
    have hy : ∀ {u : ℝ}, 0 < u → 0 < 1 - (3 : ℝ) ^ (-(u * q)) := fun hu ↦
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity)))
    have hconv : (3 : ℝ) ^ (-((t - s) * q)) ≤ (t - s) / t * (3 : ℝ) ^ (-(t * q)) + s / t := by
      have h := Real.geom_mean_le_arith_mean2_weighted (div_pos hts ht).le (div_pos hs ht).le
        (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (-(t * q))) one_pos.le (by field_simp; ring)
      rw [← Real.rpow_mul (by norm_num), Real.one_rpow, mul_one, mul_one] at h
      refine (le_of_eq ?_).trans h
      congr 1
      field_simp
    have hratio : geometricDiscount (2 * t) (q / 2) / geometricDiscount (2 * t - 2 * s) (q / 2) ≤
        t / (t - s) := by
      simp only [geometricDiscount, Real.rpow_eq_pow]
      rw [show -(2 * t) * (q / 2) = -(t * q) by ring,
        show -(2 * t - 2 * s) * (q / 2) = -((t - s) * q) by ring, div_le_div_iff₀ (hy hts) hts]
      have h2 := mul_le_mul_of_nonneg_left hconv ht.le
      have h3 : t * ((t - s) / t * (3 : ℝ) ^ (-(t * q)) + s / t) =
          (t - s) * (3 : ℝ) ^ (-(t * q)) + s := by field_simp
      rw [h3] at h2
      linarith
    rw [one_div_div]
    refine Real.rpow_le_rpow (div_nonneg ?_ ?_) hratio (by positivity)
    · exact Homogenization.geometricDiscount_nonneg (by positivity)
    · exact Homogenization.geometricDiscount_nonneg (mul_nonneg (by linarith) (by positivity))
  | infinity =>
    have h := geometricNorm_infinity_le_of_le_rpow_mul (K := fun _ ↦ 1) (D := 1)
      (by linarith : 2 * s < 2 * t) hA (fun _ ↦ one_pos.le) (fun _ ↦ le_rfl) hH'
    rwa [geometricNorm_const (by linarith) (q := .infinity) trivial one_pos.le] at h

/-- The common step of (2.60) and (2.61): a bound for the response of the triadic subcubes of the
large cube gives one for the matrix norms of the small cube off the grid, at every scale. -/
private theorem exists_offGrid_bound [NeZero d] {y w : Vec d} {k n : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube y n) a) (hkn : k ≤ n) (hsub : cube (y + w) k ⊆ cube y n) :
    ∃ A G : TriadicCoeffFamily d, IsFamilyOn A n (rigidPull 1 y a) ∧
      IsFamilyOn G k (rigidPull 1 (y + w) a) ∧
      ∀ {s c : ℝ}, 0 < s → s < 1 / 2 → 0 ≤ c → ∀ p q : Vec d,
        (∀ Q ∈ descendantsAtScale (originCube d n) Q.scale,
          responseJ (cubeDomain Q) (A.coeffOn Q) p q ≤
            multiscaleDescendantWeight (originCube d n) Q.scale s * c) →
        ∀ (l : ℕ), ∀ S ∈ descendantsAtScale (originCube d k) (k - l),
          responseJ (cubeDomain S) (G.coeffOn S) p q ≤
            12 * d / (1 - 2 * s) * ((3 : ℝ) ^ (2 * s * ((n - k : ℤ) : ℝ)) *
              (3 : ℝ) ^ (2 * s * (l : ℝ)) * c) := by
  obtain ⟨b, lam, Lam, A, G, hA, hG, hae, hGfam, hEll, hcontain⟩ :=
    compare_exists_offGrid_families ha hsub
  refine ⟨A, G, hae, hGfam, fun {s c} hs hs2 hc p q hcap l S hS ↦ ?_⟩
  have hSk : S.scale = k - l := descendant_scale_eq_of_mem_descendantsAtScale hS
  have hSsub : offGridCube w S ⊆ translateSet w (cubeSet (originCube d k)) := fun x hx ↦
    mem_translateSet_iff_sub_mem.2 (cubeSet_subset_of_mem_descendantsAtScale
      (show k - (l : ℤ) ≤ (originCube d k).scale from sub_le_self k (by positivity)) hS
      (openCubeSet_subset_cubeSet S (mem_translateSet_iff_sub_mem.1 hx)))
  have h := responseJ_offGrid_le (K := originCube d n) A hs hs2 hc hA
    (hEll.mono (isOpen_offGridCube w S).measurableSet hSsub) (hSsub.trans hcontain)
    (show S.scale ≤ n by lia) hcap
  have hSG : responseJ (cubeDomain S) (G.coeffOn S) p q = ResponseJ (offGridCube w S) p q b := by
    rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ, hG, offGridCube,
      ResponseJ_translateSet_eq_translateCoeffField]
    rfl
  rw [hSG]
  refine h.trans_eq ?_
  rw [multiscaleDescendantWeight, Real.rpow_eq_pow, ← Real.rpow_add (by norm_num), hSk]
  congr 3
  change 2 * s * ((n - (k - l) : ℤ) : ℝ) = _
  push_cast
  ring

/-- **ABK26 (2.60) for general cubes and general scales**: if `y + w + □_k ⊆ y + □_n`,
`0 < s < t` and `s < 1/2`, then
`λ_{t,q}^{-1}(y+w+□_k) ≤ 12 d (1-2s)^{-1} 3^{2s(n-k)} (t/(t-s))^{2/q} λ_{s,q}^{-1}(y+□_n)`. -/
theorem lowerEllipticity_inv_offGrid_le [NeZero d] {y w : Vec d} {k n : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube y n) a) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hs2 : s < 1 / 2) (hkn : k ≤ n) (hsub : cube (y + w) k ⊆ cube y n)
    {q : Ch02.MultiscaleExponent} (hq : q.IsAdmissible) :
    (lowerEllipticity t q 1 (y + w) k a)⁻¹ ≤
      12 * d / (1 - 2 * s) * (3 : ℝ) ^ (2 * s * ((n - k : ℤ) : ℝ)) *
        rpowTwoDiv (t / (t - s)) q * (lowerEllipticity s q 1 y n a)⁻¹ := by
  obtain ⟨A, G, hA, hG, hbound⟩ := exists_offGrid_bound ha hkn hsub
  rw [lowerEllipticity_eq hA, lowerEllipticity_eq hG]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (Ch02.lambdaSq (originCube d n) s q A)⁻¹ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ inv_nonneg.2 (Ch02.lambdaSq_nonneg _ A hs hq)
  have hden : 0 < 1 - 2 * s := by linarith
  have hC : 0 ≤ 12 * d / (1 - 2 * s) * (3 : ℝ) ^ (2 * s * ((n - k : ℤ) : ℝ)) * Λ := by positivity
  rw [lambdaSq_inv_eq_geometricNorm _ G (hs.trans hst) hq, ← hΛ, mul_right_comm]
  refine geometricNorm_le_rpowTwoDiv hs hst hC hq
    (fun l ↦ maxDescendantSigmaStarInvMatrixNormAtScale_nonneg _ (sub_le_self _ (by positivity)) G)
    fun l ↦ ?_
  have hl : k - (l : ℤ) ≤ (originCube d k).scale := sub_le_self k (by positivity)
  refine finsetSupReal_le _ (descendantsAtScale_nonempty _ hl) fun S hS ↦ ?_
  refine Algsuperdiff.Section3.Provider.ErrorComparison.matrixNorm_le_of_forall_unit
    (Ch02.sigmaStarInvCoarse_posDef _ _).posSemidef (by positivity) fun u hu ↦ ?_
  have h := hbound hs hs2 (div_nonneg hΛ0 two_pos.le) 0 u (fun Q hQ ↦ ?_) l S hS
  · rw [Algsuperdiff.Section24.Sensitivity.Provider.Lambda.vecDot_matVecMul_sigmaStarInvCoarse]
    linarith
  · have h := responseJ_zero_slope_le_lambdaSq_inv_of_mem_descendantsAtScale A hQ hs hq u
    rw [hu, ← hΛ] at h
    linarith

/-- **ABK26 (2.61) for general cubes and general scales**: if `y + w + □_k ⊆ y + □_n`,
`0 < s < t` and `s < 1/2`, then
`Λ_{t,q}(y+w+□_k) ≤ 12 d (1-2s)^{-1} 3^{2s(n-k)} (t/(t-s))^{2/q} Λ_{s,q}(y+□_n)`. -/
theorem upperEllipticity_offGrid_le [NeZero d] {y w : Vec d} {k n : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube y n) a) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hs2 : s < 1 / 2) (hkn : k ≤ n) (hsub : cube (y + w) k ⊆ cube y n)
    {q : Ch02.MultiscaleExponent} (hq : q.IsAdmissible) :
    upperEllipticity t q 1 (y + w) k a ≤
      12 * d / (1 - 2 * s) * (3 : ℝ) ^ (2 * s * ((n - k : ℤ) : ℝ)) *
        rpowTwoDiv (t / (t - s)) q * upperEllipticity s q 1 y n a := by
  obtain ⟨A, G, hA, hG, hbound⟩ := exists_offGrid_bound ha hkn hsub
  rw [upperEllipticity_eq hA, upperEllipticity_eq hG]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Ch02.LambdaSq (originCube d n) s q A := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Ch02.LambdaSq_nonneg _ A hs hq
  have hden : 0 < 1 - 2 * s := by linarith
  have hC : 0 ≤ 12 * d / (1 - 2 * s) * (3 : ℝ) ^ (2 * s * ((n - k : ℤ) : ℝ)) * Λ := by positivity
  rw [LambdaSq_eq_geometricNorm _ G, ← hΛ, mul_right_comm]
  refine geometricNorm_le_rpowTwoDiv hs hst hC hq
    (fun l ↦ maxDescendantBMatrixNormAtScale_nonneg _ (sub_le_self _ (by positivity)) G)
    fun l ↦ ?_
  have hl : k - (l : ℤ) ≤ (originCube d k).scale := sub_le_self k (by positivity)
  refine finsetSupReal_le _ (descendantsAtScale_nonempty _ hl) fun S hS ↦ ?_
  refine Algsuperdiff.Section3.Provider.ErrorComparison.matrixNorm_le_of_forall_unit
    (Ch02.bCoarse_posSemidef _ _) (by positivity) fun u hu ↦ ?_
  have h := hbound hs hs2 (div_nonneg hΛ0 two_pos.le) u 0 (fun Q hQ ↦ ?_) l S hS
  · rw [Algsuperdiff.Section24.Sensitivity.Provider.BigLambda.responseJ_potential_eq_half_bCoarse]
      at h
    linarith
  · have h := responseJ_zero_flux_le_LambdaSq_of_mem_descendantsAtScale A hQ hs hq u
    rw [hu, ← hΛ] at h
    linarith

/-- The constant of the printed displays: `3^{2s} ≤ 3` for `s < 1/2`. -/
private theorem printed_const_le {s F L : ℝ} (hs2 : s < 1 / 2) (hF : 0 ≤ F) (hL : 0 ≤ L) :
    12 * d / (1 - 2 * s) * (3 : ℝ) ^ (2 * s * ((0 - (-1) : ℤ) : ℝ)) * F * L ≤
      36 * d / (1 - 2 * s) * F * L := by
  have hden : 0 < 1 - 2 * s := by linarith
  have h3 : (3 : ℝ) ^ (2 * s * ((0 - (-1) : ℤ) : ℝ)) ≤ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (z := 1) ?_).trans_eq
      (Real.rpow_one 3)
    push_cast
    linarith
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hF) hL
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

private theorem rpowTwoDiv_nonneg {x : ℝ} (hx : 0 ≤ x) (q : Ch02.MultiscaleExponent) :
    0 ≤ rpowTwoDiv x q := by
  cases q
  · exact Real.rpow_nonneg hx _
  · exact one_pos.le

/-- **ABK26 (2.60)** with `C(d) = 36 d`: for `x + □_{-1} ⊆ □_0`, `0 < s < t` and `s < 1/2`,
`λ_{t,q}^{-1}(x+□_{-1}) ≤ C (1-2s)^{-1} (t/(t-s))^{2/q} λ_{s,q}^{-1}(□_0)`. -/
theorem lowerEllipticity_inv_stability [NeZero d] {x : Vec d} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube 0 0) a) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hs2 : s < 1 / 2) (hsub : cube x (-1) ⊆ cube 0 0) {q : Ch02.MultiscaleExponent}
    (hq : q.IsAdmissible) :
    (lowerEllipticity t q 1 x (-1) a)⁻¹ ≤
      36 * d / (1 - 2 * s) * rpowTwoDiv (t / (t - s)) q * (lowerEllipticity s q 1 0 0 a)⁻¹ := by
  have h := lowerEllipticity_inv_offGrid_le (y := 0) (w := x) (k := -1) ha hs hst hs2 (by norm_num)
    (by rwa [zero_add]) hq
  rw [zero_add] at h
  exact h.trans (printed_const_le hs2
    (rpowTwoDiv_nonneg (div_nonneg (hs.trans hst).le (sub_pos.2 hst).le) q)
    (inv_nonneg.2 (Ch02.lambdaSq_nonneg _ _ hs hq)))

/-- **ABK26 (2.61)** with `C(d) = 36 d`: for `x + □_{-1} ⊆ □_0`, `0 < s < t` and `s < 1/2`,
`Λ_{t,q}(x+□_{-1}) ≤ C (1-2s)^{-1} (t/(t-s))^{2/q} Λ_{s,q}(□_0)`. -/
theorem upperEllipticity_stability [NeZero d] {x : Vec d} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube 0 0) a) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hs2 : s < 1 / 2) (hsub : cube x (-1) ⊆ cube 0 0) {q : Ch02.MultiscaleExponent}
    (hq : q.IsAdmissible) :
    upperEllipticity t q 1 x (-1) a ≤
      36 * d / (1 - 2 * s) * rpowTwoDiv (t / (t - s)) q * upperEllipticity s q 1 0 0 a := by
  have h := upperEllipticity_offGrid_le (y := 0) (w := x) (k := -1) ha hs hst hs2 (by norm_num)
    (by rwa [zero_add]) hq
  rw [zero_add] at h
  exact h.trans (printed_const_le hs2
    (rpowTwoDiv_nonneg (div_nonneg (hs.trans hst).le (sub_pos.2 hst).le) q)
    (Ch02.LambdaSq_nonneg _ _ hs hq))

end AnomalousScaling
