module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The strain point of a radial profile

Step B0 of `sections/13-bshells.tex`. For a radial profile `φ(x) = G(|x|)` with compact support the
function `r G'(r)` has a nonzero extremum `r_*`. At the points at distance `r_*` on the diagonal of
a coordinate plane the Hessian of `φ` is purely off-diagonal in that plane, and it does not couple
the plane with the other coordinates.
-/

public section

open Homogenization Homogenization.Book.Ch02 Filter Topology
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

private theorem vecNorm_eq_sqrt (x : Vec d) : vecNorm x = √(∑ i, x i ^ 2) := by
  simp [vecNorm, EuclideanSpace.norm_eq]

private theorem sum_sq_line (x : Vec d) (c : Fin d) (t : ℝ) :
    ∑ i, (x + t • (Pi.single c 1 : Vec d)) i ^ 2 = ∑ i, x i ^ 2 + 2 * t * x c + t ^ 2 := by
  have h (i : Fin d) : (x + t • (Pi.single c 1 : Vec d)) i ^ 2 =
      x i ^ 2 + (if i = c then 2 * t * x c + t ^ 2 else 0) := by
    by_cases hi : i = c
    · subst hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, ite_true]
      ring
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ c)]
  ring

/-- The Euclidean norm along a coordinate line. -/
private theorem hasDerivAt_vecNorm_line (x : Vec d) (hx : vecNorm x ≠ 0) (c : Fin d) :
    HasDerivAt (fun t : ℝ ↦ vecNorm (x + t • (Pi.single c 1 : Vec d))) (x c / vecNorm x) 0 := by
  have hs : ∑ i, x i ^ 2 ≠ 0 := fun h ↦ hx (by rw [vecNorm_eq_sqrt, h, Real.sqrt_zero])
  have h : HasDerivAt (fun t : ℝ ↦ ∑ i, x i ^ 2 + 2 * t * x c + t ^ 2) (2 * x c) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x c)).const_add (∑ i, x i ^ 2)
    refine (this.add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv ?_
    simp
  have h3 := h.sqrt (by simpa using hs)
  simp only [vecNorm_eq_sqrt, sum_sq_line]
  convert h3 using 1
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [mul_div_mul_left _ _ two_ne_zero]

private theorem fderiv_eq_of_line {f : Vec d → ℝ} {x : Vec d} (hf : DifferentiableAt ℝ f x)
    {c : Fin d} {D : ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ f (x + t • (Pi.single c 1 : Vec d))) D 0) :
    fderiv ℝ f x (Pi.single c 1) = D := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single c 1 : Vec d)) (Pi.single c 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c 1 : Vec d)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single c 1 : Vec d)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hl).unique h

section Radial

variable [NeZero d] {φ : Vec d → ℝ}

/-- The radial profile, as a function on the first coordinate axis. -/
private noncomputable def axis (φ : Vec d → ℝ) (t : ℝ) : ℝ := φ (t • (Pi.single 0 1 : Vec d))

private theorem vecNorm_axis (t : ℝ) : vecNorm (t • (Pi.single 0 1 : Vec d)) = |t| := by
  have h := sum_sq_line (0 : Vec d) 0 t
  rw [zero_add] at h
  rw [vecNorm_eq_sqrt, h]
  simp [Real.sqrt_sq_eq_abs]

private theorem contDiff_axis (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (axis φ) :=
  hφ.comp (contDiff_id.smul contDiff_const)

private theorem eq_axis (hrad : ∀ x y, vecNorm x = vecNorm y → φ x = φ y) (x : Vec d) :
    φ x = axis φ (vecNorm x) :=
  hrad _ _ (by rw [vecNorm_axis, abs_of_nonneg (vecNorm_nonneg x)])

/-- The first derivatives of a radial function away from the origin. -/
private theorem fderiv_radial (hφ : ContDiff ℝ ∞ φ)
    (hrad : ∀ x y, vecNorm x = vecNorm y → φ x = φ y) {x : Vec d} (hx : vecNorm x ≠ 0)
    (a : Fin d) :
    fderiv ℝ φ x (Pi.single a 1) = deriv (axis φ) (vecNorm x) * (x a / vecNorm x) := by
  apply fderiv_eq_of_line (hφ.differentiable (by simp) x)
  have hG : HasDerivAt (axis φ) (deriv (axis φ) (vecNorm x))
      (vecNorm (x + (0 : ℝ) • (Pi.single a 1 : Vec d))) := by
    simpa using ((contDiff_axis hφ).differentiable (by simp) (vecNorm x)).hasDerivAt
  exact (hG.comp 0 (hasDerivAt_vecNorm_line x hx a)).congr_of_eventuallyEq
    (.of_forall fun t ↦ eq_axis hrad _)

/-- The Hessian of a radial function at a point where `r G'(r)` is critical. -/
private theorem fderiv_fderiv_radial (hφ : ContDiff ℝ ∞ φ)
    (hrad : ∀ x y, vecNorm x = vecNorm y → φ x = φ y) {x : Vec d} (hx : vecNorm x ≠ 0)
    (hcrit : deriv (axis φ) (vecNorm x) + vecNorm x * deriv (deriv (axis φ)) (vecNorm x) = 0)
    (a c : Fin d) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (Pi.single a 1)) x (Pi.single c 1) =
      deriv (axis φ) (vecNorm x) / vecNorm x *
        ((if a = c then 1 else 0) - 2 * x a * x c / vecNorm x ^ 2) := by
  set r := vecNorm x with hr
  have hd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ φ y (Pi.single a 1)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hG1 : ContDiff ℝ ∞ (deriv (axis φ)) := (contDiff_infty_iff_deriv.1 (contDiff_axis hφ)).2
  apply fderiv_eq_of_line (hd.differentiable (by simp) x)
  have hn := hasDerivAt_vecNorm_line x hx c
  have hn0 : vecNorm (x + (0 : ℝ) • (Pi.single c 1 : Vec d)) = r := by simp [hr]
  have h1 : HasDerivAt (deriv (axis φ)) (deriv (deriv (axis φ)) r)
      (vecNorm (x + (0 : ℝ) • (Pi.single c 1 : Vec d))) := by
    rw [hn0]
    exact (hG1.differentiable (by simp) r).hasDerivAt
  have h2 := h1.comp 0 hn
  have hxa : HasDerivAt (fun t : ℝ ↦ (x + t • (Pi.single c 1 : Vec d)) a)
      (if a = c then 1 else 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single c 1 : Vec d) a)).const_add (x a)
    simpa [Pi.single_apply] using this
  have h3 := h2.mul (hxa.div hn (by rw [hn0]; exact hx))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), vecNorm (x + t • (Pi.single c 1 : Vec d)) ≠ 0 :=
    hn.continuousAt.eventually_ne (by rw [hn0]; exact hx)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq
    (hev.mono fun t ht ↦ fderiv_radial hφ hrad ht a)
  have hx' : r ≠ 0 := hx
  have hc : deriv (deriv (axis φ)) r = -deriv (axis φ) r / r := by
    rw [eq_div_iff hx']
    linarith only [hcrit]
  simp only [Function.comp_apply, Pi.div_apply, zero_smul, add_zero, hc, ← hr]
  field_simp
  ring

/-- Step B0: `r G'(r)` has a nonzero extremum at some `r_* ∈ (0, ϱ]`. -/
private theorem exists_critical {ϱ : ℝ} (hϱ : 0 < ϱ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x, ϱ ≤ vecNorm x → φ x = 0) (hne : ∃ x, φ x ≠ 0)
    (hrad : ∀ x y, vecNorm x = vecNorm y → φ x = φ y) :
    ∃ r, 0 < r ∧ r ≤ ϱ ∧ deriv (axis φ) r ≠ 0 ∧
      deriv (axis φ) r + r * deriv (deriv (axis φ)) r = 0 := by
  have hG := contDiff_axis hφ
  have hG1 : ContDiff ℝ ∞ (deriv (axis φ)) := (contDiff_infty_iff_deriv.1 hG).2
  have hzero (t : ℝ) (ht : ϱ ≤ t) : axis φ t = 0 :=
    hsupp _ (by rw [vecNorm_axis]; exact ht.trans (le_abs_self t))
  have hdzero (t : ℝ) (ht : ϱ < t) : deriv (axis φ) t = 0 := by
    have : axis φ =ᶠ[𝓝 t] fun _ ↦ 0 := (eventually_gt_nhds ht).mono fun s hs ↦ hzero s hs.le
    rw [this.deriv_eq, deriv_const]
  let u (t : ℝ) := t * deriv (axis φ) t
  have hu (t : ℝ) : HasDerivAt u (deriv (axis φ) t + t * deriv (deriv (axis φ)) t) t := by
    refine ((hasDerivAt_id t).mul (hG1.differentiable (by simp) t).hasDerivAt).congr_deriv ?_
    simp
  have hcrit (r : ℝ) (hr : r ∈ Set.Ioo 0 (ϱ + 1)) (hr' : u r ≠ 0)
      (h : IsLocalExtr u r) : ∃ r, 0 < r ∧ r ≤ ϱ ∧ deriv (axis φ) r ≠ 0 ∧
        deriv (axis φ) r + r * deriv (deriv (axis φ)) r = 0 := by
    have hd : deriv (axis φ) r ≠ 0 := fun h ↦ hr' (by simp [u, h])
    exact ⟨r, hr.1, not_lt.1 fun h ↦ hd (hdzero r h), hd, h.hasDerivAt_eq_zero (hu r)⟩
  have hcont : Continuous u := continuous_id.mul hG1.continuous
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u (ϱ + 1) = 0 := by simp [u, hdzero (ϱ + 1) (by linarith)]
  by_cases hall : ∀ t ∈ Set.Icc 0 (ϱ + 1), u t = 0
  · -- the profile would be constant
    exfalso
    obtain ⟨x, hx⟩ := hne
    apply hx
    rw [eq_axis hrad]
    rcases le_or_gt ϱ (vecNorm x) with h | h
    · exact hzero _ h
    have hd (t : ℝ) (ht : t ∈ Set.Ico 0 ϱ) : HasDerivWithinAt (axis φ) 0 (Set.Ici t) t := by
      have hv : deriv (axis φ) t = 0 := by
        rcases ht.1.eq_or_lt with rfl | h0
        · have hcl : IsClosed {s | deriv (axis φ) s = 0} :=
            isClosed_eq hG1.continuous continuous_const
          have hmem : (0 : ℝ) ∈ closure (Set.Ioo 0 ϱ) := by
            rw [closure_Ioo hϱ.ne]
            exact ⟨le_rfl, hϱ.le⟩
          refine closure_minimal (fun s hs ↦ ?_) hcl hmem
          exact (mul_eq_zero.1 (hall s ⟨hs.1.le, by linarith [hs.2]⟩)).resolve_left hs.1.ne'
        · exact (mul_eq_zero.1 (hall t ⟨ht.1, by linarith [ht.2]⟩)).resolve_left h0.ne'
      rw [← hv]
      exact (hG.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    have hc := constant_of_has_deriv_right_zero hG.continuous.continuousOn hd
    rw [hc _ ⟨vecNorm_nonneg x, h.le⟩, ← hc ϱ ⟨hϱ.le, le_rfl⟩, hzero ϱ le_rfl]
  push Not at hall
  obtain ⟨t, ht, hut⟩ := hall
  have hI : (Set.Icc 0 (ϱ + 1)).Nonempty := ⟨t, ht⟩
  rcases lt_or_gt_of_ne hut with h | h
  · obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn hI hcont.continuousOn
    have hlt : u r < 0 := (hmin ht).trans_lt h
    have hr' : r ∈ Set.Ioo 0 (ϱ + 1) :=
      ⟨hr.1.lt_of_ne (by rintro rfl; exact hlt.ne hu0),
        hr.2.lt_of_ne (by rintro rfl; exact hlt.ne hu1)⟩
    exact hcrit r hr' hlt.ne (.inl (hmin.isLocalMin (Icc_mem_nhds hr'.1 hr'.2)))
  · obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn hI hcont.continuousOn
    have hlt : 0 < u r := h.trans_le (hmax ht)
    have hr' : r ∈ Set.Ioo 0 (ϱ + 1) :=
      ⟨hr.1.lt_of_ne (by rintro rfl; exact hlt.ne' hu0),
        hr.2.lt_of_ne (by rintro rfl; exact hlt.ne' hu1)⟩
    exact hcrit r hr' hlt.ne' (.inr (hmax.isLocalMax (Icc_mem_nhds hr'.1 hr'.2)))

/-- The point `(r/√2)(e₀ + e_p)` on the diagonal of the coordinate plane `(0, p)`. -/
@[expose] noncomputable def strainPoint (r : ℝ) (p : Fin d) : Vec d :=
  (r / √2) • (Pi.single 0 1 + Pi.single p 1)

/-- Step B0. For a radial profile supported in the ball of radius `ϱ` there are `r_* ∈ (0, ϱ]` and
`h_* ≠ 0` such that for every `p ≠ 0` and `a ∈ {0, p}` the derivative `∂_c ∂_a φ` at
`-(r_*/√2)(e₀ + e_p)` is `h_*` if `{a, c} = {0, p}`, and zero for every other `c`. -/
theorem exists_strainPoint {ϱ : ℝ} (hϱ : 0 < ϱ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x, ϱ ≤ vecNorm x → φ x = 0) (hne : ∃ x, φ x ≠ 0)
    (hrad : ∀ x y, vecNorm x = vecNorm y → φ x = φ y) :
    ∃ r h : ℝ, 0 < r ∧ r ≤ ϱ ∧ h ≠ 0 ∧ ∀ p : Fin d, p ≠ 0 → ∀ c : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (Pi.single 0 1)) (-strainPoint r p) (Pi.single c 1) =
        (if c = p then h else 0) ∧
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (Pi.single p 1)) (-strainPoint r p) (Pi.single c 1) =
        if c = 0 then h else 0 := by
  obtain ⟨r, hr, hrϱ, hG, hcrit⟩ := exists_critical hϱ hφ hsupp hne hrad
  refine ⟨r, -(deriv (axis φ) r / r), hr, hrϱ, neg_ne_zero.2 (div_ne_zero hG hr.ne'),
    fun p hp c ↦ ?_⟩
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2' : (√2 : ℝ) ≠ 0 := by positivity
  have hcoord (i : Fin d) : (-strainPoint r p) i = if i = 0 ∨ i = p then -(r / √2) else 0 := by
    by_cases h0 : i = 0
    · subst h0
      simp [strainPoint, hp.symm]
    · by_cases hip : i = p
      · subst hip
        simp [strainPoint, hp]
      · simp [strainPoint, h0, hip]
  have hsum : ∑ i, (-strainPoint r p) i ^ 2 = r ^ 2 := by
    have hz : ∀ i ∉ ({0, p} : Finset (Fin d)), (-strainPoint r p) i ^ 2 = 0 := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [hcoord, ite_eq_right hi, zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ {0, p}) fun i _ hi ↦ hz i hi,
      Finset.sum_pair hp.symm, hcoord, hcoord, ite_eq_left (.inl rfl), ite_eq_left (.inr rfl),
      neg_sq,
      div_pow, h2]
    ring
  have hn : vecNorm (-strainPoint r p) = r := by
    rw [vecNorm_eq_sqrt, hsum, Real.sqrt_sq hr.le]
  have hH (a : Fin d) := fderiv_fderiv_radial hφ hrad (x := -strainPoint r p)
    (by rw [hn]; exact hr.ne') (by rw [hn]; exact hcrit) a c
  simp only [hn] at hH
  have hprod : 2 * (-(r / √2)) * (-(r / √2)) / r ^ 2 = 1 := by
    field_simp
    exact h2.symm
  have hq0 : (-strainPoint r p) 0 = -(r / √2) := by rw [hcoord, ite_eq_left (.inl rfl)]
  have hqp : (-strainPoint r p) p = -(r / √2) := by rw [hcoord, ite_eq_left (.inr rfl)]
  rw [hH 0, hH p, hq0, hqp]
  by_cases hc0 : c = 0
  · subst hc0
    rw [hq0, hprod, ite_eq_left rfl, ite_eq_right hp.symm, ite_eq_right hp, ite_eq_left rfl]
    exact ⟨by ring, by ring⟩
  by_cases hcp : c = p
  · subst hcp
    rw [hqp, hprod, ite_eq_right (Ne.symm hc0), ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right hc0]
    exact ⟨by ring, by ring⟩
  · rw [hcoord c, ite_eq_right (not_or.2 ⟨hc0, hcp⟩), ite_eq_right (Ne.symm hc0),
      ite_eq_right (Ne.symm hcp), ite_eq_right hcp, ite_eq_right hc0]
    simp

/-- The points of Step B0 lie at sup-norm distance at most `r` from the origin. -/
theorem norm_strainPoint_le {r : ℝ} (hr : 0 ≤ r) {p : Fin d} (hp : p ≠ 0) :
    ‖strainPoint r p‖ ≤ r := by
  have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hdiv : r / √2 ≤ r := div_le_self hr h2
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i ↦ ?_
  have h0 : 0 ≤ r / √2 := by positivity
  have hle : |(Pi.single 0 1 + Pi.single p 1 : Vec d) i| ≤ 1 := by
    by_cases h : i = 0
    · subst h
      simp [hp.symm]
    · by_cases h' : i = p
      · subst h'
        simp [hp]
      · simp [h, h']
  rw [strainPoint, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h0]
  exact (mul_le_of_le_one_right h0 hle).trans hdiv

end Radial

end QuenchedIntermittency.ShellGrowth
