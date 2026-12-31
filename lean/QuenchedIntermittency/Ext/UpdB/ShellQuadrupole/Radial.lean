module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Profile
public import SpontaneousStochasticity.Newton.Kernel
import IntermittentField.Second.Sphere.Polar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Radial integrals for the quadrupole response

Polar coordinates on `Vec d`, the integral of a homogeneous function of degree `-d` over an annulus,
and the first moments of the Laplacian of the truncated dipole (Step D3 of
`sections/13-bshells.tex`, lines 214–218). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology Set
open AnomalousScaling QuenchedIntermittency.ShellGrowth
open IntermittentField IntermittentField.Dimension SpontaneousStochasticity.Newton
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

private theorem mp_ofLp (d : ℕ) : MeasurePreserving
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)

/-- Polar factorization on `Vec d`. -/
theorem polar_vec (hd : 0 < d) {g : Vec d → ℝ} (hg : Continuous g) {h : ℝ → ℝ}
    (hh : Integrable fun x : Vec d ↦ h (vecNorm x)) :
    Integrable (fun x : Vec d ↦ g ((vecNorm x)⁻¹ • x) * h (vecNorm x)) ∧
      ∫ x : Vec d, g ((vecNorm x)⁻¹ • x) * h (vecNorm x) =
        (∫ ξ : USphere d, g (WithLp.ofLp ξ.1) ∂sphereProb d) * ∫ x : Vec d, h (vecNorm x) := by
  have mp := mp_ofLp d
  have he := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have h1 := (mp.integrable_comp_emb he (g := fun x : Vec d ↦ h (vecNorm x))).2 hh
  have h2 := scsph_polar hd (g := fun p ↦ g (WithLp.ofLp p)) (by fun_prop) (h := h) h1
  have e : (fun x : Vec d ↦ g ((vecNorm x)⁻¹ • x) * h (vecNorm x)) ∘
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm =
        fun p ↦ g (WithLp.ofLp (‖p‖⁻¹ • p)) * h ‖p‖ := rfl
  refine ⟨(mp.integrable_comp_emb he).1 (e ▸ h2.1), ?_⟩
  rw [← mp.integral_comp he, ← mp.integral_comp he (fun x : Vec d ↦ h (vecNorm x))]
  exact h2.2

/-- The integral of a radial function. -/
theorem radial_vec (hd : 0 < d) (h : ℝ → ℝ) :
    (Integrable (fun x : Vec d ↦ h (vecNorm x)) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * h r) (Ioi 0)) ∧
    ∫ x : Vec d, h (vecNorm x) = newtonSphereArea d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * h r := by
  have : NeZero d := ⟨hd.ne'⟩
  have mp := mp_ofLp d
  have he := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have h1 := integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) (f := h)
  have h2 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) h
  rw [finrank_euclideanSpace_fin] at h1 h2
  refine ⟨(mp.integrable_comp_emb he).symm.trans h1, ?_⟩
  rw [← mp.integral_comp he]
  refine h2.trans ?_
  simp only [nsmul_eq_mul, smul_eq_mul, newtonSphereArea, mul_assoc]

/-- The integral over an annulus of a homogeneous function of degree `-d`. -/
theorem integral_annulus (hd : 0 < d) {g : Vec d → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    IntegrableOn (fun w : Vec d ↦ g ((vecNorm w)⁻¹ • w) * (vecNorm w ^ d)⁻¹)
        {w | vecNorm w ∈ Ioc a b} ∧
      ∫ w in {w : Vec d | vecNorm w ∈ Ioc a b}, g ((vecNorm w)⁻¹ • w) * (vecNorm w ^ d)⁻¹ =
        newtonSphereArea d * Real.log (b / a) *
          ∫ ξ : USphere d, g (WithLp.ofLp ξ.1) ∂sphereProb d := by
  let h : ℝ → ℝ := (Ioc a b).indicator fun r ↦ (r ^ d)⁻¹
  have hS : MeasurableSet {w : Vec d | vecNorm w ∈ Ioc a b} := by
    have : Continuous (vecNorm : Vec d → ℝ) := by unfold vecNorm; fun_prop
    exact this.measurable measurableSet_Ioc
  have hr : (fun r : ℝ ↦ r ^ (d - 1) * h r) = (Ioc a b).indicator fun r ↦ r⁻¹ := by
    funext r
    by_cases hr : r ∈ Ioc a b
    · have h0 : r ≠ 0 := (ha.trans hr.1).ne'
      simp only [h, indicator_of_mem hr]
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp
    · simp only [h, indicator_of_notMem hr, mul_zero]
  have hI : Ioi (0 : ℝ) ∩ Ioc a b = Ioc a b :=
    inter_eq_right.2 fun r hr ↦ ha.trans hr.1
  have hc : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc a b) :=
    ((continuousOn_inv₀.mono fun r hr ↦ (ha.trans_le hr.1).ne').integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨hi, he⟩ := radial_vec hd h
  rw [hr] at hi he
  have hi' := hi.2 ((integrable_indicator_iff measurableSet_Ioc).2 hc).integrableOn
  rw [setIntegral_indicator measurableSet_Ioc, hI, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)] at he
  obtain ⟨p1, p2⟩ := polar_vec hd hg hi'
  have e : (fun x : Vec d ↦ g ((vecNorm x)⁻¹ • x) * h (vecNorm x)) =
      {w : Vec d | vecNorm w ∈ Ioc a b}.indicator
        fun w ↦ g ((vecNorm w)⁻¹ • w) * (vecNorm w ^ d)⁻¹ := by
    funext w
    by_cases hw : vecNorm w ∈ Ioc a b
    · rw [indicator_of_mem (by exact hw)]
      simp only [h, indicator_of_mem hw]
    · rw [indicator_of_notMem (by exact hw)]
      simp only [h, indicator_of_notMem hw, mul_zero]
  rw [e] at p1 p2
  refine ⟨(integrable_indicator_iff hS).1 p1, ?_⟩
  rw [← integral_indicator hS, p2, he]
  ring

/-! ### The moments of the Laplacian of the truncated dipole -/

/-- The Laplacian of the truncated dipole, a smooth function supported in the unit ball. -/
@[expose] noncomputable def dipoleSource (i : Fin d) : Vec d → ℝ :=
  radialDipole i (laplaceProfile d (dipoleProfile d))

theorem contDiff_laplaceProfile (d : ℕ) : ContDiff ℝ ∞ (laplaceProfile d (dipoleProfile d)) := by
  have h1 := contDiff_deriv_profile (contDiff_dipoleProfile d)
  exact ((contDiff_const.mul contDiff_id).mul (contDiff_deriv_profile h1)).add
    (contDiff_const.mul h1)

theorem continuous_dipoleSource (i : Fin d) : Continuous (dipoleSource i) :=
  (contDiff_radialDipole i (contDiff_laplaceProfile d)).continuous

theorem dipoleSource_of_gt (i : Fin d) {x : Vec d} (hx : 1 < vecNorm x) : dipoleSource i x = 0 := by
  have hq : 1 < vecNormSq x := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact one_lt_pow₀ hx two_ne_zero
  rw [dipoleSource, radialDipole, laplaceProfile_dipoleProfile_of_gt hq, mul_zero]

theorem hasCompactSupport_of_vecNorm {f : Vec d → ℝ} {R : ℝ}
    (hf : ∀ x, R < vecNorm x → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) R) fun x hx ↦ hf x ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact hx.trans_le (norm_le_vecNorm x)

/-- The radial integral behind the first moment. -/
private theorem radial_moment (hd : 0 < d) :
    Integrable (fun x : Vec d ↦ vecNorm x ^ 2 * laplaceProfile d (dipoleProfile d) (vecNorm x ^ 2)) ∧
      ∫ x : Vec d, vecNorm x ^ 2 * laplaceProfile d (dipoleProfile d) (vecNorm x ^ 2) =
        newtonSphereArea d * -d := by
  set g := dipoleProfile d
  have h1 := contDiff_deriv_profile (contDiff_dipoleProfile d)
  let H (r : ℝ) : ℝ := 2 * r ^ (d + 2) * deriv g (r ^ 2)
  let H' (r : ℝ) : ℝ := r ^ (d - 1) * (r ^ 2 * laplaceProfile d g (r ^ 2))
  have hH (r : ℝ) : HasDerivAt H (H' r) r := by
    have a := (hasDerivAt_pow (d + 2) r).const_mul 2
    have b := (h1.differentiable (by simp) (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
    refine (a.mul b).congr_deriv ?_
    simp only [H', laplaceProfile, Function.comp_apply]
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel, show n + 1 + 2 - 1 = n + 2 by omega]
    push_cast
    ring
  have hcont : Continuous fun r : ℝ ↦ r ^ 2 * laplaceProfile d g (r ^ 2) := by
    have := (contDiff_laplaceProfile d).continuous
    fun_prop
  have hzero (r : ℝ) (hr : 1 < r) : laplaceProfile d g (r ^ 2) = 0 :=
    laplaceProfile_dipoleProfile_of_gt (one_lt_pow₀ hr two_ne_zero)
  have hint : IntegrableOn H' (Ioi 0) := by
    have hc : Continuous H' := (continuous_pow _).mul hcont
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine (hc.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Ioc_subset_Icc_self).union ?_
    refine (integrableOn_zero (ε' := ℝ)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp [H', hzero r hr]
  have hlim : Tendsto H atTop (𝓝 (-(d : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with r hr
    have h0 : (0 : ℝ) < r := by linarith
    have hr2 : 1 < r ^ 2 := one_lt_pow₀ hr two_ne_zero
    simp only [H, g]
    rw [deriv_dipoleProfile_of_gt hr2, ← Real.rpow_natCast r 2, ← Real.rpow_mul h0.le,
      show ((2 : ℕ) : ℝ) * (-((d : ℝ) / 2) - 1) = -((d + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg h0.le, Real.rpow_natCast]
    field_simp
  obtain ⟨hi, he⟩ := radial_vec hd fun r ↦ r ^ 2 * laplaceProfile d g (r ^ 2)
  refine ⟨hi.2 hint, he.trans ?_⟩
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hH r) hint hlim
  change _ * (∫ r in Ioi (0 : ℝ), H' r) = _
  rw [this]
  simp [H]

/-- `∫ x_a Δ(x_i g) = -ω δ_{ai}`. -/
theorem integral_coord_mul_dipoleSource (hd : 0 < d) (a i : Fin d) :
    ∫ x : Vec d, x a * dipoleSource i x = if a = i then -newtonSphereArea d else 0 := by
  obtain ⟨hi, he⟩ := radial_moment hd
  have h := (polar_vec hd (g := fun y ↦ y a * y i) (by fun_prop)
    (h := fun r ↦ r ^ 2 * laplaceProfile d (dipoleProfile d) (r ^ 2)) hi).2
  have e (x : Vec d) : x a * dipoleSource i x =
      ((vecNorm x)⁻¹ • x) a * ((vecNorm x)⁻¹ • x) i *
        (vecNorm x ^ 2 * laplaceProfile d (dipoleProfile d) (vecNorm x ^ 2)) := by
    simp only [dipoleSource, radialDipole, Pi.smul_apply, smul_eq_mul, vecNorm_sq_eq_vecNormSq]
    by_cases hx : vecNorm x = 0
    · have h0 (k : Fin d) : x k = 0 := abs_eq_zero.1
        (le_antisymm ((abs_apply_le_vecNorm x k).trans hx.le) (abs_nonneg _))
      simp [h0]
    · rw [← vecNorm_sq_eq_vecNormSq]
      field_simp
  simp only [e]
  have hs := integral_coord_mul hd a i
  rw [h, he, hs]
  split_ifs
  · have : (d : ℝ) ≠ 0 := by positivity
    field_simp
  · ring

/-- `∫ Δ(x_i g) = 0`. -/
theorem integral_dipoleSource (i : Fin d) : ∫ x : Vec d, dipoleSource i x = 0 := by
  have h := integral_neg_eq_self (dipoleSource i) volume
  have e (x : Vec d) : dipoleSource i (-x) = -dipoleSource i x := by
    have : vecNormSq (-x) = vecNormSq x := by simp [vecNormSq, vecDot]
    rw [dipoleSource, radialDipole, radialDipole, this, Pi.neg_apply]
    ring
  simp only [e, integral_neg] at h
  linarith

end QuenchedIntermittency.ShellQuadrupole
