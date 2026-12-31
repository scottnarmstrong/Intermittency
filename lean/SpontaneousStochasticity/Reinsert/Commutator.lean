module

public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.ConvexDomain
public import SpontaneousStochasticity.Radial.Mollifier
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Algsuperdiff.Section4.Support.NormalizedL2
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceExistence
import Homogenization.Sobolev.H1.Algebra.Membership
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-! # Local integration by parts for the reinsertion commutator -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch03 MeasureTheory Radial Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

private theorem reinsertion_commutator_test_ibp {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : H1Function U) (c : ℝ) (i : Fin d)
    {κ b : Vec d → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκc : HasCompactSupport κ) (hκU : tsupport κ ⊆ U) (hb : ContDiff ℝ 1 b) :
    (∫ x in U, u.grad x i * (κ x * b x)) =
      -(∫ x in U, (u x - c) * (fderiv ℝ (fun y => κ y * b y) x) (basisVec i)) := by
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  have hb₁ : MemH1 U b :=
    ⟨H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU hb, rfl⟩
  obtain ⟨v, hv⟩ := memH10_mul_of_contDiff_hasCompactSupport hU hκ hκc hκU hb₁
  let a := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    (contDiff_const (c := c) : ContDiff ℝ 1 (fun _ : Vec d => c))
  let w := u - a
  have hw (x : Vec d) : w x = u x - c := by simp [w, a, H1Function.sub_toFun,
    H1Function.ofContDiffOnIsOpenBoundedConvexDomain, H1Function.ofContDiffOnIsSobolevRegularDomain]
  have hwg (x : Vec d) : w.grad x i = u.grad x i := by
    simp [w, a, H1Function.sub_grad, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
      H1Function.ofContDiffOnIsSobolevRegularDomain]
  have hs : ContDiff ℝ 1 (fun y => κ y * b y) := (hκ.of_le (by simp)).mul hb
  have hweak : HasWeakPartialDerivOn U i (fun y => κ y * b y)
      (fun x => v.toH1Function.grad x i) := by
    rw [← hv]
    exact v.toH1Function.hasWeakGradient i
  have hgrad := HasWeakPartialDerivOn.ae_eq hU.isOpen
    (IntegrableOn.locallyIntegrableOn ((v.toH1Function.gradMemL2 i).integrable one_le_two))
    (((hs.continuous_fderiv (by simp)).clm_apply
      continuous_const).locallyIntegrable.locallyIntegrableOn U)
    hweak (HasWeakPartialDerivOn.of_contDiff hs)
  have he := H1Function.integral_mul_zeroTrace_gradCoord_eq_neg_integral_gradCoord_mul w v i
  have hleft : (∫ x in U, w x * v.toH1Function.grad x i) =
      ∫ x in U, (u x - c) * (fderiv ℝ (fun y => κ y * b y) x) (basisVec i) := by
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx using by rw [hw, hx]
  have hright : (∫ x in U, w.grad x i * v.toH1Function x) =
      ∫ x in U, u.grad x i * (κ x * b x) := by
    simp only [hwg, hv]
  rw [hleft, hright] at he
  linarith only [he]

/-- A scalar entry of the local commutator in sections/05-contraction.tex:327–330.
The four nonnegative bounds are on the kernel, its coordinate derivative,
the coefficient increment, and its coordinate derivative. The centering
constant is arbitrary, so it may be taken to be the potential's cube average. -/
theorem reinsertion_commutator_entry_bound {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : H1Function U) (c : ℝ) (i : Fin d)
    {κ H : Vec d → ℝ} (z : Vec d) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκc : HasCompactSupport κ) (hκU : tsupport κ ⊆ U) (hH : ContDiff ℝ 1 H)
    (K Dκ A DH : ℝ) (hK : 0 ≤ K) (hDκ : 0 ≤ Dκ)
    (hk : ∀ x ∈ U, |κ x| ≤ K)
    (hdk : ∀ x ∈ U, |(fderiv ℝ κ x) (basisVec i)| ≤ Dκ)
    (ha : ∀ x ∈ U, |H x - H z| ≤ A)
    (hdh : ∀ x ∈ U, |(fderiv ℝ H x) (basisVec i)| ≤ DH) :
    |∫ x in U, u.grad x i * (κ x * (H x - H z))| ≤
      (Dκ * A + K * DH) * ∫ x in U, |u x - c| := by
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  rw [reinsertion_commutator_test_ibp hU u c i hκ hκc hκU (hH.sub contDiff_const), abs_neg]
  have hint : Integrable (fun x => (Dκ * A + K * DH) * |u x - c|) (volume.restrict U) :=
    (((u.memL2.sub (memLp_const c)).integrable one_le_two).abs).const_mul _
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hint
  rw [ae_restrict_iff' hU.isOpen.measurableSet]
  filter_upwards with x hx
  have hd : (fderiv ℝ (fun y => κ y * (H y - H z)) x) (basisVec i) =
      (fderiv ℝ κ x) (basisVec i) * (H x - H z) + κ x * (fderiv ℝ H x) (basisVec i) := by
    have hκ' := (hκ.differentiable (by simp) x).hasFDerivAt
    have hH' := (hH.differentiable (by simp) x).hasFDerivAt
    have hp : HasFDerivAt (fun y => κ y * (H y - H z)) _ x :=
      hκ'.mul (hH'.sub_const (H z))
    rw [hp.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [Real.norm_eq_abs, abs_mul, hd, mul_comm (Dκ * A + K * DH)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hdk x hx) (ha x hx) (abs_nonneg _) hDκ)
    (mul_le_mul (hk x hx) (hdh x hx) (abs_nonneg _) hK)

private theorem reinsertion_normalized_l1_le_l2 {d : ℕ} (z : Vec d)
    {r : ℝ} (hr : 0 < r) {f : Vec d → ℝ}
    (hf : MemL2On (openCube z r) f) :
    (r ^ d)⁻¹ * (∫ x in openCube z r, |f x|) ≤ normalizedL2On (openCube z r) f := by
  let Q := openCube z r
  let μ : Measure (Vec d) := ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict Q
  have hvol : volume Q = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side z hr
  let : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hvol]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩
  have hfμ : MemLp f 2 μ := hf.smul_measure ENNReal.ofReal_ne_top
  have htwo : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hLp := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) htwo
    (f := fun x => |f x|) (g := fun _ => 1)
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hfμ.norm) (by simpa using (memLp_const (μ := μ) (p := 2) (1 : ℝ)))
  simp only [mul_one, Real.rpow_two, sq_abs, integral_const, probReal_univ,
    smul_eq_mul, one_pow, Real.one_rpow] at hLp
  rw [← Real.sqrt_eq_rpow, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at hLp
  change _ ≤ normalizedL2On Q f
  simpa only [smul_eq_mul, normalizedL2On, volumeAverage, hvol,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ d)] using hLp

private theorem reinsertion_cube_at_scale_domain {d : ℕ} (m : ℤ) (z : Vec d) :
    IsOpenBoundedConvexDomain (openCube z ((3 : ℝ) ^ m)) := by
  have he := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.isOpenBoundedConvexDomain_openCubeAtScale z m
  rw [openCubeAtScale_eq_pi_Ioo, show Real.rpow 3 (m : ℝ) = (3 : ℝ) ^ m from
    Real.rpow_intCast 3 m] at he
  exact he

private theorem reinsertion_basis_norm {d : ℕ} (i : Fin d) : ‖basisVec i‖ = (1 : ℝ) := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro j
    by_cases hj : j = i <;> simp [basisVec_apply, hj]
  · simpa using norm_le_pi_norm (basisVec i) i

private theorem exists_reinsertion_shifted_kernel_bounds {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ ∀ (m : ℤ) (z : Vec d) (i : Fin d),
    let r : ℝ := (3 : ℝ) ^ m
    let Q := openCube z r
    let κ (x : Vec d) := radialMollifier ζ m (z - x)
    ContDiff ℝ (⊤ : ℕ∞) κ ∧ HasCompactSupport κ ∧ tsupport κ ⊆ Q ∧
      (∀ x ∈ Q, |κ x| ≤ (r ^ d)⁻¹ * K) ∧
      (∀ x ∈ Q, |(fderiv ℝ κ x) (basisVec i)| ≤ (r ^ d)⁻¹ * r⁻¹ * D) := by
  obtain ⟨K, hK⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨D, hD⟩ := (hζ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hζc.fderiv ℝ)
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨K, D, hK₀, hD₀, ?_⟩
  intro m z i r Q κ
  have hr : 0 < r := by dsimp [r]; positivity
  let a (x : Vec d) := r⁻¹ • (z - x)
  have hκ_eq : κ = fun x => (r ^ d)⁻¹ * ζ (a x) := rfl
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := by
    dsimp [a]
    fun_prop
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ := by
    rw [hκ_eq]
    exact contDiff_const.mul (hζ.comp ha)
  have hκc : HasCompactSupport κ := by
    have hscale : HasCompactSupport (radialMollifier ζ m) :=
      (hζc.comp_smul (inv_ne_zero hr.ne')).mul_left
    exact hscale.comp_homeomorph (Homeomorph.subLeft z)
  have hκU : tsupport κ ⊆ Q := by
    rw [hκ_eq]
    refine (tsupport_comp_subset (g := ((r ^ d)⁻¹ * ·)) (mul_zero _) (ζ ∘ a)).trans ?_
    intro x hx
    have hx' := hζs (tsupport_comp_subset_preimage ζ ha.continuous hx)
    have hsmall : euclideanNorm (a x) < 1 / 2 := hx'
    have hnorm := (norm_le_euclideanNorm (a x)).trans_lt hsmall
    rw [show Q = openCube z r from rfl, Classical.openCube_eq_supBall z hr,
      Metric.mem_ball, dist_eq_norm, ← norm_sub_rev z x]
    rw [show ‖a x‖ = r⁻¹ * ‖z - x‖ by simp [a, norm_smul, abs_of_nonneg hr.le]] at hnorm
    rw [← div_eq_inv_mul, div_lt_iff₀ hr] at hnorm
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using hnorm
  have hik : ∀ x ∈ Q, |κ x| ≤ (r ^ d)⁻¹ * K := by
    intro x _
    rw [hκ_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r ^ d)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hK _) (by positivity)
  have hib := reinsertion_basis_norm i
  have hdk : ∀ x ∈ Q, |(fderiv ℝ κ x) (basisVec i)| ≤ (r ^ d)⁻¹ * r⁻¹ * D := by
    intro x _
    let B : Vec d →L[ℝ] Vec d := r⁻¹ • (-ContinuousLinearMap.id ℝ (Vec d))
    have ha' : HasFDerivAt a B x := by
      have hs : HasFDerivAt ((fun _ : Vec d => z) - id)
          (-ContinuousLinearMap.id ℝ (Vec d)) x := by
        rw [← zero_sub (ContinuousLinearMap.id ℝ (Vec d))]
        exact (hasFDerivAt_const z x).sub (hasFDerivAt_id x)
      exact hs.const_smul r⁻¹
    have hκ' : HasFDerivAt κ ((r ^ d)⁻¹ • (fderiv ℝ ζ (a x)).comp B) x := by
      rw [hκ_eq]
      exact (((hζ.differentiable (by simp) (a x)).hasFDerivAt).comp x ha').const_mul _
    rw [hκ'.fderiv, ← Real.norm_eq_abs, smul_apply, ContinuousLinearMap.comp_apply, norm_smul]
    have hB : ‖B (basisVec i)‖ = r⁻¹ := by simp [B, smul_apply, norm_smul, hib, abs_of_nonneg hr.le]
    calc
      _ ≤ ‖(r ^ d)⁻¹‖ * (‖fderiv ℝ ζ (a x)‖ * ‖B (basisVec i)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [hB, Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ d)⁻¹), mul_assoc, mul_comm r⁻¹ D]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD _) (by positivity))
          (by positivity)
  exact ⟨hκ, hκc, hκU, hik, hdk⟩

/-- At scale `m`, an entry of the commutator is at most a constant times
the derivative bound for that entry of the coefficient and the normalized
oscillation of the potential. Dividing the coefficient by the effective
diffusivity gives the normalization used at sections/05-contraction.tex:330. -/
theorem exists_reinsertion_radial_commutator_entry_bound {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (z : Vec d) (i : Fin d),
    let Q := openCube z ((3 : ℝ) ^ m)
    ∀ (u : H1Function Q) (H : Vec d → ℝ), ContDiff ℝ 1 H →
    ∀ L : ℝ, 0 ≤ L → (∀ x ∈ Q, ‖fderiv ℝ H x‖ ≤ L) →
    |∫ x in Q, u.grad x i * (radialMollifier ζ m (z - x) * (H x - H z))| ≤
      C * L * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun) := by
  obtain ⟨K, D, hK, hD, htest⟩ := exists_reinsertion_shifted_kernel_bounds ζ hζ hζc hζs
  refine ⟨D / 2 + K, by positivity, ?_⟩
  intro m z i Q u H hH L hL hder
  let r : ℝ := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : IsOpenBoundedConvexDomain Q := reinsertion_cube_at_scale_domain m z
  obtain ⟨hκ, hκc, hκU, hik, hdk⟩ := htest m z i
  have hib := reinsertion_basis_norm i
  have hz : z ∈ Q := by
    rw [show Q = openCube z r from rfl, Classical.openCube_eq_supBall z hr]
    exact Metric.mem_ball_self (by positivity)
  have hdiff : ∀ x ∈ Q, |H x - H z| ≤ L * (r / 2) := by
    intro x hx
    have h := hQ.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => ((hH.differentiable (by simp) y).hasFDerivAt).hasFDerivWithinAt) hder hz hx
    have hx' : ‖x - z‖ < r / 2 := by
      change x ∈ openCube z r at hx
      rwa [Classical.openCube_eq_supBall z hr, Metric.mem_ball, dist_eq_norm] at hx
    rw [← Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left hx'.le hL)
  have hcoord (x : Vec d) (hx : x ∈ Q) : |(fderiv ℝ H x) (basisVec i)| ≤ L := by
    rw [← Real.norm_eq_abs]
    simpa only [hib, mul_one] using (ContinuousLinearMap.le_opNorm (fderiv ℝ H x) (basisVec i)).trans
      (mul_le_mul_of_nonneg_right (hder x hx) (norm_nonneg _))
  let c := volumeAverage Q u.toFun
  have h := reinsertion_commutator_entry_bound hQ u c i z hκ hκc hκU hH
    ((r ^ d)⁻¹ * K) ((r ^ d)⁻¹ * r⁻¹ * D) (L * (r / 2)) L
    (by positivity) (by positivity) hik hdk hdiff hcoord
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hL2 := reinsertion_normalized_l1_le_l2 z hr (u.memL2.sub (memLp_const c))
  refine h.trans ?_
  rw [show (r ^ d)⁻¹ * r⁻¹ * D * (L * (r / 2)) + (r ^ d)⁻¹ * K * L =
      (D / 2 + K) * L * (r ^ d)⁻¹ by field_simp [hr.ne'], mul_assoc]
  exact mul_le_mul_of_nonneg_left hL2 (by positivity)

/-- Testing the weak gradient against the source mollifier at scale `m`
uses only the normalized oscillation of the potential, with the factor
`3 ^ (-m)` from sections/05-contraction.tex:329. -/
theorem exists_reinsertion_mollified_gradient_entry_bound {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (z : Vec d) (i : Fin d),
      let Q := openCube z ((3 : ℝ) ^ m)
      ∀ u : H1Function Q,
      |∫ x in Q, radialMollifier ζ m (z - x) * u.grad x i| ≤
        C * (3 : ℝ) ^ (-m) * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun) := by
  obtain ⟨_, D, _, hD, htest⟩ := exists_reinsertion_shifted_kernel_bounds ζ hζ hζc hζs
  refine ⟨D, hD, ?_⟩
  intro m z i Q u
  let r : ℝ := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  let κ (x : Vec d) := radialMollifier ζ m (z - x)
  obtain ⟨hκ, hκc, hκU, _, hdk⟩ := htest m z i
  have hQ : IsOpenBoundedConvexDomain Q := reinsertion_cube_at_scale_domain m z
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let c := volumeAverage Q u.toFun
  have hi := reinsertion_commutator_test_ibp hQ u c i hκ hκc hκU
    (contDiff_const (c := (1 : ℝ)))
  simp only [mul_one] at hi
  rw [show (fun x => κ x * u.grad x i) = (fun x => u.grad x i * κ x) from funext (fun _ => mul_comm _ _),
    hi, abs_neg, ← Real.norm_eq_abs]
  let A := (r ^ d)⁻¹ * r⁻¹ * D
  have hI : Integrable (fun x => A * |u x - c|) (volume.restrict Q) :=
    ((u.memL2.sub (memLp_const c)).integrable one_le_two).abs.const_mul A
  have hb : ∀ᵐ x ∂volume.restrict Q,
      ‖(u x - c) * (fderiv ℝ κ x) (basisVec i)‖ ≤ A * |u x - c| := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hdk x hx) (abs_nonneg _)
  have h := norm_integral_le_of_norm_le hI hb
  rw [integral_const_mul] at h
  refine h.trans ?_
  have hL2 := reinsertion_normalized_l1_le_l2 z hr (u.memL2.sub (memLp_const c))
  rw [zpow_neg, show (3 : ℝ) ^ m = r from rfl, show A = D * r⁻¹ * (r ^ d)⁻¹ by
    dsimp only [A]; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left hL2 (by positivity)

/-- The derivative of the convolution of the locally zero-extended
potential at the cube center is the convolution of its weak gradient there.
Compact support of the shifted kernel inside the cube permits the
integration by parts used in sections/05-contraction.tex:329. -/
theorem reinsertion_radial_fderiv_eq_gradient_pairing {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)})
    (m : ℤ) (z : Vec d) (i : Fin d) (u : H1Function (openCube z ((3 : ℝ) ^ m))) :
    let Q := openCube z ((3 : ℝ) ^ m)
    let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator u.toFun
    (fderiv ℝ M z) (basisVec i) = ∫ x in Q, radialMollifier ζ m (z - x) * u.grad x i := by
  intro Q M
  let r : ℝ := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : IsOpenBoundedConvexDomain Q := reinsertion_cube_at_scale_domain m z
  let κ := radialMollifier ζ m
  let K (x : Vec d) := κ (z - x)
  let f := Q.indicator u.toFun
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hκ : ContDiff ℝ 1 κ :=
    contDiff_const.mul ((hζ.of_le (by simp)).comp (contDiff_id.const_smul r⁻¹))
  have hκc : HasCompactSupport κ := (hζc.comp_smul (inv_ne_zero hr.ne')).mul_left
  have hf₂ : MemLp f 2 volume := (memLp_indicator_iff_restrict hQ.isOpen.measurableSet).mpr u.memL2
  have hf := hf₂.locallyIntegrable (by norm_num)
  have he : (fderiv ℝ M z) (basisVec i) = ∫ x in Q, u x * (fderiv ℝ κ (z - x)) (basisVec i) := by
    have hder : HasFDerivAt M ((f ⋆[L.flip.precompR (Vec d), volume] fderiv ℝ κ) z) z := by
      change HasFDerivAt (κ ⋆[L, volume] f) _ z
      rw [← convolution_flip]
      exact hκc.hasFDerivAt_convolution_right L.flip hf hκ z
    rw [hder.fderiv, convolution_precompR_apply L.flip hf (hκc.fderiv ℝ)
      (hκ.continuous_fderiv (by simp)), convolution_def]
    have hpoint : (fun x => L.flip (f x) (fderiv ℝ κ (z - x) (basisVec i))) =
        Q.indicator (fun x => u x * (fderiv ℝ κ (z - x)) (basisVec i)) := by
      classical
      funext x
      by_cases hx : x ∈ Q
      · simp [f, L, hx, smul_eq_mul, mul_comm]
      · simp [f, L, hx]
    rw [hpoint, integral_indicator hQ.isOpen.measurableSet]
  have hshift (x : Vec d) : (fderiv ℝ K x) (basisVec i) =
      -(fderiv ℝ κ (z - x)) (basisVec i) := by
    have hs : HasFDerivAt ((fun _ : Vec d => z) - id) (-ContinuousLinearMap.id ℝ (Vec d)) x := by
      rw [← zero_sub (ContinuousLinearMap.id ℝ (Vec d))]
      exact (hasFDerivAt_const z x).sub (hasFDerivAt_id x)
    have hcomp : HasFDerivAt K ((fderiv ℝ κ (z - x)).comp (-ContinuousLinearMap.id ℝ (Vec d))) x :=
      ((hκ.differentiable (by simp) (z - x)).hasFDerivAt).comp x hs
    rw [hcomp.fderiv]
    simp
  obtain ⟨_, _, _, _, htest⟩ := exists_reinsertion_shifted_kernel_bounds ζ hζ hζc hζs
  obtain ⟨hK, hKc, hKQ, _, _⟩ := htest m z i
  have hi := reinsertion_commutator_test_ibp hQ u 0 i hK hKc hKQ
    (contDiff_const (c := (1 : ℝ)))
  simp only [mul_one, sub_zero] at hi
  change (∫ x in Q, u.grad x i * K x) =
    -(∫ x in Q, u x * (fderiv ℝ K x) (basisVec i)) at hi
  simp only [hshift, mul_neg, integral_neg, neg_neg] at hi
  rw [he, ← hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => mul_comm _ _

end SpontaneousStochasticity.Reinsert
