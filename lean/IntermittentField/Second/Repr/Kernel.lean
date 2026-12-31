module

public import SpontaneousStochasticity.Newton.Kernel
public import IntermittentField.Second.Green.Weyl
import SpontaneousStochasticity.Newton.Radial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The kernel `𝖭(w) = (∂_kΓ)(x - w)` of Lemma 13.2(ii)

`sections/10-second.tex:63-66`. `Γ` is the fundamental solution of `-Δ`, so that
`∇Γ(z) = -newtonKernel z` and `𝖭(w) = newtonKernel (w - x)`, in the component `k`. This file gives
local integrability, smoothness off `x`, harmonicity off `x` and the bound `|∇𝖭| ≤ C` away from `x`.
-/

public section

open MeasureTheory Homogenization WithLp Metric SpontaneousStochasticity.Newton Filter
open scoped Topology

namespace IntermittentField

variable {d : ℕ}

/-- `𝖭(w) = (∂_kΓ)(x - w)`, `Γ` the fundamental solution of `-Δ` on `ℝ^d`. -/
@[expose] noncomputable def sorepr_kernel (k : Fin d) (x w : Vec d) : ℝ :=
  newtonKernel (toLp 2 (w - x)) k

private def sorepr_sq (x w : Vec d) : ℝ := ∑ i, (w i - x i) ^ 2

private theorem sorepr_sq_pos {x w : Vec d} (h : w ≠ x) : 0 < sorepr_sq x w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, by have := sub_ne_zero.2 hi; positivity⟩

private theorem sorepr_kernel_eq (k : Fin d) {x w : Vec d} (h : w ≠ x) :
    sorepr_kernel k x w =
      (newtonSphereArea d)⁻¹ * (sorepr_sq x w ^ (-(d : ℝ) / 2) * (w k - x k)) := by
  have hn : ‖(toLp 2 (w - x) : EuclideanSpace ℝ (Fin d))‖ = sorepr_sq x w ^ (1 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    simp [sorepr_sq]
  have he : (‖(toLp 2 (w - x) : EuclideanSpace ℝ (Fin d))‖ ^ d)⁻¹ =
      sorepr_sq x w ^ (-(d : ℝ) / 2) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul (sorepr_sq_pos h).le,
      ← Real.rpow_neg (sorepr_sq_pos h).le]
    congr 1
    ring
  simp only [sorepr_kernel, newtonKernel, PiLp.smul_apply, smul_eq_mul]
  rw [he]
  rfl

/-- `𝖭` is smooth away from `x`. -/
theorem sorepr_kernel_contDiffAt (k : Fin d) {x w : Vec d} (h : w ≠ x) {n : ℕ∞} :
    ContDiffAt ℝ n (sorepr_kernel k x) w := by
  have hS : ContDiffAt ℝ n (sorepr_sq x) w := by
    unfold sorepr_sq
    exact ContDiffAt.sum fun i _ => ((contDiffAt_apply ℝ ℝ i w).sub contDiffAt_const).pow 2
  have hk : ContDiffAt ℝ n (fun y : Vec d => y k - x k) w :=
    (contDiffAt_apply ℝ ℝ k w).sub contDiffAt_const
  have H : ContDiffAt ℝ n (fun y => (newtonSphereArea d)⁻¹ *
      (sorepr_sq x y ^ (-(d : ℝ) / 2) * (y k - x k))) w :=
    contDiffAt_const.mul ((hS.rpow_const_of_ne (sorepr_sq_pos h).ne').mul hk)
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with y hy using sorepr_kernel_eq k hy

private theorem sorepr_sq_hasFDerivAt (x w : Vec d) (p : ℝ) (h : w ≠ x) (i : Fin d) :
    HasFDerivAt (fun y => sorepr_sq x y ^ p) (p • sorepr_sq x w ^ (p - 1) •
        ∑ j, (2 * (w j - x j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) w ∧
      (∑ j, (2 * (w j - x j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
        (basisVec i) = 2 * (w i - x i) := by
  constructor
  · have hS : HasFDerivAt (sorepr_sq x) (∑ j, (2 * (w j - x j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) w := by
      unfold sorepr_sq
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have := ((hasFDerivAt_apply (𝕜 := ℝ) j w).sub_const (x j)).pow 2
      simpa using this
    have := hS.rpow_const (p := p) (Or.inl (sorepr_sq_pos h).ne')
    rwa [← smul_smul] at this
  · simp [basisVec, Pi.single_apply]

/-- `∂_i 𝖭`, away from `x`. -/
private theorem sorepr_kernel_deriv (k : Fin d) {x w : Vec d} (h : w ≠ x) (i : Fin d) :
    fderiv ℝ (sorepr_kernel k x) w (basisVec i) = (newtonSphereArea d)⁻¹ *
      (sorepr_sq x w ^ (-(d : ℝ) / 2) * (if i = k then 1 else 0) +
        -(d : ℝ) * (w i - x i) * (w k - x k) * sorepr_sq x w ^ (-(d : ℝ) / 2 - 1)) := by
  obtain ⟨hp, hv⟩ := sorepr_sq_hasFDerivAt x w (-(d : ℝ) / 2) h i
  have hk := (hasFDerivAt_apply (𝕜 := ℝ) k w).sub_const (x k)
  have hN : HasFDerivAt (sorepr_kernel k x) _ w :=
    ((hp.mul hk).const_mul (newtonSphereArea d)⁻¹).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds h] with y hy using sorepr_kernel_eq k hy)
  rw [hN.fderiv]
  simp only [smul_apply, add_apply, hv, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  rw [show (basisVec i : Vec d) k = if i = k then 1 else 0 by
    simp [basisVec, Pi.single_apply, eq_comm]]
  ring

/-- `Δ𝖭 = 0` away from `x`. -/
theorem sorepr_kernel_harmonic (k : Fin d) {x w : Vec d} (h : w ≠ x) :
    euclideanCoordLaplacian (sorepr_kernel k x) w = 0 := by
  set p : ℝ := -(d : ℝ) / 2 with hp
  have hS := sorepr_sq_pos h
  have h2 : ∀ i, euclideanCoordDeriv i (euclideanCoordDeriv i (sorepr_kernel k x)) w =
      (newtonSphereArea d)⁻¹ * (sorepr_sq x w ^ (p - 1) * (-(d : ℝ)) *
        ((if i = k then w i - x i else 0) + (w k - x k) + (w i - x i) * (if i = k then 1 else 0)) +
        2 * d * (d / 2 + 1) * (w k - x k) * sorepr_sq x w ^ (p - 1 - 1) * (w i - x i) ^ 2) := by
    intro i
    have e : euclideanCoordDeriv i (sorepr_kernel k x) =ᶠ[𝓝 w] fun y => (newtonSphereArea d)⁻¹ *
        (sorepr_sq x y ^ p * (if i = k then 1 else 0) +
          -(d : ℝ) * (y i - x i) * (y k - x k) * sorepr_sq x y ^ (p - 1)) := by
      filter_upwards [isOpen_ne.mem_nhds h] with y hy using sorepr_kernel_deriv k hy i
    obtain ⟨h0, h0v⟩ := sorepr_sq_hasFDerivAt x w p h i
    obtain ⟨h1, -⟩ := sorepr_sq_hasFDerivAt x w (p - 1) h i
    have hi := (hasFDerivAt_apply (𝕜 := ℝ) i w).sub_const (x i)
    have hk := (hasFDerivAt_apply (𝕜 := ℝ) k w).sub_const (x k)
    have H := ((h0.mul_const (if i = k then (1 : ℝ) else 0)).add
      (((hi.const_mul (-(d : ℝ))).mul hk).mul h1)).const_mul (newtonSphereArea d)⁻¹
    have H' := H.congr_of_eventuallyEq e
    change fderiv ℝ (euclideanCoordDeriv i (sorepr_kernel k x)) w (basisVec i) = _
    rw [H'.fderiv]
    simp only [smul_apply, add_apply, h0v, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.mul_apply]
    rw [show (basisVec i : Vec d) k = if i = k then 1 else 0 by
        simp [basisVec, Pi.single_apply, eq_comm],
      show (basisVec i : Vec d) i = 1 by simp [basisVec]]
    simp only [hp]
    split_ifs <;> ring
  change ∑ i, euclideanCoordDeriv i (euclideanCoordDeriv i (sorepr_kernel k x)) w = 0
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hSS : ∑ i, (w i - x i) ^ 2 = sorepr_sq x w := rfl
  have hpow : sorepr_sq x w ^ (p - 1 - 1) * sorepr_sq x w = sorepr_sq x w ^ (p - 1) := by
    conv_rhs => rw [show p - 1 = p - 1 - 1 + 1 by ring, Real.rpow_add_one hS.ne']
  have hsum : ∑ i, ((if i = k then w i - x i else 0) + (w k - x k) +
      (w i - x i) * (if i = k then 1 else 0)) = (d + 2) * (w k - x k) := by
    simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, hSS, mul_assoc _ (sorepr_sq x w ^ (p - 1 - 1)), hpow]
  simp only [hp]
  ring

/-- `|∂_i 𝖭| ≤ C` at sup-distance at least `1` from `x`. -/
theorem sorepr_kernel_deriv_le (hd : 0 < d) (k i : Fin d) {x w : Vec d} (h : 1 ≤ ‖w - x‖) :
    |fderiv ℝ (sorepr_kernel k x) w (basisVec i)| ≤ (newtonSphereArea d)⁻¹ * (1 + d) := by
  have hne : w ≠ x := fun e => by
    rw [e, sub_self, norm_zero] at h
    exact absurd h (by norm_num)
  have hS := sorepr_sq_pos hne
  have hterm : ∀ j, (w j - x j) ^ 2 ≤ sorepr_sq x w := fun j =>
    Finset.single_le_sum (f := fun j => (w j - x j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hS1 : 1 ≤ sorepr_sq x w := by
    by_contra hc
    refine absurd h (not_le.2 ((pi_norm_lt_iff one_pos).2 fun j => ?_))
    rw [Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one]
    exact (hterm j).trans_lt (not_le.1 hc)
  have hmul : |(w i - x i) * (w k - x k)| ≤ sorepr_sq x w := by
    rw [abs_le]
    constructor <;> nlinarith [hterm i, hterm k, sq_nonneg (w i - x i + (w k - x k)),
      sq_nonneg (w i - x i - (w k - x k))]
  have hpow : sorepr_sq x w ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hS1 (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hP : 0 ≤ sorepr_sq x w ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hS.le _
  have hsub : sorepr_sq x w ^ (-(d : ℝ) / 2 - 1) * sorepr_sq x w =
      sorepr_sq x w ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add_one hS.ne', sub_add_cancel]
  rw [sorepr_kernel_deriv k hne, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (newton_sphereArea_pos hd).le)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    (inv_nonneg.2 (newton_sphereArea_pos hd).le)
  · rw [abs_mul, abs_of_nonneg hP]
    refine (mul_le_of_le_one_right hP ?_).trans hpow
    split_ifs <;> simp
  · have hQ : 0 ≤ sorepr_sq x w ^ (-(d : ℝ) / 2 - 1) := Real.rpow_nonneg hS.le _
    rw [mul_assoc (-(d : ℝ)), abs_mul, abs_mul, abs_neg, Nat.abs_cast, abs_of_nonneg hQ, mul_assoc]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    refine le_trans ?_ hpow
    rw [← hsub, mul_comm]
    exact mul_le_mul_of_nonneg_left hmul hQ

/-- `𝖭` is locally integrable. -/
theorem sorepr_kernel_locallyIntegrable (hd : 0 < d) (k : Fin d) (x : Vec d) :
    LocallyIntegrable (sorepr_kernel k x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have he : MeasurePreserving (fun w : Vec d => (toLp 2 (w - x) : EuclideanSpace ℝ (Fin d)))
      volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp (measurePreserving_sub_right volume x)
  have hemb : MeasurableEmbedding (fun w : Vec d => (toLp 2 (w - x) : EuclideanSpace ℝ (Fin d))) :=
    ((MeasurableEquiv.subRight x).trans (MeasurableEquiv.toLp 2 (Vec d))).measurableEmbedding
  have hc : Continuous (fun w : Vec d => (toLp 2 (w - x) : EuclideanSpace ℝ (Fin d))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)
  obtain ⟨R, hR⟩ := (hK.image hc).isBounded.subset_ball 0
  have hi : IntegrableOn (fun w : Vec d => ‖(toLp 2 (w - x) : EuclideanSpace ℝ (Fin d))‖ ^
      ((1 : ℝ) - d)) K := by
    have h := newton_radial_integrable (d := d) (R := R) (s := 0) hd zero_lt_one
    simp only [sub_zero] at h
    exact (he.integrableOn_image hemb).1 (h.mono_set hR)
  refine (hi.const_mul (newtonSphereArea d)⁻¹).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact ((EuclideanSpace.proj k).continuous.measurable.comp
      (newton_kernel_measurable.comp hc.measurable)).aestronglyMeasurable
  · exact (PiLp.norm_apply_le _ k).trans (newton_kernel_norm_le hd _)

end IntermittentField
