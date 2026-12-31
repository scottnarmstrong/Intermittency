module

public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.radialHarmonic
public import MatrixChaos.Frozen.Defs.angularGenerator
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Angular.RadialHarmonic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Regularity of the radial extension of a spherical harmonic. -/

public section

open Matrix Set MvPolynomial
open scoped Topology BigOperators ContDiff

namespace MatrixChaos

variable {d : ℕ}

private theorem angular_euclidNorm_eq (y : Fin d → ℝ) :
    euclidNorm y = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ := by
  rw [euclidNorm, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change y i * y i = ‖y i‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, pow_two]

private theorem angular_euclidNorm_smul (c : ℝ) (y : Fin d → ℝ) :
    euclidNorm (c • y) = |c| * euclidNorm y := by
  simp only [angular_euclidNorm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private theorem angular_norm_le_euclidNorm (y : Fin d → ℝ) : ‖y‖ ≤ euclidNorm y := by
  rw [angular_euclidNorm_eq]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    PiLp.norm_apply_le (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) i

private theorem angular_contDiff_dotProduct_self :
    ContDiff ℝ ∞ (fun y : Fin d → ℝ => y ⬝ᵥ y) := by
  unfold dotProduct
  fun_prop

private theorem angular_continuous_euclidNorm : Continuous (euclidNorm (d := d)) :=
  Real.continuous_sqrt.comp angular_contDiff_dotProduct_self.continuous

private theorem angular_contDiff_eval (Q : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun y => eval y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const (c := a))
  | add Q R hQ hR => simpa only [map_add] using hQ.add hR
  | mul_X Q i hQ =>
    simpa only [map_mul, eval_X] using hQ.mul (contDiff_apply ℝ ℝ i)

private theorem angular_contDiffOn_radialHarmonic (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : IsSphericalHarmonic j h) :
    ContDiffOn ℝ ∞ (radialHarmonic p h) ({0}ᶜ : Set (Fin d → ℝ)) := by
  obtain ⟨Q, hQ, _, hh⟩ := hh
  have hp := angular_contDiff_dotProduct_self.contDiffOn.rpow_const_of_ne (p := (p - j) / 2)
    (s := ({0}ᶜ : Set (Fin d → ℝ))) (fun _ hy => mt dotProduct_self_eq_zero.mp hy)
  exact (hp.mul (angular_contDiff_eval Q).contDiffOn).congr fun _ hy =>
    Angular.radialHarmonic_eq_radiusPow_mul_eval p hQ hh hy

private theorem angular_isCompact_annulus {a b : ℝ} :
    IsCompact {y : Fin d → ℝ | a ≤ euclidNorm y ∧ euclidNorm y ≤ b} := by
  have hclosed : IsClosed {y : Fin d → ℝ | a ≤ euclidNorm y ∧ euclidNorm y ≤ b} :=
    (isClosed_le continuous_const angular_continuous_euclidNorm).inter
      (isClosed_le angular_continuous_euclidNorm continuous_const)
  refine (isCompact_closedBall (0 : Fin d → ℝ) b).of_isClosed_subset hclosed fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (angular_norm_le_euclidNorm y).trans hy.2

/-- The radial extension is homogeneous under positive scaling. -/
theorem radialHarmonic_smul (p : ℝ) (h : (Fin d → ℝ) → ℝ) {c : ℝ} (hc : 0 < c) (y : Fin d → ℝ) :
    radialHarmonic p h (c • y) = c ^ p * radialHarmonic p h y := by
  have hnorm : euclidNorm (c • y) = c * euclidNorm y := by
    rw [angular_euclidNorm_smul, abs_of_pos hc]
  have hr : 0 ≤ euclidNorm y := Real.sqrt_nonneg _
  have hdir : (c * euclidNorm y)⁻¹ • (c • y) = (euclidNorm y)⁻¹ • y := by
    by_cases hz : y = 0
    · simp [hz]
    · have hne : euclidNorm y ≠ 0 := ((norm_pos_iff.mpr hz).trans_le
        (angular_norm_le_euclidNorm y)).ne'
      rw [smul_smul]
      congr 1
      field_simp
  rw [radialHarmonic, radialHarmonic, hnorm, hdir, Real.mul_rpow hc.le hr, mul_assoc]

/-- A radial spherical harmonic is measurable on the whole coordinate space. -/
theorem measurable_radialHarmonic (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) :
    Measurable (radialHarmonic p h) :=
  (angular_contDiffOn_radialHarmonic p hh).continuousOn.measurable_of_countable_compl
    (by simpa only [compl_compl] using countable_singleton (0 : Fin d → ℝ))

/-- A radial spherical harmonic has uniform power growth away from the origin. -/
theorem exists_abs_radialHarmonic_le (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin d → ℝ, y ≠ 0 → |radialHarmonic p h y| ≤ C * euclidNorm y ^ p := by
  have hs : {y : Fin d → ℝ | (1 : ℝ) ≤ euclidNorm y ∧ euclidNorm y ≤ 1} ⊆ {0}ᶜ := by
    intro y hy
    rintro (rfl : y = 0)
    have h := hy.1
    norm_num [euclidNorm, dotProduct] at h
  obtain ⟨C, hC⟩ := angular_isCompact_annulus.exists_bound_of_continuousOn
    ((angular_contDiffOn_radialHarmonic p hh).continuousOn.mono hs)
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  let r := euclidNorm y
  have hr : 0 < r := (norm_pos_iff.mpr hy).trans_le (angular_norm_le_euclidNorm y)
  let u := r⁻¹ • y
  have hu : euclidNorm u = 1 := by
    change euclidNorm (r⁻¹ • y) = 1
    rw [angular_euclidNorm_smul, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hyu : r • u = y := by simp [u, smul_smul, hr.ne']
  have hb : |radialHarmonic p h u| ≤ max C 0 :=
    (hC u ⟨hu.ge, hu.le⟩).trans (le_max_left _ _)
  rw [← hyu, radialHarmonic_smul p h hr, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _),
    mul_comm, hyu]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hr.le _)

/-- The gradient vector `∇g(ξ)` in the coordinates of `Fin d → ℝ`. -/
@[expose] noncomputable def angularGrad (g : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : Fin d → ℝ :=
  fun i => fderiv ℝ g ξ (Pi.single i 1)

/-- The Hessian matrix `D²g(ξ)` in the coordinates of `Fin d → ℝ`. -/
@[expose] noncomputable def angularHessian (g : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k => fderiv ℝ (fderiv ℝ g) ξ (Pi.single i 1) (Pi.single k 1)

private theorem angular_linear_dotProduct (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    (fun i => L (Pi.single i 1)) ⬝ᵥ v = L v := by
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem angular_bilinear_mulVec
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i k => B (Pi.single i 1) (Pi.single k 1)) *ᵥ v) = B v v := by
  have hrow : (Matrix.of fun i k => B (Pi.single i 1) (Pi.single k 1)) *ᵥ v =
      fun i => B (Pi.single i 1) v :=
    funext fun _ => angular_linear_dotProduct _ _
  rw [hrow, dotProduct_comm]
  exact angular_linear_dotProduct ((ContinuousLinearMap.apply ℝ ℝ v).comp B) v

private theorem angular_segment_mem_annulus {ξ Δ : Fin d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1)
    (hΔ : euclidNorm Δ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 : ℝ) / 2 ≤ euclidNorm (ξ + t • Δ) ∧ euclidNorm (ξ + t • Δ) ≤ 3 / 2 := by
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ξ
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 Δ
  have hx : ‖x‖ = 1 := by
    dsimp only [x]
    rw [← angular_euclidNorm_eq, euclidNorm, hξ, Real.sqrt_one]
  have hv : ‖v‖ ≤ 1 / 2 := by
    dsimp only [v]
    rwa [← angular_euclidNorm_eq]
  have htΔ : ‖t • v‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
      _ ≤ 1 / 2 := by rwa [one_mul]
  have hlo := norm_sub_le (x + t • v) (t • v)
  have hhi := norm_add_le x (t • v)
  rw [add_sub_cancel_right, hx] at hlo
  rw [hx] at hhi
  simp only [angular_euclidNorm_eq, WithLp.toLp_add, WithLp.toLp_smul]
  change (1 : ℝ) / 2 ≤ ‖x + t • v‖ ∧ ‖x + t • v‖ ≤ 3 / 2
  exact ⟨by linarith only [hlo, htΔ], by linarith only [hhi, htΔ]⟩

private theorem angular_taylor_along_segment
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set (Fin d → ℝ)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y : Fin d → ℝ, (1 : ℝ) / 2 ≤ euclidNorm y ∧ euclidNorm y ≤ 3 / 2 →
      ‖iteratedFDeriv ℝ 3 g y‖ ≤ C)
    {ξ Δ : Fin d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1) (hΔ : euclidNorm Δ ≤ 1 / 2) :
    |g (ξ + Δ) - g ξ - angularGrad g ξ ⬝ᵥ Δ - Δ ⬝ᵥ (angularHessian g ξ *ᵥ Δ) / 2| ≤
      C * euclidNorm Δ ^ 3 := by
  let L : ℝ →L[ℝ] (Fin d → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight Δ
  let shift : (Fin d → ℝ) → (Fin d → ℝ) := fun z => ξ + z
  let U := shift ⁻¹' ({0}ᶜ : Set (Fin d → ℝ))
  let I := Icc (0 : ℝ) 1
  let f := (g ∘ shift) ∘ L
  have hshift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hshift.continuous
  have hsm : ContDiffOn ℝ ∞ (g ∘ shift) U :=
    hg.comp hshift.contDiffOn fun _ hz => hz
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hline := hsm.comp_continuousLinearMap L
  have hsub : I ⊆ L ⁻¹' U := by
    intro t ht
    change ξ + t • Δ ≠ 0
    intro hz
    have h := (angular_segment_mem_annulus hξ hΔ ht).1
    rw [hz] at h
    norm_num [euclidNorm, dotProduct] at h
  have hderiv (n : ℕ) {t : ℝ} (ht : t ∈ I) :
      iteratedDerivWithin n f I t = iteratedFDeriv ℝ n g (ξ + t • Δ) (fun _ => Δ) := by
    have hpre_t := hsub ht
    have hLt : L t ∈ U := hpre_t
    have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
    have hlineAt : ContDiffAt ℝ n f t :=
      (hline.of_le (WithTop.coe_le_coe.mpr le_top) t hpre_t).contDiffAt (hpre.mem_nhds hpre_t)
    have hshiftAt : ContDiffAt ℝ n (g ∘ shift) (L t) :=
      (hsm.of_le (WithTop.coe_le_coe.mpr le_top) (L t) hLt).contDiffAt (hU.mem_nhds hLt)
    rw [iteratedDerivWithin_eq_iteratedDeriv hI hlineAt ht, iteratedDeriv_eq_iteratedFDeriv,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hlineAt hpre_t,
      L.iteratedFDerivWithin_comp_right hsm hU.uniqueDiffOn hpre.uniqueDiffOn hpre_t (WithTop.coe_le_coe.mpr le_top),
      iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hshiftAt hLt,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ n (fun z => g (ξ + z)) (t • Δ) (fun _ => (1 : ℝ) • Δ) = _
    rw [iteratedFDeriv_comp_add_left]
    simp only [one_smul]
  have hthird (t : ℝ) (ht : t ∈ I) : ‖iteratedDerivWithin 3 f I t‖ ≤ C * euclidNorm Δ ^ 3 := by
    rw [hderiv 3 ht]
    refine ((iteratedFDeriv ℝ 3 g (ξ + t • Δ)).le_opNorm (fun _ => Δ)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hbound _ (angular_segment_mem_annulus hξ hΔ ht))
      (pow_le_pow_left₀ (norm_nonneg _) (angular_norm_le_euclidNorm Δ) _) (by positivity) hC
  have hrem := taylor_mean_remainder_bound (n := 2) (f := f) (C := C * euclidNorm Δ ^ 3)
    (show (0 : ℝ) ≤ 1 from zero_le_one) ((hline.of_le (WithTop.coe_le_coe.mpr le_top)).mono hsub)
    (right_mem_Icc.mpr zero_le_one) hthird
  have hzero : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have h₁ : iteratedDerivWithin 1 f I 0 = angularGrad g ξ ⬝ᵥ Δ := by
    rw [hderiv 1 hzero, zero_smul, add_zero, iteratedFDeriv_one_apply]
    exact (angular_linear_dotProduct _ _).symm
  have h₂ : iteratedDerivWithin 2 f I 0 = Δ ⬝ᵥ (angularHessian g ξ *ᵥ Δ) := by
    rw [hderiv 2 hzero, zero_smul, add_zero, iteratedFDeriv_two_apply]
    exact (angular_bilinear_mulVec _ _).symm
  have hf₀ : f 0 = g ξ := by
    change g (ξ + (0 : ℝ) • Δ) = _
    rw [zero_smul, add_zero]
  have hf₁ : f 1 = g (ξ + Δ) := by
    change g (ξ + (1 : ℝ) • Δ) = _
    rw [one_smul]
  change ‖f 1 - taylorWithinEval f 2 I 0 1‖ ≤ _ at hrem
  norm_num [taylorWithinEval_succ, ← Nat.succ_eq_add_one, hf₀, hf₁, h₁, h₂, Real.norm_eq_abs] at hrem
  have heq : g (ξ + Δ) - (g ξ + angularGrad g ξ ⬝ᵥ Δ +
      (1 / 2 : ℝ) * (Δ ⬝ᵥ (angularHessian g ξ *ᵥ Δ))) =
      g (ξ + Δ) - g ξ - angularGrad g ξ ⬝ᵥ Δ - Δ ⬝ᵥ (angularHessian g ξ *ᵥ Δ) / 2 := by
    ring
  rw [← heq]
  refine hrem.trans ?_
  have hnonneg : 0 ≤ C * euclidNorm Δ ^ 3 :=
    mul_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) _)
  linarith only [hnonneg]

/-- Second-order Taylor expansion with cubic remainder and bounds on `∇g`, `D²g`, uniformly at unit points. -/
theorem exists_taylor_radialHarmonic (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Fin d → ℝ, ξ ⬝ᵥ ξ = 1 →
      euclidNorm (angularGrad (radialHarmonic p h) ξ) ≤ C ∧ frobNorm (angularHessian (radialHarmonic p h) ξ) ≤ C ∧
      ∀ Δ : Fin d → ℝ, euclidNorm Δ ≤ 1 / 2 →
        |radialHarmonic p h (ξ + Δ) - radialHarmonic p h ξ - angularGrad (radialHarmonic p h) ξ ⬝ᵥ Δ -
          Δ ⬝ᵥ (angularHessian (radialHarmonic p h) ξ *ᵥ Δ) / 2| ≤ C * euclidNorm Δ ^ 3 := by
  let g := radialHarmonic p h
  let U : Set (Fin d → ℝ) := {0}ᶜ
  let K := {y : Fin d → ℝ | (1 : ℝ) / 2 ≤ euclidNorm y ∧ euclidNorm y ≤ 3 / 2}
  have hg : ContDiffOn ℝ ∞ g U := angular_contDiffOn_radialHarmonic p hh
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hK : IsCompact K := angular_isCompact_annulus
  have hKU : K ⊆ U := by
    intro y hy
    rintro (rfl : y = 0)
    have h := hy.1
    norm_num [euclidNorm, dotProduct] at h
  have hD₁ := hg.fderiv_of_isOpen hU (show (1 : WithTop ℕ∞) + 1 ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hD₂ := hD₁.continuousOn_fderiv_of_isOpen hU le_rfl
  have hgrad : ContinuousOn (angularGrad g) U := continuousOn_pi.2 fun i =>
    hD₁.continuousOn.clm_apply continuousOn_const
  have hhess : ContinuousOn (angularHessian g) U := by
    change ContinuousOn (fun y i k => fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single k 1)) U
    exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun k =>
      (hD₂.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hfrob : Continuous (frobNorm (d := d)) := by
    simpa only [Real.rpow_one] using (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one)
  have hD₃ : ContinuousOn (iteratedFDeriv ℝ 3 g) U :=
    (hg.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr fun y hy =>
      (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((hg.of_le (WithTop.coe_le_coe.mpr le_top) y hy).contDiffAt (hU.mem_nhds hy)) hy).symm
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((angular_continuous_euclidNorm.comp_continuousOn hgrad).mono hKU)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((hfrob.comp_continuousOn hhess).mono hKU)
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (hD₃.mono hKU)
  let C := max (max C₁ C₂) (max C₃ 0)
  have hC : 0 ≤ C := (le_max_right C₃ 0).trans (le_max_right _ _)
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  have hξK : ξ ∈ K := by
    change (1 : ℝ) / 2 ≤ euclidNorm ξ ∧ euclidNorm ξ ≤ 3 / 2
    rw [euclidNorm, hξ, Real.sqrt_one]
    norm_num
  refine ⟨?_, ?_, fun Δ hΔ => angular_taylor_along_segment hg hC ?_ hξ hΔ⟩
  · exact (le_abs_self _).trans ((hC₁ ξ hξK).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (le_abs_self _).trans ((hC₂ ξ hξK).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact fun y hy => (hC₃ y hy).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- `𝓛` through the Hessian matrix (no differentiability needed: both sides are the same contractions). -/
theorem angularGenerator_eq_angularHessian (g : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) :
    angularGenerator g ξ = (((d : ℝ) + 1) * (ξ ⬝ᵥ ξ) * (angularHessian g ξ).trace -
      2 * (ξ ⬝ᵥ (angularHessian g ξ *ᵥ ξ))) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)) := by
  unfold angularGenerator angularHessian
  rw [angular_bilinear_mulVec]
  rfl

end MatrixChaos
