module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge

/-!
# The radius of a shell band

AZ `sections/08-weighted.tex:158,169`. The radius uses the Lipschitz bound for the gradient
on the convex observation region.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem shellNbhd_convex (w : Window d) (a : ℝ) :
    Convex ℝ (w.nbhd a) := by
  let r := a * Real.sqrt d * (3 : ℝ) ^ w.scale
  let L : Vec d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := WithLp.linearEquiv 2 ℝ (Vec d) |>.symm
  have he : w.nbhd a = w.carrier + L ⁻¹' Metric.ball 0 r := by
    ext x
    constructor
    · rintro ⟨y, hy, hx⟩
      refine ⟨y, hy, x - y, ?_, add_sub_cancel _ _⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      exact hx
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hz
      exact ⟨y, hy, by simpa only [add_sub_cancel_left] using (show vecNorm z < r from hz)⟩
  rw [he]
  exact (isOpenBoundedConvexDomain_rotCube w.rot.2 w.centre w.scale).2.2.add
    ((convex_ball _ _).linear_preimage L)

private theorem shellHessian_apply_le (H : MatrixSecondDerivative d) (v : Vec d) :
    matrixDerivativeNorm (H v) ≤ matrixSecondDerivativeNorm H * vecNorm v := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
    exact (Provider.Stream.matrixDerivativeNorm_zero_le (d := d)).trans (mul_nonneg (matrixSecondDerivativeNorm_nonneg _) (vecNorm_nonneg _))
  have hp : 0 < vecNorm v := by
    exact norm_pos_iff.2 (fun h ↦ hv (WithLp.toLp_injective 2 h))
  have hs : vecNorm ((vecNorm v)⁻¹ • v) ≤ 1 := by
    rw [vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le)]
    change (vecNorm v)⁻¹ * vecNorm v ≤ 1
    rw [inv_mul_cancel₀ hp.ne']
  have hb := matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm H _ hs
  rw [map_smul, Provider.Stream.matrixDerivativeNorm_smul_of_nonneg (inv_nonneg.2 hp.le),
    inv_mul_le_iff₀ hp, mul_comm] at hb
  exact hb

private theorem shell_gradient_diff_le {S : Set (Vec d)} (hS : Convex ℝ S)
    {D : Vec d → MatrixDerivative d} {H : Vec d → MatrixSecondDerivative d}
    (hd : ∀ z, HasFDerivAt D (H z) z) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z ∈ S, matrixSecondDerivativeNorm (H z) ≤ B)
    {x y : Vec d} (hx : x ∈ S) (hy : y ∈ S) :
    matrixDerivativeNorm (D x - D y) ≤ B * vecNorm (x - y) := by
  refine (Provider.Stream.matrixDerivativeNorm_le_iff _ _).2
    ⟨mul_nonneg hB (vecNorm_nonneg _), fun u hu ↦ ?_⟩
  let L : Mat d →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
        map_add' := map_add _
        map_smul' := fun c A ↦ map_smul _ c A }
  let p (t : ℝ) := y + t • (x - y)
  let f (t : ℝ) := L (D (p t) u)
  let f' (t : ℝ) := L (H (p t) (x - y) u)
  have hdf (t : ℝ) : HasDerivAt f (f' t) t := by
    have hpath : HasDerivAt p (x - y) t := by
      simpa only [id_eq, one_smul, p] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    exact (L.comp (ContinuousLinearMap.apply ℝ (Mat d) u)).hasFDerivAt.comp_hasDerivAt t
      ((hd (p t)).comp_hasDerivAt t hpath)
  have hnorm (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖f' t‖ ≤ B * vecNorm (x - y) :=
    (matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ hu).trans
      ((shellHessian_apply_le (H (p t)) (x - y)).trans
        (mul_le_mul_of_nonneg_right (hb _ (hS.add_smul_sub_mem hy hx ⟨ht.1, ht.2.le⟩))
          (vecNorm_nonneg _)))
  have hb' := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ ↦ (hdf t).hasDerivWithinAt) hnorm
  simp only [f, p, one_smul, zero_smul, add_zero, add_sub_cancel, ← map_sub] at hb'
  exact hb'

/-- The two derivative coefficients after expressing the radii at the shell's scale. -/
private theorem shellRadius_coeff (γ : ℝ) {l k : ℤ} (hlk : l ≤ k) (p : ℕ) (hp : 1 ≤ p) :
    (3 : ℝ) ^ (-γ * (l : ℝ)) * (3 : ℝ) ^ ((p : ℤ) * l) ≤
      (3 : ℝ) ^ (-((1 - γ) * (k - (l : ℝ)))) *
        ((3 : ℝ) ^ (-(γ * k)) * (3 : ℝ) ^ ((p : ℤ) * k)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos,
    ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
  push_cast
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hpl : (0 : ℝ) ≤ ((p : ℝ) - 1) * ((k : ℝ) - l) :=
    mul_nonneg (sub_nonneg.2 (by exact_mod_cast hp)) (sub_nonneg.2 (by exact_mod_cast hlk))
  linarith only [hpl]

/-- **Lemma `l.wt.shells`(b)**: the shell band radius is bounded by the weighted shell sum. -/
theorem windowRadius_shellBand_le (γ : ℝ) (w : Window d) {l' : ℤ}
    (hl' : w.scale < l') (ω : ℤ → ShellField d) :
    w.radius γ (shellBand ω w.scale l') ≤ ENNReal.ofReal (windowShellSum γ l' w ω) := by
  let S := w.nbhd (rhoC d + 3)
  let F := Finset.Ioc w.scale l'
  let K := shellBand ω w.scale l'
  rcases shellBand_eq_sum ω hl'.le with ⟨_, hK⟩ | hK
  · let A (k : ℤ) := sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv (ω k) x)) '' S)
    let B (k : ℤ) := sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x)) '' S)
    have hA₀ (k) : 0 ≤ A k := Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ matrixDerivativeNorm_nonneg _
    have hB₀ (k) : 0 ≤ B k := Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ matrixSecondDerivativeNorm_nonneg _
    have hD (x : Vec d) : HasFDerivAt K (∑ k ∈ F, ShellField.deriv (ω k) x) x := by
      rw [show K = (fun x ↦ ∑ k ∈ F, ω k x) from funext hK]
      exact HasFDerivAt.fun_sum fun k _ ↦ (ω k).hasFDerivAt x
    have hH (x : Vec d) : HasFDerivAt (fderiv ℝ K)
        (∑ k ∈ F, ShellField.secondDeriv (ω k) x) x := by
      rw [funext fun x ↦ (hD x).fderiv]
      exact HasFDerivAt.fun_sum fun k _ ↦ (ω k).deriv_hasFDerivAt x
    have hA (x : Vec d) (hx : x ∈ S) : matrixDerivativeNorm (fderiv ℝ K x) ≤ ∑ k ∈ F, A k := by
      rw [(hD x).fderiv]
      exact (Finset.le_sum_of_subadditive matrixDerivativeNorm Provider.Stream.matrixDerivativeNorm_zero_le
        matrixDerivativeNorm_add_le F (fun k ↦ ShellField.deriv (ω k) x)).trans (Finset.sum_le_sum fun k _ ↦ le_csSup
        (bddAbove_image_nbhd (matrixDerivativeNorm_continuous.comp (ω k).deriv.continuous) w _)
        (Set.mem_image_of_mem _ hx))
    have hB (x y : Vec d) (hx : x ∈ S) (hy : y ∈ S) :
        matrixDerivativeNorm (fderiv ℝ K x - fderiv ℝ K y) / vecNorm (x - y) ≤ ∑ k ∈ F, B k := by
      have hBsum : 0 ≤ ∑ k ∈ F, B k := Finset.sum_nonneg fun _ _ ↦ hB₀ _
      by_cases he : vecNorm (x - y) = 0
      · rwa [he, div_zero]
      refine (div_le_iff₀ ((vecNorm_nonneg _).lt_of_ne' he)).2 ?_
      refine shell_gradient_diff_le (shellNbhd_convex w _) hH hBsum (fun z hz ↦ ?_) hx hy
      exact (Finset.le_sum_of_subadditive matrixSecondDerivativeNorm
        Provider.Stream.matrixSecondDerivativeNorm_zero_le matrixSecondDerivativeNorm_add_le F
          (fun k ↦ ShellField.secondDeriv (ω k) z)).trans
        (Finset.sum_le_sum fun k _ ↦ le_csSup (bddAbove_image_nbhd
          (matrixSecondDerivativeNorm_continuous.comp (ω k).secondDeriv.continuous) w _)
          (Set.mem_image_of_mem _ hz))
    let a : ℝ := (3 : ℝ) ^ (-γ * (w.scale : ℝ))
    let p : ℝ := (3 : ℝ) ^ w.scale
    let q : ℝ := (3 : ℝ) ^ (2 * w.scale)
    have ha : 0 ≤ a := Real.rpow_nonneg zero_le_three _
    have hp : 0 ≤ p := zpow_nonneg zero_le_three _
    have hq : 0 ≤ q := zpow_nonneg zero_le_three _
    calc
      _ ≤ ENNReal.ofReal a * (ENNReal.ofReal p * ENNReal.ofReal (∑ k ∈ F, A k) +
          ENNReal.ofReal q * ENNReal.ofReal (∑ k ∈ F, B k)) := by
        unfold Window.radius
        apply mul_le_mul_right
        exact add_le_add (mul_le_mul_right (iSup₂_le fun x hx ↦
          ENNReal.ofReal_le_ofReal (hA x hx)) (ENNReal.ofReal p))
          (mul_le_mul_right (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
            ENNReal.ofReal_le_ofReal (hB x y hx hy)) (ENNReal.ofReal q))
      _ = ENNReal.ofReal (a * (p * ∑ k ∈ F, A k) + a * (q * ∑ k ∈ F, B k)) := by
        rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add
          (mul_nonneg hp (Finset.sum_nonneg fun _ _ ↦ hA₀ _))
          (mul_nonneg hq (Finset.sum_nonneg fun _ _ ↦ hB₀ _)), ← ENNReal.ofReal_mul ha, mul_add]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        unfold windowShellSum
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkl := (Finset.mem_Ioc.1 hk).1.le
        simp only [windowShellSize, ← mul_assoc, mul_add]
        have h₁ := shellRadius_coeff γ hkl 1 le_rfl
        have h₂ := shellRadius_coeff γ hkl 2 (by decide)
        push_cast at h₁ h₂
        simp only [one_mul, ← mul_assoc] at h₁
        rw [← mul_assoc] at h₂
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ (hA₀ k))
          (mul_le_mul_of_nonneg_right h₂ (hB₀ k))
  · change w.radius γ K ≤ _
    rw [show K = (fun _ ↦ 0) from funext hK]
    have hn : matrixDerivativeNorm (0 : MatrixDerivative d) = 0 :=
      le_antisymm Provider.Stream.matrixDerivativeNorm_zero_le (matrixDerivativeNorm_nonneg _)
    simp [Window.radius, hn]

/-- In particular, every band up to the top is an admissible perturbation at radius `x_w`. -/
theorem shellBand_mem_windowPerturbations (γ : ℝ) (w : Window d) {l' top : ℤ}
    (hl' : w.scale < l') (htop : l' ≤ top) (ω : ℤ → ShellField d) :
    shellBand ω w.scale l' ∈ w.perturbations γ (windowShellSum γ top w ω) := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ matTranspose_shellBand ω w.scale l' x,
    (windowRadius_shellBand_le γ w hl' ω).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rcases shellBand_eq_sum ω hl'.le with ⟨_, h⟩ | h
    · rw [funext h]
      exact (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.Ioc w.scale l') ↦
        (ω k).hasFDerivAt x).differentiableAt
    · rw [funext h]
      exact differentiableAt_const _
  · unfold windowShellSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hk ↦ Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hk).1, (Finset.mem_Ioc.1 hk).2.trans htop⟩)
      (fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) (windowShellSize_nonneg _ k _ _))

end AnomalousScaling.Weighted
