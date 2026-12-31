module

public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Root.Defs.Shell
public import Algsuperdiff.Frozen.Section24.MatrixSecondDerivativeNorm
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.LocalStability.Pairings.Regularity
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.Defs.Skew
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# Size and variation of the fresh drift on the child

The shell estimates bound the drift and its change between two points, with the
scale and decay of AZ `sections/12-local-stability.tex:376`.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open DivergenceFormProcess.Decay
open AnomalousScaling.TwoLevel
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem far_drift_derivative_apply {K : Vec d → Mat d} (hK : ContDiff ℝ 2 K)
    (x : Vec d) (i j k : Fin d) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ K w i j) y (basisVec i)) x (basisVec k) =
      (fderiv ℝ (fderiv ℝ K) x) (basisVec k) (basisVec i) i j := by
  let P : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hD (y : Vec d) :
      fderiv ℝ (fun w ↦ K w i j) y = P.comp (fderiv ℝ K y) :=
    (P.hasFDerivAt.comp y ((hK.differentiable two_ne_zero y).hasFDerivAt)).fderiv
  let T : (Vec d →L[ℝ] Mat d) →L[ℝ] ℝ :=
    P.comp (ContinuousLinearMap.apply ℝ (Mat d) (basisVec i))
  have he : (fun y ↦ fderiv ℝ (fun w ↦ K w i j) y (basisVec i)) =
      fun y ↦ T (fderiv ℝ K y) := funext fun y ↦ by rw [hD]; rfl
  have hh : fderiv ℝ (T ∘ fderiv ℝ K) x = T.comp (fderiv ℝ (fderiv ℝ K) x) :=
    (T.hasFDerivAt.comp x
      ((((hK.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x).hasFDerivAt)).fderiv
  calc
    _ = fderiv ℝ (T ∘ fderiv ℝ K) x (basisVec k) := congrArg (fun g ↦ fderiv ℝ g x (basisVec k)) he
    _ = _ := congrArg (fun L : Vec d →L[ℝ] ℝ ↦ L (basisVec k)) hh

theorem far_drift_lipschitz {K : Vec d → Mat d} (hK : ContDiff ℝ 2 K)
    {S : Set (Vec d)} (hS : Convex ℝ S) {B : ℝ} (hB : 0 ≤ B)
    (hess : ∀ x ∈ S, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x) ≤ B)
    {x y : Vec d} (hx : x ∈ S) (hy : y ∈ S) :
    vecNorm (skewFieldDiv K x - skewFieldDiv K y) ≤ (d : ℝ) ^ 3 * B * vecNorm (x - y) := by
  have hentry (i j : Fin d) : ContDiff ℝ 2 fun w ↦ K w i j :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp hK
  have hdiff (j : Fin d) (w : Vec d) :
      DifferentiableAt ℝ (fun v ↦ skewFieldDiv K v j) w :=
    (contDiff_skewFieldDiv_apply hentry j).differentiable
      one_ne_zero w
  have hgrad (j : Fin d) (w : Vec d) (hw : w ∈ S) :
      ‖fderiv ℝ (fun v ↦ skewFieldDiv K v j) w‖ ≤ (d : ℝ) ^ 2 * B := by
    refine (norm_le_sum_basisVec_apply _).trans ?_
    have hterm (k : Fin d) :
        ‖(fderiv ℝ (fun v ↦ skewFieldDiv K v j) w) (basisVec k)‖ ≤ d * B := by
      change ‖(fderiv ℝ (fun v ↦ ∑ i, fderiv ℝ (fun r ↦ K r i j) v (basisVec i)) w)
        (basisVec k)‖ ≤ _
      have hdi (i : Fin d) : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun r ↦ K r i j) v (basisVec i)) w :=
        (((hentry i j).fderiv_right (m := 1) le_rfl).differentiable
          one_ne_zero w).clm_apply (differentiableAt_const _)
      rw [fderiv_fun_sum (fun i _ ↦ hdi i), sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin d ↦ (B : ℝ))
        fun i _ ↦ ?_).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [far_drift_derivative_apply hK, Real.norm_eq_abs]
      exact (abs_entry_apply_apply_le_matrixSecondDerivativeNorm _ k i i j).trans (hess w hw)
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsup : ‖skewFieldDiv K x - skewFieldDiv K y‖ ≤ (d : ℝ) ^ 2 * B * ‖x - y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hdiff j w) (fun w hw ↦ hgrad j w hw) hS hy hx
  calc
    _ ≤ d * ‖skewFieldDiv K x - skewFieldDiv K y‖ :=
      (show vecNorm (skewFieldDiv K x - skewFieldDiv K y) =
        euclideanNorm (skewFieldDiv K x - skewFieldDiv K y) by
          rw [euclideanNorm_eq_norm_ofVec]; rfl).le.trans (euclideanNorm_le_dimension_mul_norm _)
    _ ≤ d * ((d : ℝ) ^ 2 * B * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg _)
    _ ≤ d * ((d : ℝ) ^ 2 * B * vecNorm (x - y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_vec_le_vecNorm _) (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The two bounds on the fresh drift with cutoff (L) and testing scale (l) in
AZ `12:376`. The bound on variations uses the Euclidean distance. -/
theorem exists_loc_far_drift_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (l L m : ℤ), l ≤ L → L ≤ m → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ S : Set (Vec d), Bornology.IsBounded S → Convex ℝ S →
      let F := shellSum γ (fun k ↦ (Root.shellSize γ k S (ω k)).toReal) L m
      let f := bandForcing ω m L
      let R := C * Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) * F
      (∀ x ∈ S, (sigmaBar M l)⁻¹ * (3 : ℝ) ^ l * vecNorm (f x) ≤ R) ∧
      (∀ x ∈ S, ∀ y ∈ S, (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (2 * l) * vecNorm (f x - f y) ≤
        R * vecNorm (x - y)) := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, hfirst⟩ := exists_pairings_bandForcing_le d hc
  obtain ⟨_, γ₂, _, hγ₂, hroot⟩ := Root.sigmaBar_root_bounds d hc
  set C₂ : ℝ := (d : ℝ) ^ 3 * (2 * (Real.sqrt cstar)⁻¹) with hC₂
  have hC₂₀ : 0 ≤ C₂ := by positivity
  refine ⟨9 * C₁ + C₂, min γ₁ γ₂, by positivity, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ l L m hl hm ω hω S hSb hS F f R
  let E := Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) * F
  have hF : 0 ≤ F := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hR : R = (9 * C₁ + C₂) * E := by dsimp [R, E]; ring
  constructor
  · intro x hx
    have hh := hfirst γ M hM (hγ.trans (min_le_left _ _)) (l - 2) l L m (by omega)
      hl hm ω hω S hSb x hx
    have he : (3 : ℝ) ^ l = 9 * (3 : ℝ) ^ (l - 2) := by
      rw [zpow_sub₀ three_ne_zero]
      ring_nf
    rw [sub_add_cancel] at hh
    rw [hR, he]
    calc
      _ = 9 * ((sigmaBar M l)⁻¹ * (3 : ℝ) ^ (l - 2) * vecNorm (f x)) := by ring
      _ ≤ 9 * (C₁ * E) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg hC₂₀ hE]
  · intro x hx y hy
    let s := Finset.Ioc L m
    let K : Vec d → Mat d := fun v ↦ ∑ k ∈ s, ω k v
    have hK : shellBand ω L m = K := by
      rcases shellBand_eq_sum ω hm with ⟨-, h⟩ | h
      · exact funext h
      · exact funext fun v ↦
          (eq_sub_of_add_eq' (coeffField_eq_add_shellBand 0 ω L m v).symm).trans
            (coeffField_sub_coeffField hω hm)
    have hK₂ : ContDiff ℝ 2 K := ContDiff.sum fun k _ ↦ (ω k).contDiff_two
    let D : ℝ := ∑ k ∈ s, (3 : ℝ) ^ (-(2 * k)) *
      ((3 : ℝ) ^ (γ * (k : ℝ)) * (Root.shellSize γ k S (ω k)).toReal)
    have hD : 0 ≤ D := Finset.sum_nonneg fun k _ ↦ by positivity
    have hess (w : Vec d) (hw : w ∈ S) :
        matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) w) ≤ D :=
      ((locEst_isSkewW2Infty_sum ω s hS hSb).2 w).2.trans
        (Finset.sum_le_sum fun k _ ↦ (locEst_shell_bounds γ k (ω k) hSb hw).2.2)
    have hdiff : vecNorm (f x - f y) ≤ (d : ℝ) ^ 3 * D * vecNorm (x - y) := by
      dsimp [f, bandForcing]
      rw [hK]
      exact far_drift_lipschitz hK₂ hS hD hess hx hy
    have hσ0 : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
    set A := 2 * (Real.sqrt cstar)⁻¹
    have hroot' := (hroot M hM.2.1 (hM.1 ▸ hγ.trans (min_le_right _ _)) l l le_rfl).1
    rw [hM.1] at hroot'
    change (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤ A * Real.sqrt γ at hroot'
    have hsum : (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (2 * l) * D ≤ A * E := by
      dsimp [D, E, F, shellSum, s]
      rw [Finset.mul_sum, ← mul_assoc A, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hlk : (l : ℝ) ≤ k := by exact_mod_cast hl.trans (Finset.mem_Ioc.1 hk).1.le
      have hsplit : (3 : ℝ) ^ (2 * l) * ((3 : ℝ) ^ (-(2 * k)) * (3 : ℝ) ^ (γ * (k : ℝ))) =
          (3 : ℝ) ^ (γ * (l : ℝ)) * (3 : ℝ) ^ (-(2 - γ) * ((k : ℝ) - l)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos,
          ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
        congr 1
        push_cast
        ring
      have hdecay : (3 : ℝ) ^ (-(2 - γ) * ((k : ℝ) - l)) ≤
          (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) * (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - L)) := by
        rw [← Real.rpow_add three_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlk])
      rw [← mul_assoc ((3 : ℝ) ^ (-(2 * k))), mul_assoc (sigmaBar M l)⁻¹,
        ← mul_assoc ((3 : ℝ) ^ (2 * l)), hsplit, ← mul_assoc, ← mul_assoc]
      have h := mul_le_mul hroot' hdecay (Real.rpow_nonneg zero_le_three _) (by positivity)
      convert mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg using 1; ring
    rw [hR]
    have hn : 0 ≤ vecNorm (x - y) := Homogenization.Book.Ch02.vecNorm_nonneg _
    calc
      _ ≤ (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (2 * l) *
          ((d : ℝ) ^ 3 * D * vecNorm (x - y)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (d : ℝ) ^ 3 * ((sigmaBar M l)⁻¹ * (3 : ℝ) ^ (2 * l) * D) * vecNorm (x - y) := by ring
      _ ≤ (d : ℝ) ^ 3 * (A * E) * vecNorm (x - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hn
      _ ≤ _ := by
        rw [hC₂]
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hC₁) hE) hn]

end AnomalousScaling.LocalStability
