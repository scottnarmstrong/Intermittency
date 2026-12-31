module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import Algsuperdiff.Section3.Cutoff.Limit
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
import AnomalousScaling.LocalStability.Est.Diffusivity
import AnomalousScaling.LocalStability.Est.Field
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.LocalStability.Reg.Interior
import AnomalousScaling.Root.Defs.Sigma
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-!
# The adjoint solutions on the Whitney cubes

Step 1 of AZ Lemma `l.loc.pairings` (`sections/12-local-stability.tex:276-284`).

* `exists_pairings_adjoint_regularity`: on `9Q` the fields `ãᵗ_L`, `ãᵗ_m` have the form of Lemma
  `l.loc.reg` with `B ≤ C E_Q`, so a solution on the fivefold dilate of a cube inside `9Q` has a
  bounded Hölder-`1/2` gradient on the threefold dilate.
* `exists_pairings_bandForcing_le`:
  `σ_Q⁻¹ 3^l |f_{m,L}| ≤ C √γ 3^{-(1-γ)(L-L')} F`.
-/

public section

open MeasureTheory Homogenization Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open DivergenceFormProcess.Decay (skewFieldDiv)
open DivergenceFormProcess.Form (IsScalarForcedWeakSolution)
open AnomalousScaling.LocalStability.Whitney AnomalousScaling.TwoLevel
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
  (matrixDerivativeNorm_le_sq_mul_norm abs_entry_apply_le_matrixDerivativeNorm)
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- The bounds of Lemma `l.loc.reg` in pointwise form on the threefold dilate. -/
private theorem pairings_pointwise_of_holder {V : Set (Vec d)} (hV : IsOpen V)
    {g : Vec d → Vec d} (hg : ContinuousOn g V) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (h : eLpNorm (fun x ↦ vecNorm (g x)) ⊤ (volume.restrict V) +
      ENNReal.ofReal (Real.sqrt r) * holderHalfSup V g ≤ ENNReal.ofReal R) :
    (∀ x ∈ V, vecNorm (g x) ≤ R) ∧
      ∀ x ∈ V, ∀ y ∈ V, vecNorm (g x - g y) ≤ R / Real.sqrt r * vecNorm (x - y) ^ (1 / 2 : ℝ) := by
  have hcont : ContinuousOn (fun x ↦ vecNorm (g x)) V := by
    unfold Homogenization.Book.Ch02.vecNorm
    exact ((PiLp.continuous_toLp 2 _).comp_continuousOn hg).norm
  constructor
  · intro x hx
    by_contra hlt
    rw [not_le] at hlt
    have hopen : IsOpen (V ∩ (fun x ↦ vecNorm (g x)) ⁻¹' Set.Ioi R) :=
      hcont.isOpen_inter_preimage hV isOpen_Ioi
    have hae : ∀ᵐ y ∂volume.restrict V, vecNorm (g y) ≤ R := by
      have h1 := (self_le_add_right _ _).trans h
      rw [eLpNorm_exponent_top (hcont.aestronglyMeasurable hV.measurableSet)] at h1
      filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ vecNorm (g x)) (volume.restrict V)]
        with y hy
      have h2 := hy.trans h1
      rw [Real.enorm_of_nonneg (vecNorm_nonneg _), ENNReal.ofReal_le_ofReal_iff hR] at h2
      exact h2
    have hnull : volume (V ∩ (fun x ↦ vecNorm (g x)) ⁻¹' Set.Ioi R) = 0 := by
      rw [ae_restrict_iff' hV.measurableSet] at hae
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae)
      exact fun hc ↦ not_le.2 hy.2 (hc hy.1)
    have hempty := hopen.eq_empty_of_measure_zero hnull
    exact Set.eq_empty_iff_forall_notMem.1 hempty x ⟨hx, hlt⟩
  · intro x hx y hy
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
    rcases eq_or_ne x y with rfl | hxy
    · simp [Homogenization.Book.Ch02.vecNorm]
    have hpos : 0 < vecNorm (x - y) := by
      unfold Homogenization.Book.Ch02.vecNorm
      refine norm_pos_iff.2 fun h0 ↦ sub_ne_zero.2 hxy ?_
      simpa using congrArg WithLp.ofLp h0
    have h1 : ENNReal.ofReal (vecNorm (g x - g y) / vecNorm (x - y) ^ (1 / 2 : ℝ)) ≤
        holderHalfSup V g := le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
    have h2 := (mul_le_mul_right h1 (ENNReal.ofReal (Real.sqrt r))).trans
      ((self_le_add_left _ _).trans h)
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff hR] at h2
    have hp := Real.rpow_pos_of_pos hpos (1 / 2 : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hsr]
    rw [← mul_div_assoc, div_le_iff₀ hp] at h2
    linarith only [h2]

/-- **Step 1** (`12:276-282`): for `L ≤ k ≤ m`, a solution `u` of `-∇·ã_kᵗ∇u = f` on
`B = y + □` of side `5·3^t` inside `9Q`, `t ≤ l_Q`, has a representative of its gradient with
`‖∇u‖ ≤ R` and `[∇u]_{C^{0,1/2}} ≤ R 3^{-t/2}` on the cube of side `3·3^t`, where
`R = C (1+E_Q)^{(d+1)/2} (‖∇u‖_{L̲²(B)} + 3^t σ_Q⁻¹ ‖f‖_∞)`. -/
theorem exists_pairings_adjoint_regularity (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (W' : Set (Vec d)) (L' L m : ℤ), L' < L → ∀ Q ∈ whitneyCubes W' L',
      ∀ k : ℤ, L ≤ k → k ≤ m → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ (y : Vec d) (t : ℤ), t ≤ Q.scale →
        ball y (5 * (3 : ℝ) ^ t / 2) ⊆ cube (cubeCenter Q) (Q.scale + 2) →
      ∀ (u : H1Function (ball y (5 * (3 : ℝ) ^ t / 2))) (f : Vec d → ℝ),
        MemScalarLInfOn (ball y (5 * (3 : ℝ) ^ t / 2)) f →
        IsScalarForcedWeakSolution
          (fun x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L k ω x))
          (ball y (5 * (3 : ℝ) ^ t / 2)) f u →
      let E := patchSmoothSize γ (fun j ↦
        (Root.shellSize γ j (cube (cubeCenter Q) (Q.scale + 3)) (ω j)).toReal) Q.scale m
      let R := C * (1 + E) ^ (((d : ℝ) + 1) / 2) *
        (vectorNormalizedL2On (ball y (5 * (3 : ℝ) ^ t / 2)) u.grad +
          (3 : ℝ) ^ t * ((sigmaBar M (Q.scale + 2))⁻¹ *
            scalarLInfSizeOn (ball y (5 * (3 : ℝ) ^ t / 2)) f))
      ∃ g : Vec d → Vec d,
        g =ᵐ[volume.restrict (ball y (5 * (3 : ℝ) ^ t / 2))] u.grad ∧
        (∀ x ∈ ball y (3 * (3 : ℝ) ^ t / 2), vecNorm (g x) ≤ R) ∧
        ∀ x ∈ ball y (3 * (3 : ℝ) ^ t / 2), ∀ z ∈ ball y (3 * (3 : ℝ) ^ t / 2),
          vecNorm (g x - g z) ≤ R / Real.sqrt ((3 : ℝ) ^ t) * vecNorm (x - z) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cr, hCr, hreg⟩ := Reg.l_loc_reg d
  obtain ⟨CΨ, γΨ, hCΨ, hγΨ, hΨ⟩ := exists_patchPsi_bounds d hc
  obtain ⟨Ci, γi, hCi, hγi, hint⟩ := exists_interpDiffusivity_patch_bounds d hc
  set CB : ℝ := d * Ci + (d : ℝ) ^ 2 * (Ci + CΨ) with hCB
  have hCB0 : 0 ≤ CB := by positivity
  refine ⟨Cr * (1 + CB) ^ (((d : ℝ) + 1) / 2), min γΨ γi, by positivity, lt_min hγΨ hγi, ?_⟩
  intro γ M hM hγ W' L' L m hL Q hQ k hLk hkm ω hω y t ht hsub
  obtain ⟨hΨb, hΨlip⟩ := hΨ γ M hM (hγ.trans (min_le_left _ _)) W' L' L m hL Q hQ k hLk hkm ω hω
  obtain ⟨hib, hilip⟩ := hint γ M hM (hγ.trans (min_le_right _ _)) W' L' Q hQ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  set l := Q.scale with hl
  set U := cube (cubeCenter Q) (l + 2) with hU
  set σ := sigmaBar M (l + 2) with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M (l + 2)).2
  set W := ball y (5 * (3 : ℝ) ^ t / 2) with hW
  intro u f hf hu E R
  have hEnn : 0 ≤ E := add_nonneg (mul_nonneg hγ0.le (sq_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
  have hlogE : γ * |Real.log γ| ^ 2 ≤ E := le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
  set τ : Vec d → ℝ := fun x ↦ interpDiffusivity (sigmaBar M) (localScale W' L' x) with hτ
  set a : CoeffField d := patchCoeffFine M.nu (sigmaBar M) W' L' L k ω with ha
  set α : Vec d → ℝ := fun x ↦ σ⁻¹ * τ x with hα
  set K : Vec d → Mat d := fun x ↦ σ⁻¹ • (τ x • (1 : Mat d) - a x) with hK
  -- on `9Q` the field is `τ I` plus a skew matrix
  have hskew : ∀ x ∈ U, matTranspose (a x - τ x • (1 : Mat d)) = -(a x - τ x • (1 : Mat d)) := by
    intro x hx
    have hxp := ((locEst_localScale hQ).1 x hx).1
    have hS : a x - τ x • (1 : Mat d) =
        (∑ j ∈ Finset.Ioc ⌊localScale W' L' x⌋ L, patchWeight j (localScale W' L' x) • ω j x) +
          shellBand ω L k x := by
      rw [ha, patchCoeffFine, coeffField_eq_add_shellBand M.nu ω L k x, add_sub_cancel_left,
        patchCoeff, ite_eq_left ⟨hω, hxp⟩, hτ]
      abel
    rw [hS]
    have hsum : matTranspose (∑ j ∈ Finset.Ioc ⌊localScale W' L' x⌋ L,
          patchWeight j (localScale W' L' x) • ω j x) =
        -∑ j ∈ Finset.Ioc ⌊localScale W' L' x⌋ L,
          patchWeight j (localScale W' L' x) • ω j x := by
      funext p q
      change (∑ j ∈ Finset.Ioc ⌊localScale W' L' x⌋ L,
          patchWeight j (localScale W' L' x) • ω j x) q p =
        -(∑ j ∈ Finset.Ioc ⌊localScale W' L' x⌋ L,
          patchWeight j (localScale W' L' x) • ω j x) p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(ω j).skew_entry x q p, smul_neg]
    change Matrix.transpose (_ + _) = _
    rw [Matrix.transpose_add, show Matrix.transpose (∑ j ∈ Finset.Ioc ⌊localScale W' L' x⌋ L,
      patchWeight j (localScale W' L' x) • ω j x) = _ from hsum,
      show Matrix.transpose (shellBand ω L k x) = _ from matTranspose_shellBand ω L k x, neg_add]
  have htr : ∀ x ∈ U, matTranspose (a x) = τ x • (1 : Mat d) - (a x - τ x • (1 : Mat d)) := by
    intro x hx
    have h : Matrix.transpose (a x - τ x • (1 : Mat d)) = -(a x - τ x • (1 : Mat d)) := hskew x hx
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      sub_eq_iff_eq_add] at h
    change Matrix.transpose (a x) = _
    rw [h]
    abel
  have hKeq : ∀ x, K x = σ⁻¹ • -(a x - τ x • (1 : Mat d)) := fun x ↦ by
    rw [neg_sub]
  have hrep : ∀ x ∈ W, matTranspose (a x) = σ • (α x • (1 : Mat d) + K x) := by
    intro x hx
    rw [htr x (hsub hx), hKeq, hα]
    simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hσ.ne', mul_inv_cancel₀ hσ.ne', one_smul]
    rw [← sub_eq_add_neg]
  have hαI : ∀ x ∈ W, α x ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hib x (hsub hx)).2
    change σ / 2 ≤ τ x at h1
    change τ x ≤ 2 * σ at h2
    change σ⁻¹ * τ x ∈ Set.Icc (1 / 2 : ℝ) 2
    rw [inv_mul_eq_div]
    exact ⟨by rw [le_div_iff₀ hσ]; linarith only [h1], by rw [div_le_iff₀ hσ]; linarith only [h2]⟩
  have hKskew : ∀ x ∈ W, matTranspose (K x) = -K x := by
    intro x hx
    have h : Matrix.transpose (a x - τ x • (1 : Mat d)) = -(a x - τ x • (1 : Mat d)) :=
      hskew x (hsub hx)
    rw [hKeq]
    change Matrix.transpose _ = _
    rw [Matrix.transpose_smul, Matrix.transpose_neg, h, ← smul_neg]
  -- the Lipschitz constants
  have h3l : (0 : ℝ) < (3 : ℝ) ^ (-l) := zpow_pos three_pos _
  set A : ℝ := Ci * E * (3 : ℝ) ^ (-l) with hA
  set N : ℝ := (Ci + CΨ) * E * (3 : ℝ) ^ (-l) with hN
  have hA0 : 0 ≤ A := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hτlip : ∀ x ∈ W, ∀ z ∈ W, |τ x - τ z| ≤ σ * A * dist x z := by
    intro x hx z hz
    have h := hilip.dist_le_mul x (hsub hx) z (hsub hz)
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have h1 : Ci * (γ * |Real.log γ| ^ 2) ≤ Ci * E := mul_le_mul_of_nonneg_left hlogE hCi
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hσ.le h3l.le)
    rw [hA]
    linear_combination h2
  have hαlip : LipschitzOnWith A.toNNReal α W := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx z hz ↦ ?_
    rw [Real.coe_toNNReal _ hA0, Real.dist_eq, hα]
    simp only
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hσ), inv_mul_le_iff₀ hσ, ← mul_assoc]
    exact hτlip x hx z hz
  have hKlip : LipschitzOnWith N.toNNReal K W := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx z hz ↦ ?_
    rw [Real.coe_toNNReal _ hN0, dist_eq_norm, hK]
    simp only
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), inv_mul_le_iff₀ hσ,
      ← mul_assoc]
    have hΨ' : ‖a z - a x‖ ≤ CΨ * σ * E * (3 : ℝ) ^ (-l) * dist x z := by
      have h := hΨlip.dist_le_mul x (hsub hx) z (hsub hz)
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm] at h
      refine le_of_eq_of_le (congrArg _ ?_) h
      simp only [patchPsi, ← ha]
      abel
    have h1 : ‖(τ x - τ z) • (1 : Mat d)‖ ≤ σ * A * dist x z := by
      rw [norm_smul, Real.norm_eq_abs]
      have hone : ‖(1 : Mat d)‖ ≤ 1 := by
        refine (Matrix.norm_le_iff zero_le_one).2 fun p q ↦ ?_
        rw [Matrix.one_apply]
        split_ifs <;> simp
      exact (mul_le_of_le_one_right (abs_nonneg _) hone).trans (hτlip x hx z hz)
    have hsplit : τ x • (1 : Mat d) - a x - (τ z • (1 : Mat d) - a z) =
        (τ x - τ z) • (1 : Mat d) + (a z - a x) := by
      rw [sub_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add h1 hΨ').trans_eq ?_)
    rw [hA, hN]
    ring
  have hball : ∀ x ∈ W, W ∈ nhds x := fun x hx ↦ isOpen_ball.mem_nhds hx
  -- the contrast `B ≤ C E`
  have hb : ∀ i : Fin d, ‖basisVec i‖ = (1 : ℝ) := fun i ↦ by simp [basisVec, Pi.norm_single]
  have hα' : (essSup (fun x ↦ ENNReal.ofReal (Homogenization.euclideanNorm
      (fun i ↦ fderiv ℝ α x (basisVec i)))) (volume.restrict W)).toReal ≤ d * A := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (essSup_le_of_ae_le _ ?_)
    filter_upwards [self_mem_ae_restrict (μ := volume) (isOpen_ball.measurableSet :
      MeasurableSet W)] with x hx
    refine ENNReal.ofReal_le_ofReal ((euclideanNorm_le_dimension_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)))
    refine (pi_norm_le_iff_of_nonneg hA0).2 fun i ↦ ?_
    refine ((fderiv ℝ α x).le_opNorm _).trans ?_
    rw [hb, mul_one]
    have h := norm_fderiv_le_of_lipschitzOn ℝ (hball x hx) hαlip
    rwa [Real.coe_toNNReal _ hA0] at h
  have hK' : (essSup (fun x ↦ ENNReal.ofReal
      (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K x)))
      (volume.restrict W)).toReal ≤ (d : ℝ) ^ 2 * N := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (essSup_le_of_ae_le _ ?_)
    filter_upwards [self_mem_ae_restrict (μ := volume) (isOpen_ball.measurableSet :
      MeasurableSet W)] with x hx
    refine ENNReal.ofReal_le_ofReal
      ((matrixDerivativeNorm_le_sq_mul_norm
        _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
    have h := norm_fderiv_le_of_lipschitzOn ℝ (hball x hx) hKlip
    rwa [Real.coe_toNNReal _ hN0] at h
  -- Lemma `l.loc.reg`
  have hf2 : MemScalarL2 W f := by
    have : IsFiniteMeasure (volume.restrict W) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact MemLp.mono_exponent hf le_top
  obtain ⟨g, hg, hae, hbound⟩ := hreg y t σ hσ (fun x ↦ matTranspose (a x)) α K hrep hαI hKskew
    ⟨_, hαlip⟩ ⟨_, hKlip⟩ u f hf hu
  set B := (3 : ℝ) ^ t * ((essSup (fun x ↦ ENNReal.ofReal (Homogenization.euclideanNorm
      (fun i ↦ fderiv ℝ α x (basisVec i)))) (volume.restrict W)).toReal +
    (essSup (fun x ↦ ENNReal.ofReal
      (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K x)))
      (volume.restrict W)).toReal) with hB
  have hB0 : 0 ≤ B := mul_nonneg (zpow_nonneg zero_le_three _)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hBE : B ≤ CB * E := by
    have h3 : (3 : ℝ) ^ t * (3 : ℝ) ^ (-l) ≤ 1 := by
      rw [← zpow_add₀ (three_ne_zero' ℝ)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    refine (mul_le_mul_of_nonneg_left (add_le_add hα' hK')
      (zpow_nonneg zero_le_three _)).trans ?_
    have heq : (3 : ℝ) ^ t * (d * A + (d : ℝ) ^ 2 * N) =
        (3 : ℝ) ^ t * (3 : ℝ) ^ (-l) * (CB * E) := by
      rw [hA, hN, hCB]
      ring
    rw [heq]
    exact mul_le_of_le_one_left (mul_nonneg hCB0 hEnn) h3
  set S := vectorNormalizedL2On W u.grad + (3 : ℝ) ^ t * (σ⁻¹ * scalarLInfSizeOn W f) with hS
  have hS0 : 0 ≤ S := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (zpow_nonneg zero_le_three _)
    (mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg))
  have hpow : (1 + B) ^ (((d : ℝ) + 1) / 2) ≤
      (1 + CB) ^ (((d : ℝ) + 1) / 2) * (1 + E) ^ (((d : ℝ) + 1) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have h := mul_nonneg hCB0 hEnn
    linear_combination hBE + hEnn + hCB0
  have hbound' : eLpNorm (fun x ↦ vecNorm (g x)) ⊤
        (volume.restrict (ball y (3 * (3 : ℝ) ^ t / 2))) +
      ENNReal.ofReal (Real.sqrt ((3 : ℝ) ^ t)) *
        holderHalfSup (ball y (3 * (3 : ℝ) ^ t / 2)) g ≤ ENNReal.ofReal R := by
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCr) hS0
    rw [← mul_assoc Cr ((1 + CB) ^ _)] at h
    exact h
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (mul_nonneg hCr
    (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by linarith only [hEnn]) _)) hS0
  have hVW : ball y (3 * (3 : ℝ) ^ t / 2) ⊆ W := by
    refine ball_subset_ball ?_
    have := zpow_pos (three_pos (α := ℝ)) t
    linarith only [this]
  obtain ⟨h1, h2⟩ := pairings_pointwise_of_holder isOpen_ball (hg.mono hVW)
    (zpow_pos three_pos t) hR0 hbound'
  exact ⟨g, hae, h1, h2⟩

/-- **The forcing of the fresh shells** (`12:282`):
`σ_Q⁻¹ 3^l |f_{m,L}| ≤ C √γ 3^{-(1-γ)(L-L')} F` on `S`, for `l = l_Q ≤ L' ≤ L`. -/
theorem exists_pairings_bandForcing_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (l L' L m : ℤ), l ≤ L' → L' ≤ L → L ≤ m → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ S : Set (Vec d), Bornology.IsBounded S → ∀ x ∈ S,
        (sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ l * vecNorm (bandForcing ω m L x) ≤
          C * (Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) *
            shellSum γ (fun k ↦ (Root.shellSize γ k S (ω k)).toReal) L m) := by
  obtain ⟨Cs, γs, -, hγs, hsig⟩ := Root.sigmaBar_root_bounds d hc
  refine ⟨2 * (Real.sqrt cstar)⁻¹ * (d : ℝ) ^ 2, min γs (1 / 8), by positivity,
    lt_min hγs (by norm_num), ?_⟩
  intro γ M hM hγ l L' L m hl hL hLm ω hω S hS x hx
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγ.trans ((min_le_right _ _).trans (by norm_num))
  set s := Finset.Ioc L m with hs
  set K : Vec d → Mat d := fun y ↦ ∑ k ∈ s, ω k y with hK
  have hKeq : shellBand ω L m = K := by
    funext y
    rw [hK]
    exact (eq_sub_of_add_eq' (coeffField_eq_add_shellBand 0 ω L m y).symm).trans
      (coeffField_sub_coeffField hω hLm)
  set N : ℝ := ∑ k ∈ s, (3 : ℝ) ^ (-k) *
    ((3 : ℝ) ^ (γ * k) * (Root.shellSize γ k S (ω k)).toReal) with hN
  have hD : Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K x) ≤ N := by
    refine ((locEst_isSkewW2Infty_sum ω s convex_empty Bornology.isBounded_empty).2 x).1.trans
      (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (locEst_shell_bounds γ k (ω k) hS hx).2.1
  have hdiff : DifferentiableAt ℝ K x :=
    DifferentiableAt.fun_sum fun k _ ↦
      ((ω k).contDiff_two.differentiable two_ne_zero).differentiableAt
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun k _ ↦ mul_nonneg (zpow_nonneg zero_le_three _)
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)
  have hf : vecNorm (bandForcing ω m L x) ≤ (d : ℝ) ^ 2 * N := by
    have h1 : ‖bandForcing ω m L x‖ ≤ d * N := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hN0)).2 fun j ↦ ?_
      change ‖∑ i, fderiv ℝ (fun y ↦ shellBand ω L m y i j) x (basisVec i)‖ ≤ _
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      set P : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Vec d) i) with hP
      have he : fderiv ℝ (fun y ↦ shellBand ω L m y i j) x = P.comp (fderiv ℝ K x) := by
        rw [hKeq]
        exact (P.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      rw [he, Real.norm_eq_abs]
      exact (abs_entry_apply_le_matrixDerivativeNorm
        (fderiv ℝ K x) i i j).trans hD
    have h2 : vecNorm (bandForcing ω m L x) ≤ d * ‖bandForcing ω m L x‖ := by
      refine le_trans (le_of_eq ?_) (euclideanNorm_le_dimension_mul_norm (bandForcing ω m L x))
      rw [euclideanNorm_eq_norm_ofVec]
      rfl
    refine h2.trans ?_
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_
    ring
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hroot : (sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) ≤
      2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ := by
    have h := (hsig M hM.2.1 (hM.1 ▸ hγ.trans (min_le_left _ _)) (l + 2) (l + 2) le_rfl).1
    rwa [hM.1] at h
  -- one shell
  have hterm : ∀ k ∈ s, (sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ l *
        ((3 : ℝ) ^ (-k) * (3 : ℝ) ^ (γ * (k : ℝ))) ≤
      2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) *
        (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - L)) := by
    intro k hk
    have hLk : L < k := (Finset.mem_Ioc.1 hk).1
    have hsplit : (3 : ℝ) ^ l * ((3 : ℝ) ^ (-k) * (3 : ℝ) ^ (γ * (k : ℝ))) =
        (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
          (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l) - 2 * γ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos,
        ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    have hexp : (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l) - 2 * γ) ≤
        (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) * (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - L)) := by
      rw [← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hlL : (l : ℝ) ≤ L' := by exact_mod_cast hl
      have h := mul_le_mul_of_nonneg_left hlL (sub_nonneg.2 hγ1)
      linear_combination h + 2 * hγ0.le
    rw [mul_assoc, hsplit, ← mul_assoc, mul_assoc (2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ)]
    exact mul_le_mul hroot hexp (Real.rpow_nonneg zero_le_three _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  have hsum : (sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ l * N ≤
      2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) *
        shellSum γ (fun k ↦ (Root.shellSize γ k S (ω k)).toReal) L m := by
    rw [hN, shellSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hterm k hk)
      (ENNReal.toReal_nonneg (a := Root.shellSize γ k S (ω k)))
    linear_combination h
  have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg (d : ℝ))
  linear_combination h

end AnomalousScaling.LocalStability
