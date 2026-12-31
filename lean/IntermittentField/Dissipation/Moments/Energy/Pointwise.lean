module

public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Frozen.vecDot_energyTensor
import IntermittentField.Frozen.localComparison_energy_solution
import IntermittentField.Frozen.localComparison_caccioppoli
import IntermittentField.Local.Base.Comparison
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.LocalStability.Reg.HarmonicComparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.A2.ParentReadout

/-! # Pointwise dissipation bounds

The shallow and interior comparisons in the first two steps of the proof of Proposition 4.6.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root Algsuperdiff.Section4.Provider.ExcessDecay

namespace IntermittentField

variable {d : ℕ}

private theorem energy_average_le [NeZero d] {x z : Vec d} {l k t : ℤ}
    (hsub : cube x l ⊆ cube z k) (ht : k - l ≤ t) {f : Vec d → ℝ}
    (hf : ∀ p, 0 ≤ f p) (hint : IntegrableOn f (cube z k)) :
    volumeAverage (cube x l) f ≤ ((3 : ℝ) ^ t) ^ d * volumeAverage (cube z k) f := by
  have hx := compare_cube_domain x l
  have hz := compare_cube_domain z k
  apply compare_volumeAverage_le hsub (le_of_eq hx.2.2.2.symm) (by positivity)
    (le_of_eq hz.2.2.2) ?_ (by positivity) hf hint hz.2.2.1
  rw [← mul_pow, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  exact pow_le_pow_left₀ (by positivity)
    (zpow_le_zpow_right₀ (by norm_num) (by omega)) d

private theorem energy_normalization {ν σ A : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ) (hA : 0 ≤ A) :
    ((Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt A)) ^ 2 = σ⁻¹ * (ν * A) := by
  rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hν, Real.sq_sqrt hA]

private theorem energy_centre_mem (n m : ℤ) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) : latticePt n y ∈ cube (0 : Vec d) (m - 2) := by
  rw [cube_zero_eq]
  exact hy

/-- On shallow cells the full-domain energy estimate loses only a bounded volume ratio. -/
theorem energy_shallow_bound (hd : 2 ≤ d) (M : ABKModel d) (e : Vec d)
    (he : Book.Ch02.vecNorm e = 1) {n m : ℤ} (hm : n + 2 ≤ m) (hm' : m < n + 6)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
    let E := cubeError M m 0 m (1 / 32) ω
    let Y := vecDot e (matVecMul (energyTensor M m (cube (latticePt n y) n) ω) e)
    0 ≤ Y ∧ Y ≤ ((3 : ℝ) ^ (6 : ℤ)) ^ d * (1 + 2 * E) ^ 2 := by
  let := neZero_of_model M
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  let G := solutionGrad U (cube_isDomain 0 m) a ha e 0
  let σ := sigmaBar M m
  have hσ : 0 < σ := (Annealed.sigmaBar M m).2
  have hQ : cube (latticePt n y) n ⊆ U :=
    (compare_cube_mono _ (show n ≤ m - 1 by omega)).trans
      (LocalStability.loc_far_top_subset_child (energy_centre_mem n m hy))
  obtain ⟨F, _, hFg, _⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
    (cube_isDomain 0 m) a ha e
  have hG : MemVectorL2 U G := F.grad_memVectorL2.ae_eq hFg
  have hA (V : Set (Vec d)) : 0 ≤ volumeAverage V (fun p ↦ vecNormSq (G p)) :=
    compare_average_nonneg fun p ↦ vecNormSq_nonneg (G p)
  have hsym : ∀ᵐ p ∂volume.restrict U, symmPart (a p) = M.nu • (1 : Mat d) := by
    filter_upwards with p
    ext i j
    simp only [symmPart, a, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
    ring
  have hs := localComparison_energy_solution d hd 0 m a ha M.nu M.nu_pos hsym σ hσ
    e (1 / 32) (by norm_num)
  rw [he, mul_one] at hs
  have hs0 : 0 ≤ (Real.sqrt σ)⁻¹ * (Real.sqrt M.nu * Real.sqrt
      (volumeAverage U fun p ↦ vecNormSq (G p))) := by positivity
  change _ ≤ 1 + 2 * homogErrorS (1 / 32) 1 0 m a σ at hs
  have hs' := pow_le_pow_left₀ hs0 hs 2
  rw [energy_normalization M.nu_pos.le hσ (hA U)] at hs'
  have heq : cubeError M m 0 m (1 / 32) ω = homogErrorS (1 / 32) 1 0 m a σ := by
    unfold cubeError rootCutoffShift
    have hz : volumeAverageMat (rotCube (1 : Mat d) 0 m) (fun _ ↦ (0 : Mat d)) = 0 := by
      ext i j
      simp only [volumeAverageMat, volumeAverage, Matrix.zero_apply, integral_zero, mul_zero]
    simp only [ite_true, le_refl, sub_self, hz, sub_zero, a, σ]
  dsimp only
  rw [vecDot_energyTensor M m _ n hQ ω e]
  change 0 ≤ σ⁻¹ * volumeAverage _ (fun p ↦ M.nu * vecNormSq (G p)) ∧ _
  have hmove (V : Set (Vec d)) : volumeAverage V (fun p ↦ M.nu * vecNormSq (G p)) =
      M.nu * volumeAverage V (fun p ↦ vecNormSq (G p)) := by
    rw [volumeAverage, integral_const_mul, volumeAverage, mul_left_comm]
  rw [hmove]
  refine ⟨mul_nonneg (inv_nonneg.mpr hσ.le) (mul_nonneg M.nu_pos.le (hA _)), ?_⟩
  have havg := energy_average_le (t := 6) hQ (by omega)
    (fun p ↦ vecNormSq_nonneg (G p)) (compare_integrable_vecNormSq hG)
  rw [heq]
  calc
    _ ≤ σ⁻¹ * (M.nu * (((3 : ℝ) ^ (6 : ℤ)) ^ d *
          volumeAverage U (fun p ↦ vecNormSq (G p)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg M.nu_pos.le) (inv_nonneg.mpr hσ.le)
    _ = ((3 : ℝ) ^ (6 : ℤ)) ^ d * (σ⁻¹ * (M.nu * volumeAverage U
          (fun p ↦ vecNormSq (G p)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)

/-- On interior cells the dissipation is controlled by the enclosing cube's oscillation and error. -/
theorem energy_deep_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ABKModel d) (e : Vec d) (n m : ℤ), n + 6 ≤ m →
      sigmaBar M (n + 3) ≤ 2 * sigmaBar M m →
      ∀ (y : Fin d → ℤ), y ∈ cellIndex d n (m - 2) → ∀ ω : ℤ → ShellField d,
      let E := cubeError M m (latticePt n y) (n + 3) (1 / 32) ω
      let Y := vecDot e (matVecMul (energyTensor M m (cube (latticePt n y) n) ω) e)
      0 ≤ Y ∧ Y ≤ K * ((1 + E) ^ 4 * (chainOscillation M m e n y (n + 3) ω) ^ 2) := by
  obtain ⟨C, hC⟩ := localComparison_caccioppoli d hd
  refine ⟨2 * (3 : ℝ) ^ d * (max 1 C) ^ 2, by positivity, ?_⟩
  intro M e n m hm hσratio y hy ω E Y
  let := neZero_of_model M
  let x := latticePt n y
  let U := cube (0 : Vec d) m
  let P (k : ℤ) := cube x k
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  let u := TwoLevel.solutionFun U (cube_isDomain 0 m) a ha e 0
  let σ := sigmaBar M
  have hσ (k : ℤ) : 0 < σ k := (Annealed.sigmaBar M k).2
  have hP : P (n + 3) ⊆ U :=
    (compare_cube_mono x (show n + 3 ≤ m - 1 by omega)).trans
      (LocalStability.loc_far_top_subset_child (energy_centre_mem n m hy))
  have hsmall : P (n + 1) ⊆ P (n + 3) := compare_cube_mono x (by omega)
  have hQ : P n ⊆ P (n + 1) := compare_cube_mono x (by omega)
  obtain ⟨F, hFu, hFg, hFweak, _⟩ :=
    TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
      (cube_isDomain 0 m) a ha e
  have hFu : F.toFun =ᵐ[volume.restrict U] u := hFu
  let W : H1Function U :=
    { F with
      toFun := u
      memL2 := (memLp_congr_ae hFu).mp F.memL2
      hasWeakGradient := by
        intro j φ hφ hcφ hsφ
        refine (integral_congr_ae (hFu.symm.mono fun p hp ↦ ?_)).trans
          (F.hasWeakGradient j φ hφ hcφ hsφ)
        rw [hp] }
  have hW : IsDivFormWeakSolutionOn a U W 0 := hFweak
  let w := W.restrict (cube_isDomain x (n + 3)).1 hP
  let S := rootCutoffShift M.nu 1 x (n + 3) m ω
  let b : CoeffField d := fun p ↦ a p - S
  have hS : matTranspose S = -S := rootCutoffShift_isSkew M.nu 1 x (n + 3) m ω
  have hb : IsUniformlyElliptic (P (n + 3)) b := by
    simpa only [compare_rotCube_one] using Root.rootAdjusted_elliptic M.nu_pos
      (R := 1) (one_mem _) x (n + 3) m ω
  have hsym : ∀ᵐ p ∂volume.restrict (P (n + 3)), symmPart (b p) = M.nu • (1 : Mat d) := by
    filter_upwards with p
    change symmPart (a p - S) = _
    rw [symmPart_sub_const_of_skew hS]
    ext i j
    simp only [symmPart, a, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
    ring
  have hw : IsDivFormWeakSolutionOn b (P (n + 3)) w 0 :=
    (localBase_solution_sub_skew hS w).mpr (isDivFormWeakSolutionOn_restrict
      (cube_isDomain x (n + 3)).1 hP hW)
  have hcc := hC x (n + 3) b hb M.nu M.nu_pos hsym (σ (n + 3)) (hσ _) w hw
  rw [show n + 3 - 2 = n + 1 by omega] at hcc
  let A (k : ℤ) := volumeAverage (P k) fun p ↦ vecNormSq (F.grad p)
  let O := chainOscillation M m e n y (n + 3) ω
  have hA (k : ℤ) : 0 ≤ A k := compare_average_nonneg fun p ↦ vecNormSq_nonneg (F.grad p)
  have hO : 0 ≤ O := by
    unfold O chainOscillation cubeOscillation
    exact mul_nonneg (by positivity) (normalizedL2On_nonneg ..)
  have hE := homogErrorS_antitone (by norm_num : (0 : ℝ) < 1 / 32)
    (by norm_num : (1 / 32 : ℝ) ≤ 1 / 8) 1 x (n + 3) b (σ (n + 3))
  change homogErrorS (1 / 8) 1 x (n + 3) b (σ (n + 3)) ≤ E at hE
  have hE0 := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 8) 1 x (n + 3) b (σ (n + 3))
  change (Real.sqrt (σ (n + 3)))⁻¹ * (Real.sqrt M.nu * Real.sqrt (A (n + 1))) ≤
    C * (1 + homogErrorS (1 / 8) 1 x (n + 3) b (σ (n + 3))) ^ 2 * O at hcc
  have hcc' : (Real.sqrt (σ (n + 3)))⁻¹ * (Real.sqrt M.nu * Real.sqrt (A (n + 1))) ≤
      max 1 C * (1 + E) ^ 2 * O := by
    apply hcc.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by linarith only [hE0])
        (add_le_add_right hE 1) 2) (sq_nonneg _) (by positivity)) hO
  have hsq := pow_le_pow_left₀ (show 0 ≤ (Real.sqrt (σ (n + 3)))⁻¹ *
    (Real.sqrt M.nu * Real.sqrt (A (n + 1))) by positivity) hcc' 2
  rw [energy_normalization M.nu_pos.le (hσ _) (hA _)] at hsq
  have havg : A n ≤ (3 : ℝ) ^ d * A (n + 1) := by
    simpa only [zpow_one] using energy_average_le (t := 1) hQ (by omega)
      (fun p ↦ vecNormSq_nonneg (F.grad p))
      ((compare_integrable_vecNormSq F.grad_memVectorL2).mono_set (hsmall.trans hP))
  have hY : Y = (σ m)⁻¹ * (M.nu * A n) := by
    dsimp only [Y]
    rw [vecDot_energyTensor M m _ n (hQ.trans (hsmall.trans hP)) ω e]
    let G := solutionGrad U (cube_isDomain 0 m) a ha e 0
    have hg : F.grad =ᵐ[volume.restrict (P n)] G :=
      ae_restrict_of_ae_restrict_of_subset (hQ.trans (hsmall.trans hP)) hFg
    have hi : (∫ p in P n, vecNormSq (G p)) = ∫ p in P n, vecNormSq (F.grad p) :=
      integral_congr_ae (hg.symm.mono fun p hp ↦ congrArg vecNormSq hp)
    change (σ m)⁻¹ * volumeAverage (P n) (fun p ↦ M.nu * vecNormSq (G p)) = _
    unfold A volumeAverage
    rw [integral_const_mul, hi, mul_left_comm (volume _).toReal⁻¹]
  rw [hY]
  refine ⟨mul_nonneg (inv_nonneg.mpr (hσ _).le) (mul_nonneg M.nu_pos.le (hA _)), ?_⟩
  have hInv : (σ m)⁻¹ ≤ 2 * (σ (n + 3))⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hσ _) (hσ _), one_mul]
    exact hσratio
  calc
    _ ≤ (2 * (σ (n + 3))⁻¹) * (M.nu * ((3 : ℝ) ^ d * A (n + 1))) :=
      mul_le_mul hInv (mul_le_mul_of_nonneg_left havg M.nu_pos.le)
        (mul_nonneg M.nu_pos.le (hA _)) (mul_nonneg (by norm_num) (inv_nonneg.mpr (hσ _).le))
    _ = 2 * (3 : ℝ) ^ d * ((σ (n + 3))⁻¹ * (M.nu * A (n + 1))) := by ring
    _ ≤ 2 * (3 : ℝ) ^ d * (max 1 C * (1 + E) ^ 2 * O) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

end IntermittentField
