module

public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.chainOscillation
public import AnomalousScaling.SecondOrder.Crude.Chain
import IntermittentField.Dissipation.ChainStep.Crude
import IntermittentField.Frozen.localComparison_caccioppoli
import IntermittentField.Frozen.localComparison_harmonic
import IntermittentField.Local.Base.Comparison
import AnomalousScaling.Block.Defect12.Harmonic
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.LocalStability.Reg.CampanatoReadout
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.FaceTools
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogDet.ExcessDecay
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The chain comparison at two good scales

The oscillation and affine excess estimates in Step 1 of the proof of Lemma 4.5.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace IntermittentField

private theorem chainStep_excessDecay (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (D δ : ℝ), 4 ≤ k ∧ 0 < D ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (x : Vec d) (i : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x i) a →
      ∀ σ : ℝ, 0 < σ → ∀ w : H1Function (cube x i), IsDivFormWeakSolutionOn a (cube x i) w 0 →
      ∀ (c : ℝ) (ξ : Vec d), IsAffineMinimizer (cube x i) w.toFun c ξ →
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → homogErrorS (1 / 32) 1 x i a σ ≤ ε →
      affineExcess (cube x (i - k)) w.toFun ≤
        1 / 16 * affineExcess (cube x i) w.toFun +
          D * ε * (affineExcess (cube x i) w.toFun + vecNorm ξ) := by
  obtain ⟨A, hA, hdecay⟩ := exists_excessDecay_rotCube d
  let r : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (16 * A)⁻¹ by positivity) hr
  let k := max 4 N
  have hk : 4 ≤ k := le_max_left _ _
  have hsmall : A * (3 : ℝ) ^ (-((k : ℝ) / 2)) ≤ 1 / 16 := by
    have hpow : (3 : ℝ) ^ (-((k : ℝ) / 2)) = r ^ k := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    rw [hpow]
    have hkr : r ^ k ≤ r ^ N := pow_le_pow_of_le_one hr0 hr.le (le_max_right _ _)
    have h := (hkr.trans hN.le)
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 16 * A)] at h
    linarith only [h]
  let B : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-4 : ℝ)
  let F : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-7 : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  let δ := min 1 (A⁻¹ * (1 / 4 : ℝ) ^ 4)
  refine ⟨k, A * (B + F), δ, hk, by positivity, lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro x i a ha σ hσ w hw c ξ hξ ε hε hεδ herr
  have H := hdecay 1 (one_mem _) x i
  rw [compare_rotCube_one] at H
  have hsmallErr : homogError ((1 / 4 : ℝ) / 8) .infinity (.finite 2) 1 x i a σ ≤
      A⁻¹ * (1 / 4 : ℝ) ^ 4 := by
    rw [show (1 / 4 : ℝ) / 8 = 1 / 32 by norm_num]
    exact herr.trans (hεδ.trans (min_le_right _ _))
  have hzero := FirstOrder.foGood_fracSeminorm_zero (1 / 4) (cube x i)
  have h := H a ha σ hσ (1 / 4) (by norm_num) le_rfl 0
    MemLp.zero (hzero ▸ ENNReal.zero_ne_top) w hw hsmallErr k
    (by omega) c ξ hξ
  rw [compare_rotCube_one, hzero, ENNReal.toReal_zero, mul_zero, add_zero, show (1 / 4 : ℝ) / 8 = 1 / 32 by norm_num] at h
  have hmag : slopeMagnitude ξ = vecNorm ξ := by
    unfold slopeMagnitude
    rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  rw [hmag] at h
  set E := affineExcess (cube x i) w.toFun
  have hE : 0 ≤ E := affineExcess_nonneg ..
  have hξ0 : 0 ≤ vecNorm ξ := vecNorm_nonneg _
  let err := homogErrorS (1 / 32) 1 x i a σ
  change _ ≤ A * ((3 : ℝ) ^ (-((k : ℝ) / 2)) + B * err) * E +
    A * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-7 : ℝ) * (err * vecNorm ξ) at h
  rw [show A * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-7 : ℝ) =
    A * F by dsimp [F]; ring] at h
  change err ≤ ε at herr
  refine h.trans ?_
  calc
    _ = (A * (3 : ℝ) ^ (-((k : ℝ) / 2))) * E +
        ((A * B * E) * err + (A * F * vecNorm ξ) * err) := by ring
    _ ≤ 1 / 16 * E + ((A * B * E) * ε + (A * F * vecNorm ξ) * ε) :=
      add_le_add (mul_le_mul_of_nonneg_right hsmall hE)
        (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity))
          (mul_le_mul_of_nonneg_left herr (by positivity)))
    _ ≤ 1 / 16 * E + A * (B + F) * ε * (E + vecNorm ξ) := by
      linarith only [show 0 ≤ A * F * ε * E by positivity, show 0 ≤ A * B * ε * vecNorm ξ by positivity]

private theorem chainStep_scaledBound {d : ℕ} [NeZero d] (x : Vec d) (i : ℤ)
    (w : Vec d → ℝ) :
    affineExcessScaled i (cube x i) w ≤ affineExcess (cube x i) w := by
  have h := (compare_cube_domain x i).2.2.2
  have h₀ : ((3 : ℝ) ^ (i - 2)) ^ d ≤ (volume (cube x i)).toReal := by
    rw [h]
    exact pow_le_pow_left₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) (by omega)) d
  exact mul_le_mul_of_nonneg_right
    (rpow_normalizer_bounds (NeZero.ne d) h₀ h.le).1 (affineExcessRaw_nonneg ..)

private theorem chainStep_fit {d : ℕ} [NeZero d] (x : Vec d) (i : ℤ)
    (w : H1Function (cube x i)) {c : ℝ} {ξ : Vec d}
    (hξ : IsAffineMinimizer (cube x i) w.toFun c ξ) :
    vecNorm ξ ≤ 14 * cubeOscillation (cube x i) i w.toFun ∧
      cubeOscillation (cube x i) i w.toFun ≤ affineExcess (cube x i) w.toFun + vecNorm ξ := by
  obtain ⟨hl, hu⟩ := TwoLevel.two_pyth (TwoLevel.isBox_cube x i) w.memL2 hξ
  rw [← vecNorm_sq_eq_vecNormSq] at hl hu
  have hξ0 := vecNorm_nonneg ξ
  have hE : 0 ≤ affineExcessScaled i (cube x i) w.toFun :=
    mul_nonneg (by positivity) (affineExcessRaw_nonneg ..)
  have hM : 0 ≤ cubeOscillation (cube x i) i w.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg ..)
  constructor
  · apply (sq_le_sq₀ hξ0 (mul_nonneg (by norm_num) hM)).mp
    nlinarith only [hl, sq_nonneg (affineExcessScaled i (cube x i) w.toFun),
      sq_nonneg (cubeOscillation (cube x i) i w.toFun)]
  · refine (le_of_sq_le_sq ?_ (add_nonneg hE hξ0)).trans
      (add_le_add (chainStep_scaledBound x i w.toFun) le_rfl)
    nlinarith only [hu, sq_nonneg (vecNorm ξ), mul_nonneg hE hξ0]

private theorem chainStep_slope (d : ℕ) [NeZero d] :
    ∃ J : ℝ, 0 < J ∧ ∀ (x z : Vec d) (i : ℤ), cube z (i - 2) ⊆ cube x i →
      ∀ (w v : H1Function (cube x i)), IsWeaklyHarmonicOn (cube x i) v →
      ∀ (c : ℝ) (ξ : Vec d), IsAffineMinimizer (cube x i) w.toFun c ξ →
      vecNorm (volumeAverageVec (cube z (i - 3)) v.grad - ξ) ≤
        J * (affineExcess (cube x i) w.toFun +
          (3 : ℝ) ^ (-i) * normalizedL2On (cube x i) (fun p ↦ w.toFun p - v.toFun p)) := by
  obtain ⟨B, hB, hInterior⟩ := Block.blk_exists_harmonic_cell_slope d
  refine ⟨B * (3 : ℝ) ^ (2 + d), by positivity, ?_⟩
  intro x z i hsub w v hv c ξ hξ
  let U := cube x i
  let T := cube z (i - 2)
  let Q := cube z (i - 3)
  have hU := compare_cube_domain x i
  let _ : IsFiniteMeasure (volumeMeasureOn U) := hU.1.isFiniteMeasure_restrict_volume
  let ℓ := affineLiftH1 hU.1.isSobolevRegularDomain (0 : Vec d) c ξ
  let f := v - ℓ
  let F := f.restrict (cube_isDomain z (i - 2)).1 hsub
  have hℓfun : ℓ.toFun = affineEval c ξ := by
    rw [affineLiftH1_toFun]
    funext p
    simp [affineLift, affineEval]
  have hℓgrad : ℓ.grad = fun _ ↦ ξ := funext (affineLiftH1_grad hU.1.isSobolevRegularDomain 0 c ξ)
  have hf : IsWeaklyHarmonicOn U f :=
    isWeaklyHarmonicOn_sub hv (isWeaklyHarmonicOn_affineLiftH1 hU.1.isSobolevRegularDomain 0 c ξ)
  have hF : IsWeaklyHarmonicOn T F := (localBase_isWeaklyHarmonicOn_iff F).mpr
    (isDivFormWeakSolutionOn_restrict (cube_isDomain z (i - 2)).1 hsub
      ((localBase_isWeaklyHarmonicOn_iff f).mp hf))
  have hT : i - 3 + 1 = i - 2 := by omega
  have hI := hInterior z (i - 3)
  rw [hT] at hI
  have hQsub : Q ⊆ U := (compare_cube_mono z (show i - 3 ≤ i - 2 by omega)).trans hsub
  have hQvol : (volume Q).toReal ≠ 0 :=
    ne_of_gt (by rw [(compare_cube_domain z (i - 3)).2.2.2]; positivity)
  let _ : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain z (i - 3)).2.2.1
  have havg : volumeAverageVec Q F.grad = volumeAverageVec Q v.grad - ξ := by
    funext j
    have hj : IntegrableOn (fun p ↦ v.grad p j) Q :=
      ((v.gradMemL2 j).mono_measure (Measure.restrict_mono hQsub le_rfl)).integrable one_le_two
    have hFg : F.grad = v.grad - ℓ.grad := by
      change (v - ℓ).grad = _
      rw [H1Function.sub_grad]
      rfl
    simp only [hFg, hℓgrad, Pi.sub_apply, volumeAverageVec]
    change volumeAverage Q ((fun p ↦ v.grad p j) - fun _ ↦ ξ j) = _
    rw [volumeAverage_sub hj (integrable_const _), volumeAverage_const hQvol]
  rw [← havg]
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hsmall := cubeOscillation_le_of_subset hR hR (x := z) (y := x) (l' := i - 2) (l := i)
    (u := f.toFun) (by simpa only [compare_rotCube_one] using hsub)
    (by simpa only [compare_rotCube_one] using f.memL2)
  have hexp : (↑i - (↑(i - 2 : ℤ) : ℝ)) * ((d : ℝ) + 2) / 2 = ((2 + d : ℕ) : ℝ) := by
    push_cast
    ring
  have hosc : cubeOscillation T (i - 2) F.toFun ≤ (3 : ℝ) ^ (2 + d) * cubeOscillation U i f.toFun := by
    change cubeOscillation (cube z (i - 2)) (i - 2) f.toFun ≤ _
    simpa only [compare_rotCube_one, hexp, Real.rpow_natCast] using hsmall
  have hP : (0 : ℝ) < (volume U).toReal := by rw [hU.2.2.2]; positivity
  have hosc' : cubeOscillation U i f.toFun ≤ (3 : ℝ) ^ (-i) * normalizedL2On U f.toFun := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [sub_zero] using normalizedL2On_sub_volumeAverage_le hU.1.isOpen.measurableSet
      hP hU.2.2.1
      (f.memL2.integrable one_le_two) f.memL2.integrable_sq 0
  have hsplit : f.toFun = (w.toFun - ℓ.toFun) + (-(w.toFun - v.toFun)) := by
    funext p
    rw [H1Function.sub_toFun]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring
  have hl2 : normalizedL2On U f.toFun ≤ affineExcessRaw U w.toFun +
      normalizedL2On U (fun p ↦ w.toFun p - v.toFun p) := by
    rw [hsplit]
    have hn := normalizedL2On_add_le (w.memL2.sub ℓ.memL2) (w.memL2.sub v.memL2).neg
    change _ ≤ normalizedL2On U (w.toFun - ℓ.toFun) +
      normalizedL2On U (fun p ↦ -(w.toFun p - v.toFun p)) at hn
    rw [normalizedL2On_neg, hℓfun, ← show affineDistOn U w.toFun c ξ =
      normalizedL2On U (w.toFun - affineEval c ξ) from rfl, hξ] at hn
    rw [hℓfun]
    exact hn
  refine (hI F hF).trans ((mul_le_mul_of_nonneg_left (hosc.trans
    (mul_le_mul_of_nonneg_left (hosc'.trans (mul_le_mul_of_nonneg_left hl2 (by positivity)))
      (by positivity))) hB.le).trans ?_)
  rw [mul_add ((3 : ℝ) ^ (-i)), mul_assoc B]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (chainStep_scaledBound x i w.toFun) le_rfl) (by positivity)) hB.le

/-- At two good scales, the interior slope controls the oscillation and the affine excess
contracts after a fixed number of scales. -/
theorem chainStep_comparison (d : ℕ) (hd : 2 ≤ d) :
    ∃ (k : ℕ) (C₀ C₁ C₂ ε₀ : ℝ), 4 ≤ k ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∃ γσ : ℝ, 0 < γσ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γσ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ (n m : ℤ) (y : Fin d → ℤ), y ∈ cellIndex d n (m - 2) →
    ∀ (ω : ℤ → ShellField d) (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ i : ℤ, i ≤ m - 3 →
      cubeError M m (latticePt n y) i (1 / 32) ω ≤ ε →
      cubeError M m (latticePt n y) (i + 2) (1 / 32) ω ≤ ε →
      haveI := neZero_of_model M
      let u := TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0
      let g : ℤ → Vec d := fun i ↦ AnomalousScaling.cubeAverage M.nu_pos m 0 ω
        (cube (latticePt n (SecondOrder.soCentre n (i - 1) y)) (i - 3)) e
      (n + 3 ≤ i → chainOscillation M m e n y i ω ≤ Book.Ch02.vecNorm (g i) +
          C₀ * affineExcess (cube (latticePt n y) i) u +
          C₁ * ε * chainOscillation M m e n y (i + 2) ω) ∧
      affineExcess (cube (latticePt n y) (i - k)) u ≤
        1 / 16 * affineExcess (cube (latticePt n y) i) u + C₂ * ε * chainOscillation M m e n y (i + 2) ω := by

  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨k, D, ε₀, hk, hD, hε₀, hε₀one, hdecay⟩ := chainStep_excessDecay d
  obtain ⟨J, hJ, hSlopeEstimate⟩ := chainStep_slope d
  obtain ⟨C, hC⟩ := localComparison_caccioppoli d hd
  obtain ⟨H, hH⟩ := localComparison_harmonic d hd
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  let R : ℝ := 3 ^ (2 + d)
  let K : ℝ := 8 * (|C| + 1)
  let L : ℝ := (|H| + 1) * K
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨k, 1 + J, (1 + J) * L, D * 15 * R, ε₀, hk, by positivity, by positivity,
    by positivity, hε₀, hε₀one, ?_⟩
  intro cstar hcstar
  obtain ⟨γσ, hγσ, hratio⟩ := hdiff cstar hcstar.1
  refine ⟨γσ, hγσ.1, ?_⟩
  intro γ _ hγ M hM _ e _ n m y hy ω ε hε hεle i hi hei het u g
  let x := latticePt n y
  let P (j : ℤ) := cube x j
  let σ := sigmaBar M
  have hσ (j : ℤ) : 0 < σ j := (Annealed.sigmaBar M j).2
  have hσratio : σ (i + 2) ≤ 4 * σ i := by
    have Hσ := ((hratio γ M hM).2 hγ i (i + 2) (by omega)).2.1
    change σ (i + 2) ≤ 2 * (3 : ℝ) ^ (γ * (↑(i + 2 : ℤ) - ↑i)) * σ i at Hσ
    have hγ4 := hγ.trans hγσ.2
    have hpow : (3 : ℝ) ^ (γ * (↑(i + 2 : ℤ) - ↑i)) ≤ 2 := by
      refine le_trans (b := (3 : ℝ) ^ (1 / 2 : ℝ))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_) ?_
      · push_cast
        linarith only [hγ4]
      · rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_iff).mpr (by norm_num)
    exact Hσ.trans (mul_le_mul_of_nonneg_right (by linarith only [hpow]) (hσ i).le)
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let shift (j : ℤ) := Root.rootCutoffShift M.nu 1 x j m ω
  let b (j : ℤ) : CoeffField d := fun p ↦ a p - shift j
  have ha : IsUniformlyElliptic U a :=
    coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  have hx : x ∈ cube (0 : Vec d) (m - 2) := by
    rw [cube_zero_eq]
    exact hy
  have hP (j : ℤ) (hj : j ≤ m - 1) : P j ⊆ U :=
    (compare_cube_mono x hj).trans (LocalStability.loc_far_top_subset_child hx)
  obtain ⟨F, hF, hFgrad, hFeq, _⟩ :=
    TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain (0 : Vec d) m).1
      (cube_isDomain 0 m) a ha e
  have hFu : F.toFun =ᵐ[volume.restrict U] u := hF
  let W : H1Function U :=
    { F with
      toFun := u
      memL2 := (memLp_congr_ae hFu).mp F.memL2
      hasWeakGradient := by
        intro j φ hφ hcφ hsφ
        refine (integral_congr_ae (hFu.symm.mono fun p hp ↦ ?_)).trans
          (F.hasWeakGradient j φ hφ hcφ hsφ)
        rw [hp] }
  have hWeq : IsDivFormWeakSolutionOn a U W 0 := hFeq
  let w (j : ℤ) (hj : j ≤ m - 1) : H1Function (P j) :=
    W.restrict (cube_isDomain x j).1 (hP j hj)
  have hskew (j : ℤ) : matTranspose (shift j) = -(shift j) :=
    Root.rootCutoffShift_isSkew M.nu 1 x j m ω
  have hb (j : ℤ) (hj : j ≤ m - 1) : IsUniformlyElliptic (P j) (b j) := by
    let _ : IsFiniteMeasure (volume.restrict (P j)) :=
      isFiniteMeasure_restrict.2 (compare_cube_domain x j).2.2.1
    have hneg : matTranspose (-(shift j)) = -(-(shift j)) := by
      rw [show matTranspose (-(shift j)) = -matTranspose (shift j) from Matrix.transpose_neg _, hskew]
    simpa only [b, sub_eq_add_neg] using (compare_isUniformlyElliptic_mono ha (hP j hj)).add_constant_skew hneg
  have hsym (j : ℤ) : ∀ᵐ p ∂volume.restrict (P j), symmPart (b j p) = M.nu • (1 : Mat d) := by
    filter_upwards with p
    change symmPart (a p - shift j) = _
    rw [symmPart_sub_const_of_skew (hskew j)]
    ext l q
    simp only [symmPart, a, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
    ring
  have hweak (j : ℤ) (hj : j ≤ m - 1) : IsDivFormWeakSolutionOn (b j) (P j) (w j hj) 0 :=
    (localBase_solution_sub_skew (hskew j) (w j hj)).mpr
      (isDivFormWeakSolutionOn_restrict (cube_isDomain x j).1 (hP j hj) hWeq)
  have hgood (j : ℤ) (s : ℝ) (hs : 1 / 32 ≤ s)
      (hj : cubeError M m x j (1 / 32) ω ≤ ε) : homogErrorS s 1 x j (b j) (σ j) ≤ ε :=
    (homogErrorS_antitone (by norm_num) hs 1 x j (b j) (σ j)).trans hj
  let w₀ := w i (by omega)
  let w₂ := w (i + 2) (by omega)
  let N := chainOscillation M m e n y (i + 2) ω
  let O := chainOscillation M m e n y i ω
  let E := affineExcess (P i) u
  have hN0 : 0 ≤ N := mul_nonneg (by positivity) (normalizedL2On_nonneg ..)
  have hEr := chainStep_crude M e n m y hy ω i hi
  obtain ⟨c, hc⟩ := TwoLevel.affineMinimizer_toLp (cube_isDomain x i) w₀.memL2
  let ξ := affineSlope (P i) (cube_isDomain x i) (w₀.memL2.toLp w₀.toFun)
  have hfit := chainStep_fit x i w₀ hc
  change vecNorm ξ ≤ 14 * O ∧ O ≤ E + vecNorm ξ at hfit
  constructor
  · intro hn
    let z := latticePt n (SecondOrder.soCentre n (i - 1) y)
    let Q := cube z (i - 3)
    have hnear : z ∈ cube x (i - 3) := by
      have hh := SecondOrder.sub_soCentre_mem (l := i - 1) (by omega : n + 2 ≤ i - 1) y
      have hh' : latticePt n (y - SecondOrder.soCentre n (i - 1) y) ∈
          openCubeSet (originCube d (i - 3)) := by
        rw [show i - 1 - 2 = i - 3 by omega] at hh
        exact hh
      rw [compare_mem_originCube] at hh'
      rw [compare_mem_cube]
      intro j
      have hcoord : latticePt n (y - SecondOrder.soCentre n (i - 1) y) j = x j - z j := by
        simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub, x, z, mul_sub]
      simpa only [hcoord, abs_sub_comm] using hh' j
    have hz : z ∈ cube x (i - 2) := compare_cube_mono x (by omega) hnear
    have hsmall : cube z (i - 2) ⊆ P i :=
      (compare_cube_mono z (by omega : i - 2 ≤ i - 1)).trans
        (LocalStability.loc_far_top_subset_child hz)
    have hQ : Q ⊆ P i := (compare_cube_mono z (by omega : i - 3 ≤ i - 2)).trans hsmall
    let X := Real.sqrt M.nu * Real.sqrt (volumeAverage (P i) fun p ↦ vecNormSq (w₀.grad p))
    have hX0 : 0 ≤ X := by dsimp [X]; positivity
    have hcc := hC x (i + 2) (b (i + 2)) (hb _ (by omega)) M.nu M.nu_pos (hsym _)
      (σ (i + 2)) (hσ _) w₂ (hweak _ (by omega))
    rw [show i + 2 - 2 = i by omega] at hcc
    let err := homogErrorS (1 / 8) 1 x (i + 2) (b (i + 2)) (σ (i + 2))
    change (Real.sqrt (σ (i + 2)))⁻¹ * X ≤ C * (1 + err) ^ 2 * N at hcc
    have herr0 : 0 ≤ err := homogErrorS_nonneg (by norm_num) ..
    have herr1 : err ≤ 1 := (hgood (i + 2) (1 / 8) (by norm_num) het).trans (hεle.trans hε₀one)
    have hcc' : (Real.sqrt (σ (i + 2)))⁻¹ * X ≤ 4 * (|C| + 1) * N := by
      refine hcc.trans ?_
      have hc' : C ≤ |C| + 1 := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
      have hs : (1 + err) ^ 2 ≤ 4 := by nlinarith only [herr0, herr1, mul_nonneg herr0 (sub_nonneg.mpr herr1)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (mul_comm _ _))) hN0
    have hsr : Real.sqrt (σ (i + 2)) ≤ 2 * Real.sqrt (σ i) := by
      refine (Real.sqrt_le_sqrt hσratio).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [(Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)]
    have hXi : (Real.sqrt (σ i))⁻¹ * X ≤ K * N := by
      have hp := Real.sqrt_pos.2 (hσ i)
      have hq := Real.sqrt_pos.2 (hσ (i + 2))
      rw [← div_eq_inv_mul, div_le_iff₀ hp]
      rw [← div_eq_inv_mul, div_le_iff₀ hq] at hcc'
      exact hcc'.trans ((mul_le_mul_of_nonneg_left hsr (by positivity)).trans_eq (by dsimp [K]; ring))
    obtain ⟨v, hv, v₀, hv₀, _⟩ := compare_exists_harmonic (by norm_num : (0 : ℝ) < 1) w₀
    simp only [one_smul] at hv
    have hvtr : ∃ t : H10Function (P i), t.toH1Function.toFun =ᵐ[volume.restrict (P i)]
        fun p ↦ v.toFun p - w₀.toFun p :=
      ⟨v₀, Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [hv₀ p]; ring⟩
    have hh := hH x i (b i) (hb _ (by omega)) M.nu M.nu_pos (hsym _) (σ i) (hσ _) w₀
      (hweak _ (by omega)) v hv hvtr z hQ
    have hg : volumeAverageVec Q w₀.grad = g i := by
      have hgrad := ae_restrict_of_ae_restrict_of_subset (hQ.trans (hP i (by omega))) hFgrad
      funext j
      change volumeAverage Q (fun p ↦ F.grad p j) = volumeAverage Q
        (fun p ↦ solutionGrad U (cube_isDomain 0 m) a ha e 0 p j)
      unfold volumeAverage
      rw [integral_congr_ae (hgrad.mono fun p hp ↦ congrFun hp j)]
    let err₁ := homogErrorS (1 / 16) 1 x i (b i) (σ i)
    let S := (3 : ℝ) ^ (-i) * normalizedL2On (P i) (fun p ↦ w₀.toFun p - v.toFun p)
    let T := vecNorm (g i - volumeAverageVec Q v.grad)
    change S + vecNorm (volumeAverageVec Q w₀.grad - volumeAverageVec Q v.grad) ≤
      H * err₁ * ((Real.sqrt (σ i))⁻¹ * X) at hh
    rw [hg] at hh
    have hST : S + T ≤ L * ε * N := by
      have hE0 : 0 ≤ err₁ := homogErrorS_nonneg (by norm_num) ..
      have hE1 : err₁ ≤ ε := hgood i (1 / 16) (by norm_num) hei
      have hY₀ : 0 ≤ (Real.sqrt (σ i))⁻¹ * X := by positivity
      have hH' : H ≤ |H| + 1 := (le_abs_self H).trans (le_add_of_nonneg_right zero_le_one)
      exact hh.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH' hE0) hY₀).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by positivity)) hXi hY₀ (by positivity))).trans_eq
          (by dsimp [L]; ring))
    have hSlope := hSlopeEstimate x z i hsmall w₀ v
      ((localBase_isWeaklyHarmonicOn_iff v).mpr hv) c ξ hc
    change vecNorm (volumeAverageVec Q v.grad - ξ) ≤ J * (E + S) at hSlope
    have htri : vecNorm ξ ≤ vecNorm (g i) + T + vecNorm (volumeAverageVec Q v.grad - ξ) := by
      have ht := TwoLevel.chain_vecNorm_add_le (g i - volumeAverageVec Q v.grad)
        (volumeAverageVec Q v.grad - ξ)
      rw [sub_add_sub_cancel] at ht
      have hn' := TwoLevel.chain_vecNorm_add_le (g i) (-(g i - ξ))
      rw [neg_sub, add_sub_cancel] at hn'
      have hneg : vecNorm (ξ - g i) = vecNorm (g i - ξ) := by
        rw [← neg_sub]
        rw [← neg_one_smul ℝ (g i - ξ), TwoLevel.chain_vecNorm_smul, abs_neg, abs_one, one_mul]
      rw [hneg] at hn'
      exact hn'.trans (by dsimp [T]; linarith only [ht])
    change O ≤ vecNorm (g i) + (1 + J) * E + ((1 + J) * L) * ε * N
    have hS0 : 0 ≤ S := mul_nonneg (by positivity) (normalizedL2On_nonneg ..)
    have hT0 : 0 ≤ T := vecNorm_nonneg _
    have hST' := mul_le_mul_of_nonneg_left hST (by positivity : 0 ≤ 1 + J)
    nlinarith only [hfit.2, htri, hSlope, hST', hS0, hT0, mul_nonneg hJ.le hT0]
  · have hh := hdecay x i (b i) (hb _ (by omega)) (σ i) (hσ _) w₀
      (hweak _ (by omega)) c ξ hc ε hε hεle hei
    change affineExcess (P (i - k)) u ≤ 1 / 16 * E + D * ε * (E + vecNorm ξ) at hh
    have haux : E + vecNorm ξ ≤ 15 * R * N := by
      change E ≤ O ∧ O ≤ R * N at hEr
      linarith only [hEr.1, hEr.2, hfit.1]
    exact hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left haux (by positivity))).trans_eq
      (by change _ = 1 / 16 * E + (D * 15 * R) * ε * N; ring))

end IntermittentField
