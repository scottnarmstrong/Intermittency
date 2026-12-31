module

public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.TwoLevel.Defs.Pythagoras
public import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Weighted.Affine.OneStep
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Weighted.TransferB.Fields
import IntermittentField.Exponents.Projections.Coefficients

/-! # Small excess in a good cell

The top errors give a contraction on concentric cubes for the actual
solution in Step 4 of Theorem 3.1, `05-lower.tex:38`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted DivergenceFormProcess.Decay
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem qilowC_top_error (M : ABKModel d) (ω : ℤ → ShellField d)
    {ε : ℝ} {b : ℕ} {l m r : ℤ} {z : Fin d → ℤ}
    (htop : LowTopErrors M ω ε b l z) (hr : r ∈ Finset.Icc (l + 2) (l + 2 + b)) (hrm : r ≤ m) :
    ∃ H : Mat d, matTranspose H = -H ∧
      homogErrorS (1 / 32) 1 (latticePt l z) r (fun x ↦ coeffField M.nu m ω x - H) (sigmaBar M r) ≤ ε := by
  let V := rotCube (1 : Mat d) (latticePt l z) r
  let H := volumeAverageMat V (fun x ↦ coeffField M.nu m ω x - coeffField M.nu r ω x)
  refine ⟨H, ?_, ?_⟩
  · apply matTranspose_volumeAverageMat_of_skew
    · exact (rotCube_isDomain (one_mem _) (latticePt l z) r).1.measurableSet
    · intro x _
      rw [coeffField_eq_add_shellBand M.nu ω r m x, add_sub_cancel_left]
      exact matTranspose_shellBand ω r m x
  · simpa only [pathError, pathCentre_empty] using htop r hr m hrm

/-- After choosing the comparison depth and a sufficiently small upper
bound on the top error, the excess on the window is at most `ε₁` times
the oscillation on the enlarged window. -/
theorem qilowC_actual_excess (d : ℕ) [NeZero d] {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ (b : ℕ) (εmax : ℝ), 4 ≤ b ∧ εmax ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) {m l : ℤ} {z : Fin d → ℤ} {ε : ℝ},
      l + 2 + b ≤ m → ε ∈ Set.Ioc 0 εmax → LowTopErrors M ω ε b l z →
      let x := latticePt l z
      let L := l + 2 + (b : ℤ)
      ∀ u : H1Function (cube x L), IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x L) u 0 →
      affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ≤
        ε₁ * cubeOscillation (cube x L) L u.toFun := by
  obtain ⟨k, hk, εstar, hs, _, C, hC, HC⟩ := exists_excessDecay_onestep d
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let θ : ℝ := 3 ^ (-((k : ℝ) / 4))
  have hθ : 0 < θ := Real.rpow_pos_of_pos three_pos _
  have hθ₁ : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by
      have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      exact neg_neg_of_pos (div_pos hk' (by norm_num)))
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (half_pos hε₁) hθ₁
  let N := max 1 N₀
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left ..)
  have hdec : θ ^ N ≤ ε₁ / 2 :=
    (pow_le_pow_of_le_one hθ.le hθ₁.le (le_max_right ..)).trans hN₀.le
  let b := N * k
  let D : ℝ := 14 * 3 ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  have hD : 0 < D := by dsimp [D]; positivity
  let εmax := min (1 / 4) (min εstar (ε₁ / (2 * N * C * D)))
  have hemax : 0 < εmax := lt_min (by norm_num) (lt_min hs (by positivity))
  refine ⟨b, εmax, ?_, ⟨hemax, min_le_left ..⟩, ?_⟩
  · exact hk.trans (by simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ N from hN))
  intro M ω m l z ε hLm hε htop x L u hu
  let O := cubeOscillation (cube x L) L u.toFun
  have hO : 0 ≤ O := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  let E (r : ℤ) := affineExcessScaled r (cube x r) u.toFun
  have hE (r : ℤ) : 0 ≤ E r := by
    rw [show E r = affineExcessScaled r (cube x r) u.toFun from rfl, ← chainA_affineExcess_cube]
    exact affineExcess_nonneg _ _
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (isBox_cube x L).affineDomain u.memL2
  have htopE : E L ≤ O := by
    have H := (two_pyth (isBox_cube x L) u.memL2 hc).1
    have hn := vecNormSq_nonneg (affineSlope (cube x L) (isBox_cube x L).affineDomain (u.memL2.toLp u.toFun))
    exact le_of_sq_le_sq (by change affineExcessScaled L (cube x L) u.toFun ^ 2 ≤ _; linarith only [H, hn]) hO
  have hstep (r : ℤ) (hr : r ∈ Finset.Icc (l + 2 + (k : ℤ)) L) :
      E (r - k) ≤ θ * E r + (C * ε * D) * O := by
    have hr' := Finset.mem_Icc.1 hr
    have hrm := hr'.2.trans hLm
    obtain ⟨H, hH, he⟩ := qilowC_top_error M ω htop (Finset.mem_Icc.2 ⟨by omega, hr'.2⟩) hrm
    let V := rotCube (1 : Mat d) x r
    have hV : V = cube x r := compare_rotCube_one x r
    have hsV : V ⊆ cube x L := hV ▸ chainA_cube_subset x hr'.2
    have hoV := (rotCube_isDomain (one_mem _) x r).1
    let v := u.restrict hoV hsV
    have hv := isDivFormWeakSolutionOn_restrict hoV hsV hu
    have hcv : cube x r = V := hV.symm
    have hell := hcv ▸ coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x r).2.1
    let ζ := affineSlope (cube x r) (isBox_cube x r).affineDomain
      ((u.memL2.mono_measure (Measure.restrict_mono (chainA_cube_subset x hr'.2) le_rfl)).toLp u.toFun)
    obtain ⟨a, ha⟩ := affineMinimizer_toLp (isBox_cube x r).affineDomain
      (u.memL2.mono_measure (Measure.restrict_mono (chainA_cube_subset x hr'.2) le_rfl))
    have haV : IsAffineMinimizer V v.toFun a ζ := hcv ▸ ha
    have hσ := (Annealed.sigmaBar M r).2
    have he' : _ ≤ εstar := he.trans (hε.2.trans ((min_le_right ..).trans (min_le_left ..)))
    have hh := HC 1 (one_mem _) x r _ hell H hH (sigmaBar M) hσ he'
      0 MemLp.zero v hv a ζ haV
    have hzero : sizeDelta (sigmaBar M) r (cube x r) (0 : Vec d → Vec d) = 0 := by
      simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
        (sizeDelta_smul (sigmaBar M) r (cube x r) 0 (0 : Vec d → Vec d))
    simp only [compare_rotCube_one, chainA_affineExcess_cube, hzero, add_zero] at hh
    let Z := homogErrorS (1 / 32) 1 x r (fun a ↦ coeffField M.nu m ω a - H) (sigmaBar M r)
    have hZ : 0 ≤ Z := homogErrorS_nonneg (by norm_num) ..
    have hcZ := mul_nonneg (zero_le_one.trans hC) (mul_nonneg hZ (slopeMagnitude_nonneg ζ))
    rw [← ENNReal.ofReal_mul hCpos.le] at hh
    change ENNReal.ofReal (E (r - k)) ≤ ENNReal.ofReal (θ * E r) +
      ENNReal.ofReal (C * (Z * slopeMagnitude ζ)) at hh
    rw [← ENNReal.ofReal_add (mul_nonneg hθ.le (hE r)) hcZ,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hθ.le (hE r)) hcZ)] at hh
    have hζ := FirstOrder.osa_vecNorm_affineSlope_le x r
      (u.memL2.mono_measure (Measure.restrict_mono (chainA_cube_subset x hr'.2) le_rfl))
    have hosc := LocalStability.collar_cubeOscillation_le (chainA_cube_subset x hr'.2) u.memL2
    have hdepth : (L : ℝ) - (r : ℝ) ≤ b := by
      exact_mod_cast (show L - r ≤ (b : ℤ) by dsimp [L]; omega)
    rw [slopeMagnitude, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg ζ)] at hh
    have hslope : vecNorm ζ ≤ D * O := by
      have hpow : (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((L : ℝ) - r)) ≤
          3 ^ ((1 + (d : ℝ) / 2) * (b : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hdepth (by positivity))
      calc
        _ ≤ 14 * cubeOscillation (cube x r) r u.toFun := hζ
        _ ≤ 14 * ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ)) * O) :=
          mul_le_mul_of_nonneg_left (hosc.trans (mul_le_mul_of_nonneg_right hpow hO)) (by norm_num)
        _ = _ := by dsimp [D]; ring
    refine hh.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ C * (ε * (D * O)) := mul_le_mul_of_nonneg_left
        (mul_le_mul he hslope (vecNorm_nonneg _) hε.1.le) hCpos.le
      _ = _ := by ring
  have hεpos : 0 < ε := hε.1
  have hiter (j : ℕ) (hj : j ≤ N) :
      E (L - (j : ℤ) * k) ≤ θ ^ j * O + (j : ℝ) * (C * ε * D) * O := by
    induction j with
    | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul, add_zero] using htopE
    | succ j ih =>
      have hN' : ((j + 1 : ℕ) : ℤ) * (k : ℤ) ≤ (b : ℤ) := by
        exact_mod_cast (Nat.mul_le_mul_right k hj : (j + 1) * k ≤ b)
      have hr : L - (j : ℤ) * k ∈ Finset.Icc (l + 2 + (k : ℤ)) L := by
        push_cast at hN'
        rw [add_mul, one_mul] at hN'
        exact Finset.mem_Icc.2 ⟨by dsimp [L]; omega, sub_le_self _ (by positivity)⟩
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, ← sub_sub, pow_succ]
      refine (hstep _ hr).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hθ.le) le_rfl).trans ?_)
      have ht : θ * ((j : ℝ) * (C * ε * D) * O) ≤ (j : ℝ) * (C * ε * D) * O :=
        mul_le_of_le_one_left (by positivity : 0 ≤ (j : ℝ) * (C * ε * D) * O) hθ₁.le
      linarith only [ht, show θ * (θ ^ j * O) = θ ^ j * θ * O by ring]
  have hL : L - (N : ℤ) * k = l + 2 := by simp [L, b, Nat.cast_mul]
  have hfin := hiter N le_rfl
  rw [hL] at hfin
  have hsmall : (N : ℝ) * (C * ε * D) ≤ ε₁ / 2 := by
    have hsε : ε ≤ ε₁ / (2 * N * C * D) := hε.2.trans ((min_le_right ..).trans (min_le_right ..))
    have h' := (le_div_iff₀ (show 0 < 2 * (N : ℝ) * C * D by positivity)).1 hsε
    linarith only [h', show ε * (2 * (N : ℝ) * C * D) = 2 * ((N : ℝ) * (C * ε * D)) by ring]
  exact hfin.trans ((add_le_add (mul_le_mul_of_nonneg_right hdec hO)
    (mul_le_mul_of_nonneg_right hsmall hO)).trans_eq (by ring))

/-- The good top errors bound the enlarged-window oscillation by its
energy and bound the cell energy by the affine fit on the inner window. -/
theorem qilowC_local_energy (d : ℕ) [NeZero d] :
    ∃ B Cc : ℝ, 0 < B ∧ 0 < Cc ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) {m l : ℤ} {b : ℕ} {z : Fin d → ℤ} {ε : ℝ},
      l + 2 + b ≤ m → ε ≤ 1 → LowTopErrors M ω ε b l z →
      let x := latticePt l z
      let L := l + 2 + (b : ℤ)
      let V := cube x L
      let W := cube x (l + 2)
      ∀ u : H1Function V, IsDivFormWeakSolutionOn (coeffField M.nu m ω) V u 0 →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer W u.toFun c ζ →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M L →
      sigmaBar M (l + 2) * cubeOscillation V L u.toFun ^ 2 ≤
        B * (M.nu * volumeAverage V (fun p ↦ vecNormSq (u.grad p))) ∧
      M.nu * volumeAverage (cube x l) (fun p ↦ vecNormSq (u.grad p)) ≤
        16 * Cc * sigmaBar M (l + 2) *
          (vecNormSq ζ / 12 + affineExcessScaled (l + 2) W u.toFun ^ 2) := by
  obtain ⟨Co, hCo, HO⟩ := IntermittentField.exproj_osc (d := d)
  obtain ⟨Cc, hCc, HC⟩ := IntermittentField.exproj_cacc (d := d)
  refine ⟨8 * Co, Cc, by positivity, hCc, ?_⟩
  intro M ω m l b z ε hLm hε ht x L V W u hu c ζ hζ hσ
  let a := coeffField M.nu m ω
  have hdata (r : ℤ) (hr : r ∈ Finset.Icc (l + 2) L) :
      ∃ (H : Mat d) (v : H1Function (rotCube 1 x r)),
        matTranspose H = -H ∧ IsUniformlyElliptic (rotCube 1 x r) a ∧
        1 + homogErrorS (1 / 32) 1 x r (fun p ↦ a p - H) (sigmaBar M r) ≤ 2 ∧
        IsDivFormWeakSolutionOn a (rotCube 1 x r) v 0 ∧ v.toFun = u.toFun ∧ v.grad = u.grad := by
    have hrL := (Finset.mem_Icc.1 hr).2
    obtain ⟨H, hH, he⟩ := qilowC_top_error M ω ht hr (hrL.trans hLm)
    have hsub : rotCube 1 x r ⊆ V := by
      rw [compare_rotCube_one]
      exact chainA_cube_subset x hrL
    have hopen := (rotCube_isDomain (one_mem _) x r).1
    refine ⟨H, u.restrict hopen hsub, hH, ?_, ?_,
      isDivFormWeakSolutionOn_restrict hopen hsub hu, rfl, rfl⟩
    · rw [compare_rotCube_one]
      exact coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x r).2.1
    · linarith only [he.trans hε]
  have hle : l + 2 ≤ L := by dsimp [L]; omega
  obtain ⟨H, v, hH, ha, he, hv, hfun, hgrad⟩ := hdata L (Finset.mem_Icc.2 ⟨hle, le_rfl⟩)
  have ho := HO x L a ha M.nu M.nu_pos
    (Filter.Eventually.of_forall (FirstOrder.osa_symmPart_coeffField M.nu m ω)) H hH
    (sigmaBar M L) 2 (Annealed.sigmaBar M L).2 he v hv
  simp only [compare_rotCube_one, hfun, hgrad] at ho
  constructor
  · calc
      _ ≤ (2 * sigmaBar M L) * cubeOscillation V L u.toFun ^ 2 :=
        mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
      _ = 2 * (sigmaBar M L * cubeOscillation V L u.toFun ^ 2) := by ring
      _ ≤ 2 * (Co * (2 : ℝ) ^ 2 * (M.nu * volumeAverage V (fun p ↦ vecNormSq (u.grad p)))) :=
        mul_le_mul_of_nonneg_left ho (by norm_num)
      _ = _ := by ring
  obtain ⟨H, v, hH, ha, he, hv, hfun, hgrad⟩ := hdata (l + 2) (Finset.mem_Icc.2 ⟨le_rfl, hle⟩)
  have hcc := HC x (l + 2) a ha M.nu M.nu_pos
    (Filter.Eventually.of_forall (FirstOrder.osa_symmPart_coeffField M.nu m ω)) H hH
    (sigmaBar M (l + 2)) 2 (Annealed.sigmaBar M (l + 2)).2 he v hv x (by simp; positivity)
  simp only [compare_rotCube_one, hfun, hgrad, show l + 2 - 2 = l by omega] at hcc
  have hF := u.memL2.mono_measure (Measure.restrict_mono (chainA_cube_subset x hle) le_rfl)
  have hp := (two_pyth (isBox_cube x (l + 2)) hF hζ).2
  refine hcc.trans ?_
  rw [show (Cc * (2 : ℝ) ^ 4) = 16 * Cc by ring, add_comm (vecNormSq ζ / 12)]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) (Annealed.sigmaBar M (l + 2)).2.le)

end QuenchedIntermittency
