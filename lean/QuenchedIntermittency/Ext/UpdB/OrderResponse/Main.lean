module

public import AnomalousScaling.Prelim.HomogDet.Transport
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Common.SubGaussian.Basic
import QuenchedIntermittency.Ext.UpdB.OrderResponse.LowModes
import QuenchedIntermittency.Ext.UpdB.OrderResponse.Readout
import QuenchedIntermittency.Ext.UpdB.OrderResponse.ShellEnergy
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Shared.WindowCoord
import AnomalousScaling.Prelim.Pullback.Solution
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The response to one shell

Step 5b of Section 11, `sections/12-order.tex:145–151`. The finite low-frequency response is
controlled by shell concentration. The normalized gradient Bessel bound controls the remaining
frequencies using the spatial energy of the shell. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.SubGaussian AnomalousScaling.TwoLevel SpontaneousStochasticity.Cellpair
open scoped ENNReal InnerProductSpace

namespace QuenchedIntermittency

private theorem shellResponse_scaleFactor (d : ℕ) (hd : 2 ≤ d) (k l : ℤ) (m : ℕ)
    (hm : (m : ℤ) = l - k) :
    (3 : ℝ) ^ ((k : ℝ) * d / 2) *
      Real.sqrt ((3 : ℝ) ^ d * ((m : ℝ) + 1) * ((3 : ℝ) ^ m) ^ (d - 2)) /
        Real.sqrt (((3 : ℝ) ^ l) ^ d) =
      Real.sqrt ((3 : ℝ) ^ d) * Real.sqrt ((m : ℝ) + 1) / (3 : ℝ) ^ m := by
  let R : ℝ := (3 : ℝ) ^ l
  let r : ℝ := (3 : ℝ) ^ k
  let N : ℝ := (3 : ℝ) ^ m
  have hN : 0 < N := by dsimp only [N]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hRN : R = r * N := by
    dsimp only [R, r, N]
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      show k + (m : ℤ) = l by omega]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  have hpow : ((3 : ℝ) ^ ((k : ℝ) * d / 2)) ^ 2 = r ^ d := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    push_cast
    rw [show (k : ℝ) * d / 2 * 2 = k * d by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_intCast, Real.rpow_natCast]
  change ((3 : ℝ) ^ ((k : ℝ) * d / 2) *
    Real.sqrt (3 ^ d * ((m : ℝ) + 1) * N ^ (d - 2)) / Real.sqrt (R ^ d)) ^ 2 = _
  rw [div_pow, mul_pow, hpow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  change r ^ d * (3 ^ d * ((m : ℝ) + 1) * N ^ (d - 2)) / R ^ d =
    3 ^ d * ((m : ℝ) + 1) / N ^ 2
  rw [hRN, mul_pow, show N ^ d = N ^ (d - 2) * N ^ 2 by rw [← pow_add]; congr 1; omega]
  field_simp

private theorem shellResponse_cutoff {d : ℕ} (Q : TriadicCube d) (m : ℕ)
    (i : CellpairSineIndex d) (hi : i ∉ qordFrequencyBox (3 ^ m)) :
    ((3 : ℝ) ^ m) ^ 2 / (cubeScaleFactor Q) ^ 2 ≤
      cellpairDirichletEigenvalue (cubeScaleFactor Q) i.val := by
  obtain ⟨p, hp⟩ : ∃ p, (3 : ℕ) ^ m < i.val p := by
    simpa only [qord_mem_frequencyBox, not_forall, not_le] using hi
  have hp' : (3 : ℝ) ^ m ≤ (i.val p : ℝ) := by exact_mod_cast hp.le
  have hs : ((3 : ℝ) ^ m) ^ 2 ≤ ∑ q, (i.val q : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hp' 2).trans
      (Finset.single_le_sum (f := fun q ↦ (i.val q : ℝ) ^ 2) (fun q _ ↦ sq_nonneg _) (Finset.mem_univ _))
  have hπ : 1 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  exact div_le_div_of_nonneg_right
    (hs.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun q _ ↦ sq_nonneg (i.val q : ℝ)) hπ))
    (sq_nonneg _)

/-- Step 5b (`12-order.tex:145–151`). The oscillation of the zero-trace Dirichlet response to
(\mathbf j_k\xi) in a cube of scale (l \ge k) has sub-Gaussian scale at most (C(d)\,3^{\gamma
k}(1+\sqrt{l-k})3^{k-l}). -/
theorem qordShellResponse (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      IsRotationInvariant M →
      ∀ (x : Vec d) (k l : ℤ), k ≤ l → ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∀ w : (ℤ → ShellField d) → H10Function (cube x l),
      (∀ ω, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l)
        (w ω).toH1Function (fun z ↦ matVecMul (ω k z) ξ)) →
      let Y := fun ω ↦ cubeOscillation (cube x l) l (w ω).toH1Function.toFun
      AEStronglyMeasurable Y M.P.toMeasure ∧
        psi2Norm Y M.P.toMeasure ≤ ENNReal.ofReal
          (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (1 + Real.sqrt ((l : ℝ) - k)) * (3 : ℝ) ^ (k - l)) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hlow⟩ := qordShellLowModes hd
  obtain ⟨_, _, hmode⟩ := qordShellModeResponse (d := d)
  let K := C * Real.sqrt ((3 : ℝ) ^ d) + 2
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro M γ cstar hM hRot x k l hk ξ hξ
  rw [← compare_rotCube_one x l]
  intro w hw Y
  let Q := originCube d l
  let U := openCubeSet Q
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  let v (ω : ℤ → ShellField d) := H10Function.rigidPull hI x l (w ω)
  have ht : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have hv (ω : ℤ → ShellField d) :
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U
        (v ω).toH1Function (fun z ↦ matVecMul (ω k (z + x)) ξ) := by
    have ha : rigidPull (1 : Mat d) x (fun _ ↦ (1 : Mat d)) = fun _ ↦ 1 := by
      funext z
      simp only [rigidPull, ht, Matrix.mul_one]
    have hg : rigidPullVec (1 : Mat d) x (fun z ↦ matVecMul (ω k z) ξ) =
        fun z ↦ matVecMul (ω k (z + x)) ξ := by
      funext z
      simp only [rigidPullVec, ht, matVecMul_one]
    have h := isDivFormWeakSolutionOn_rigidPull hI (hw ω)
    rw [ha, hg] at h
    simpa only [v, H10Function.rigidPull_toH1Function] using h
  have hpre : U = (fun q ↦ matVecMul (1 : Mat d) (q + x)) ⁻¹' rotCube (1 : Mat d) x l := by
    exact (cube_zero_eq l).symm.trans (cube_zero_eq_preimage_rotCube hI x l)
  have hY (ω : ℤ → ShellField d) :
      Y ω = cubeOscillation U l (v ω).toH1Function.toFun := by
    have hfun : (fun p ↦ (v ω).toH1Function.toFun (windowCoord 1 x p)) = (w ω).toH1Function.toFun := by
      funext p
      rw [show v ω = H10Function.rigidPull hI x l (w ω) from rfl, H10Function.rigidPull_toH1Function,
        H1Function.rigidPull_toFun, motion_windowCoord hI]
    have h := cubeOscillation_windowCoord hI hpre l (v ω).toH1Function.toFun
    rw [hfun] at h
    exact h
  have hread := qordResponseOscillation Q l v fun i ↦ (hmode M γ cstar hM hRot k ξ x hξ Q v hv i).1
  have hYm : AEStronglyMeasurable Y M.P.toMeasure := by
    rw [funext hY]
    exact hread.1.aestronglyMeasurable
  refine ⟨hYm, ?_⟩
  let m := (l - k).toNat
  have hm : (m : ℤ) = l - k := Int.toNat_of_nonneg (sub_nonneg.2 hk)
  let R := cubeScaleFactor Q
  let N : ℝ := (3 : ℝ) ^ m
  let W := Real.sqrt (volume U).toReal
  have hRz : R = (3 : ℝ) ^ l := cubeScaleFactor_originCube l
  have hR : 0 < R := by rw [hRz]; positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  have hvol : (volume U).toReal = R ^ d := by
    rw [volume_openCubeSet_toReal, cubeVolume_eq_scaleFactor_pow]
  have hV : 0 < (volume U).toReal := by rw [hvol]; positivity
  have hW : 0 < W := Real.sqrt_pos.2 hV
  let B := R⁻¹ / W
  let s := qordFrequencyBox (d := d) (3 ^ m)
  let L (ω : ℤ → ShellField d) := Real.sqrt (∑ i ∈ s,
    ⟪cellpairSineLp Q i, (v ω).toH1Function.toScalarL2⟫_ℝ ^ 2)
  let E (ω : ℤ → ShellField d) := normalizedL2On U (fun z ↦ matrixOperatorNorm (ω k (z + x)))
  let H := (R * W / N) • E
  have hLE := hlow M γ cstar hM hRot k ξ x hξ Q v hv m
  have hEP := qordShellEnergy M k x (measurableSet_openCubeSet Q)
    (isBounded_openCubeSet Q) (by intro h; rw [h, ENNReal.toReal_zero] at hV; exact hV.false)
  have hdom (ω : ℤ → ShellField d) : |Y ω| ≤ B * (L ω + H ω) := by
    have h := hread.2 ω
    change |cubeOscillation U l (v ω).toH1Function.toFun| ≤ (3 : ℝ) ^ (-l) * (_ / W) at h
    rw [← hY ω, zpow_neg, ← hRz] at h
    refine h.trans ?_
    change R⁻¹ * (‖(v ω).toH1Function.toScalarL2‖ / W) ≤ (R⁻¹ / W) * (L ω + H ω)
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hW.le
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR.le)
    have hgrad := qordResponseGradientLe (measurableSet_openCubeSet Q) (isBounded_openCubeSet Q)
      hV (ω k) x ξ hξ (v ω) (hv ω)
    have hcut := qordSineCutoff Q (v ω) s (N ^ 2 / R ^ 2) (by positivity)
      (fun i hi ↦ shellResponse_cutoff Q m i hi)
    have hL : 0 ≤ L ω := Real.sqrt_nonneg _
    have hH : 0 ≤ H ω := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    refine le_of_sq_le_sq ?_ (add_nonneg hL hH)
    calc
      _ ≤ (L ω) ^ 2 + (N ^ 2 / R ^ 2)⁻¹ * ‖(v ω).toH1Function.gradToHilbertVectorL2‖ ^ 2 := by
        dsimp only [L]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hcut
      _ ≤ (L ω) ^ 2 + (H ω) ^ 2 := by
        apply add_le_add_right
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad 2) (by positivity)).trans_eq ?_
        change (N ^ 2 / R ^ 2)⁻¹ * (W * E ω) ^ 2 = (R * W / N * E ω) ^ 2
        rw [inv_div]
        field_simp
      _ ≤ _ := by nlinarith only [mul_nonneg hL hH]
  have hψ := psi2Norm_mono_ae (μ := M.P.toMeasure) (X := Y)
    (Y := fun ω ↦ B • (L ω + H ω)) (.of_forall fun ω ↦ by
      have hnonneg : 0 ≤ B * (L ω + H ω) :=
        mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)))
      change ‖Y ω‖ ≤ ‖B * (L ω + H ω)‖
      rw [Real.norm_eq_abs (Y ω), Real.norm_of_nonneg hnonneg]
      exact hdom ω)
  rw [psi2Norm_const_smul, abs_of_pos (by dsimp only [B]; positivity)] at hψ
  have hH : psi2Norm H M.P.toMeasure ≤ ENNReal.ofReal (R * W / N * (2 * (3 : ℝ) ^ (γ * (k : ℝ)))) := by
    change psi2Norm (fun ω ↦ (R * W / N) • E ω) M.P.toMeasure ≤ _
    rw [psi2Norm_const_smul, abs_of_pos (by positivity : 0 < R * W / N), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (by simpa only [hM.1] using hEP.2) _
  let D := C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) *
    R * Real.sqrt ((3 : ℝ) ^ d * ((m : ℝ) + 1) * N ^ (d - 2))
  let J := R * W / N * (2 * (3 : ℝ) ^ (γ * (k : ℝ)))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hLH : psi2Norm (fun ω ↦ L ω + H ω) M.P.toMeasure ≤ ENNReal.ofReal (D + J) :=
    (psi2Norm_add_le hLE.1.aestronglyMeasurable).trans
      ((add_le_add hLE.2 hH).trans_eq (ENNReal.ofReal_add hD hJ).symm)
  refine (hψ.trans (mul_le_mul_right hLH _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B)]
  apply ENNReal.ofReal_le_ofReal
  have hdepth : (m : ℝ) = (l : ℝ) - k := by exact_mod_cast hm
  have hinvN : N⁻¹ = (3 : ℝ) ^ (k - l) := by
    dsimp only [N]
    rw [← zpow_natCast, ← zpow_neg, show -(m : ℤ) = k - l by omega]
  have hBD : B * D =
      C * (3 : ℝ) ^ (γ * (k : ℝ)) * Real.sqrt ((3 : ℝ) ^ d) *
        Real.sqrt ((m : ℝ) + 1) / N := by
    have hscale := shellResponse_scaleFactor d hd k l m hm
    have hWz : W = Real.sqrt (((3 : ℝ) ^ l) ^ d) := by dsimp only [W]; rw [hvol, hRz]
    rw [← hWz] at hscale
    dsimp only [B, D]
    calc
      _ = C * (3 : ℝ) ^ (γ * (k : ℝ)) *
          ((3 : ℝ) ^ ((k : ℝ) * d / 2) *
            Real.sqrt ((3 : ℝ) ^ d * ((m : ℝ) + 1) * N ^ (d - 2)) / W) := by
        field_simp
      _ = _ := by rw [hscale]; ring
  have hBJ : B * J = 2 * (3 : ℝ) ^ (γ * (k : ℝ)) / N := by
    dsimp only [B, J]
    field_simp
  have hm₀ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hsqrt : Real.sqrt ((m : ℝ) + 1) ≤ 1 + Real.sqrt (m : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [Real.sq_sqrt hm₀, Real.sqrt_nonneg (m : ℝ)]
  rw [mul_add, hBD, hBJ, ← hdepth, ← hinvN]
  dsimp only [K]
  rw [← div_eq_mul_inv, ← add_div]
  apply div_le_div_of_nonneg_right _ hN.le
  have h₁ := mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ C * (3 : ℝ) ^ (γ * (k : ℝ)) * Real.sqrt ((3 : ℝ) ^ d) by positivity)
  nlinarith only [h₁, mul_nonneg (show 0 ≤ 2 * (3 : ℝ) ^ (γ * (k : ℝ)) by positivity) (Real.sqrt_nonneg (m : ℝ))]

end QuenchedIntermittency
