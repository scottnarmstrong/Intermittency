module

public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
import QuenchedIntermittency.Separation.Growth.Errors.Dilution
public import QuenchedIntermittency.Separation.Background.Errors.Good
import QuenchedIntermittency.Separation.Background.Errors.Event
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.LocalStability.Modified34.Modified
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.ShellFields
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.RegAB.PathCoefficients
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.Weighted
import AnomalousScaling.Prelim.Shared.CubeFamily
import AnomalousScaling.Root.Defs.Sigma

/-! # Intermediate-scale estimate for Proposition 10.3, Step 1(i) -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.Prelim
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

private theorem qigrowA_recenter [NeZero d] {a : CoeffField d} {i : ℤ}
    (ha : IsUniformlyElliptic (rotCube 1 0 i) a) {H : Mat d}
    (hH : matTranspose H = -H) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hratio : |σ' / σ - 1| ≤ 1 / 4) (hsize : σ⁻¹ * matrixOperatorNorm H ≤ 1 / 4) :
    homogErrorS (1 / 64) 1 0 i (fun x ↦ a x + H) σ' ≤
      4 * homogErrorS (1 / 64) 1 0 i a σ + 3 * (σ⁻¹ * matrixOperatorNorm H + |σ' / σ - 1|) := by
  have ht : (0 : ℝ) < 1 / 64 := by norm_num
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  let : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) 0 i)) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain hR 0 i).2.1.measure_lt_top.ne
  have hsub : ∀ k, ∀ Q ∈ subcubeFamily (1 : Mat d) 0 i k, Q ⊆ rotCube 1 0 i := by
    intro k Q hQ
    unfold subcubeFamily at hQ
    split_ifs at hQ with hk
    · obtain ⟨z, hz, rfl⟩ := hQ
      exact perturb_subcube_subset 1 0 hk hz
    · exact hQ.elim
  have h := familyError_add_constant_skew ha (foFamily_isWeighted ht 0 i) hsub hH hσ hσ' le_rfl hratio
  rw [(foScaleWeight_hasSum ht i).tsum_eq, ← homogErrorS_eq_familyError hR ha ht hσ,
    ← homogErrorS_eq_familyError hR (ha.add_constant_skew hH) ht hσ', Real.sqrt_one, one_mul] at h
  have hr : Real.sqrt (5 : ℝ) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hD : 0 ≤ σ⁻¹ * matrixOperatorNorm H := mul_nonneg (inv_nonneg.mpr hσ.le)
    (matrixOperatorNorm_nonneg _)
  have hc : Real.sqrt 5 * (1 + σ⁻¹ * matrixOperatorNorm H) ≤ 4 := by
    calc
      _ ≤ 3 * (1 + σ⁻¹ * matrixOperatorNorm H) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ _ := by linarith only [hsize]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hc (homogErrorS_nonneg ht ..))
    (by linarith only [mul_le_mul_of_nonneg_right hr hD, abs_nonneg (σ' / σ - 1)]))

/-- The recentered cutoff field with a finite prefix of shifts is uniformly
elliptic on every rotated cube. -/
theorem qigrowA_shifted_elliptic (ν : ℝ) (hν : 0 < ν)
    (ω : ℤ → ShellField d) (i m : ℤ) (γ : ℝ) (f : ShellField d) (K : ℝ) (I : Finset ℤ)
    (R : Mat d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℤ) :
    IsUniformlyElliptic (rotCube R x r) (fun u ↦ qibTilde ν ω m i u +
      qigrowA_shiftSum γ f K I u) := by
  let U := rotCube R x r
  let H := volumeAverageMat (cube (0 : Vec d) i)
    (fun z ↦ coeffField ν m ω z - coeffField ν i ω z)
  have hH : matTranspose H = -H := by
    refine Weighted.matTranspose_volumeAverageMat_of_skew (cube_isDomain (0 : Vec d) i).1.measurableSet
      fun z _ ↦ ?_
    ext a b
    change coeffField ν m ω z b a - coeffField ν i ω z b a =
      -(coeffField ν m ω z a b - coeffField ν i ω z a b)
    linarith only [coeffField_add_swap ν m ω z a b, coeffField_add_swap ν i ω z a b]
  have hb : Bornology.IsBounded U := (rotCube_isDomain hR x r).2.1
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hF := (LocalStability.locEst_isSkewW2Infty_sum (qicm_shellShift γ f K I) I
    (isOpenBoundedConvexDomain_rotCube hR x r).2.2 hb).1
  have ha := (regularity_cutoff_add_skew_elliptic hR x r hν m ω hF).add_constant_skew
    (show matTranspose (-H) = -(-H) by rw [show matTranspose (-H) = -(matTranspose H) from Matrix.transpose_neg H, hH])
  convert ha using 2
  rename_i u
  change coeffField ν m ω u - H + qigrowA_shiftSum γ f K I u =
    coeffField ν m ω u + qigrowA_shiftSum γ f K I u + -H
  abel

/-- Step 1(i) of Proposition 10.3. A supported prefix on the good
background obeys intermediate-scale decay at the fixed exponent 1/64. -/
theorem qigrowA_intermediate [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ D : ℕ, ∃ C_D γ₀ : ℝ, 0 < C_D ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ {n i r m : ℤ}, n ≤ i → i ≤ r → r ≤ m → r - i ≤ D →
      (∀ k ≤ m + qibDs d, QibYBound M ω T n k) →
      ∀ (f : ShellField d) (K : ℝ) (I : Finset ℤ) (r₀ : ℤ),
      tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) →
      (∀ k ∈ I, k + r₀ + 2 ≤ i) →
      qigrowA_prefixError M ω m r γ f K I ≤ C_D * Real.sqrt γ +
        C₁ * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i)) * qigrowA_prefixError M ω m i γ f K I := by
  obtain ⟨C, hC, hDil⟩ := qigrowA_dilution hd
  obtain ⟨B, γb, hB, hγb, hBack⟩ := qibackA_event d hd cstar hcstar T hT
  obtain ⟨Cs, γs, hCs, hγs, hSig⟩ := Root.sigmaBar_root_bounds d hcstar
  refine ⟨4 * C, by linarith only [hC], fun D ↦ ?_⟩
  let A := Real.sqrt T * (3 : ℝ) ^ (qibS * ((D : ℝ) + 1) / 2)
  let P := (3 : ℝ) ^ (D : ℝ)
  let U := 2 * (Real.sqrt cstar)⁻¹
  let Hbound := U * A * P * (D + 2 + 3 * Real.sqrt d)
  let Sbound := Cs * (D + 16) * P
  have hA : 0 < A := mul_pos (Real.sqrt_pos.2 (by linarith only [hT])) (Real.rpow_pos_of_pos three_pos _)
  have hP : 0 < P := Real.rpow_pos_of_pos three_pos _
  have hU : 0 < U := by dsimp [U]; positivity
  have hHbound : 0 < Hbound := by dsimp only [Hbound]; positivity
  have hSbound : 0 < Sbound := by
    have : 0 < Cs := by linarith only [hCs]
    dsimp only [Sbound]
    positivity
  let L := 2 * Hbound + Sbound
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨C * (B + 3 * L), min (min γb γs) (min (1 / 2) ((4 * L)⁻¹ ^ 2)),
    mul_pos (by linarith only [hC]) (by linarith only [hB, hL]),
    lt_min (lt_min hγb hγs) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro γ M hM hγ ω hω n i r m hni hir hrm hDr hY f K I r₀ hsupp hI
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hcuts := le_min_iff.mp hγ
  have hγc := le_min_iff.mp hcuts.2
  have hγ1 : γ ≤ 1 := hγc.1.trans (by norm_num)
  have hroot : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hγroot : γ ≤ Real.sqrt γ := by
    calc γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ0.le).symm
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) hroot
  have hsmall : L * Real.sqrt γ ≤ 1 / 4 := by
    have hh := Real.sqrt_le_sqrt hγc.2
    rw [Real.sqrt_sq (by positivity : 0 ≤ (4 * L)⁻¹)] at hh
    calc
      _ ≤ L * (4 * L)⁻¹ := mul_le_mul_of_nonneg_left hh hL.le
      _ = _ := by field_simp
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hsigma := hSig M hM.2.1 (hM.1.symm ▸ hcuts.1.trans (min_le_right _ _)) i r hir
  have hinv : (sigmaBar M i)⁻¹ ≤ U * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (i : ℝ))) := by
    have h := hsigma.1
    rw [hM.1] at h
    rw [Real.rpow_neg three_pos.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos three_pos _)).2 h
  have hratio : |sigmaBar M r / sigmaBar M i - 1| ≤ Sbound * Real.sqrt γ := by
    have hh := hsigma.2.2.2
    rw [hM.1] at hh
    have hgap : (r : ℝ) - i ≤ D := by exact_mod_cast hDr
    have hgap0 : 0 ≤ (r : ℝ) - i := sub_nonneg.mpr (Int.cast_le.mpr hir)
    have hpow : (3 : ℝ) ^ (γ * ((r : ℝ) - i)) ≤ P :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_of_le_one_left hgap0 hγ1).trans hgap)
    have hc : γ * ((r : ℝ) - i + |Real.log γ| ^ 2) ≤ (D + 16) * Real.sqrt γ := by
      rw [mul_add, add_mul]
      exact add_le_add ((mul_le_mul hγroot hgap hgap0 (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
        (AnomalousScaling.LocalStability.modified_gamma_log_le hγ0 hγ1)
    have hCs0 : 0 ≤ Cs := (zero_le_one.trans hCs)
    calc
      _ ≤ _ := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
      _ ≤ Cs * ((D + 16) * Real.sqrt γ) * P :=
        by
          rw [mul_assoc Cs γ]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc hCs0) hpow (by positivity) (by positivity)
      _ = _ := by dsimp only [Sbound]; ring
  let H (j : ℤ) := countH ω (cube (0 : Vec d) i) (cube 0 j) i j m
  have hH (j : ℤ) (hij : i ≤ j) (hjr : j ≤ r) :
      (sigmaBar M i)⁻¹ * matrixOperatorNorm (H j) ≤ Hbound * Real.sqrt γ := by
    have hζ (k : ℤ) (hk : i - 1 ≤ k) : qibZetaBound T j k ≤ A := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hd' : (j : ℝ) - k ≤ (D : ℝ) + 1 := by exact_mod_cast (show j - k ≤ (D : ℤ) + 1 by omega)
      have hm : max ((j : ℝ) - k) 0 ≤ (D : ℝ) + 1 := max_le hd' (by positivity)
      unfold qibS
      linarith only [hm]
    have hZ := qibackA_shellBound M ω (zero_le_one.trans hT) (hni.trans hij)
      (hjr.trans hrm) hY
    rw [hM.1] at hZ
    have hbnd := qibackA_H_size hγ0.le hγc.1 hU.le ω hA.le
      (fun k ↦ show 0 ≤ qibZetaBound T j k by unfold qibZetaBound; positivity) hζ hij
      (hjr.trans hrm) (compare_cube_mono 0 hij) hZ hinv
    rw [matrixNorm_eq_matrixOperatorNorm] at hbnd
    have hj0 : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (Int.cast_le.mpr hij)
    have hjD : (j : ℝ) - i ≤ D := by exact_mod_cast (show j - i ≤ (D : ℤ) by omega)
    have hp : (3 : ℝ) ^ (γ * ((j : ℝ) - i)) ≤ P :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_of_le_one_left hj0 hγ1).trans hjD)
    refine hbnd.trans ?_
    dsimp only [Hbound]
    calc
      _ ≤ U * Real.sqrt γ * A * P * (D + 2 + 3 * Real.sqrt d) := by
        gcongr
      _ = _ := by ring
  let S := H r - H i
  have hSkew : matTranspose S = -S := by
    change (H r - H i).transpose = -(H r - H i)
    rw [Matrix.transpose_sub, show (H r).transpose = -(H r) from matTranspose_countH ..,
      show (H i).transpose = -(H i) from matTranspose_countH ..]
    abel
  have hnorm : (sigmaBar M i)⁻¹ * matrixOperatorNorm S ≤ 2 * Hbound * Real.sqrt γ := by
    have hh : matrixOperatorNorm S ≤ matrixOperatorNorm (H r) + matrixOperatorNorm (H i) := by
      simp only [S, matrixOperatorNorm_eq_norm_countOpCLM, map_sub]
      exact norm_sub_le _ _
    have ht := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (hσ i).le)
    rw [mul_add] at ht
    exact ht.trans (by linarith only [hH r hir le_rfl, hH i le_rfl hir])
  have htotal : (sigmaBar M i)⁻¹ * matrixOperatorNorm S +
      |sigmaBar M r / sigmaBar M i - 1| ≤ L * Real.sqrt γ := by
    dsimp only [L]; rw [add_mul]; exact add_le_add hnorm hratio
  let field (j : ℤ) : CoeffField d := fun u ↦ qibTilde M.nu ω m j u + qigrowA_shiftSum γ f K I u
  have he (j : ℤ) := qigrowA_shifted_elliptic M.nu M.nu_pos ω j m γ f K I
  have heq : field r = fun u ↦ field i u + S := by
    funext u
    have hi := coeffField_sub_average_eq hω M.nu (l' := i) (l := i) (m := m)
      (by omega) (hir.trans hrm) (0 : Vec d) 0 i i u
    have hr := coeffField_sub_average_eq hω M.nu (l' := i) (l := r) (m := m)
      (by omega) hrm (0 : Vec d) 0 r i u
    dsimp only [field, qibTilde, S, H]
    rw [hi, hr]
    abel
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hback := (hBack γ M hM (hcuts.1.trans (min_le_left _ _)) ω hω n m
    (hni.trans (hir.trans hrm)) hY).1 r (hni.trans hir) hrm
  have hbb : IsUniformlyElliptic (rotCube 1 0 r) (qibTilde M.nu ω m r) := by
    rw [compare_rotCube_one]
    exact qibTilde_isUniformlyElliptic M.nu_pos hω hrm
  have hoff : Set.EqOn (field r) (qibTilde M.nu ω m r) (cube 0 i)ᶜ := by
    intro x hx
    dsimp only [field]
    rw [qigrowA_shiftSum_eq_zero (k₀ := i - r₀ - 2) hsupp (fun k hk ↦ by have := hI k hk; omega)
      (by simpa only [show i - r₀ - 2 + r₀ + 2 = i by omega] using (show x ∉ cube (0 : Vec d) i from hx)), add_zero]
  have hnear := qigrowA_recenter (he i 1 hR 0 i) hSkew (hσ i) (hσ r)
    (by linarith only [htotal, hsmall, mul_nonneg (inv_nonneg.mpr (hσ i).le) (matrixOperatorNorm_nonneg S)])
    (by linarith only [htotal, hsmall, abs_nonneg (sigmaBar M r / sigmaBar M i - 1)])
  let w := (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i))
  have hw : 0 ≤ w := Real.rpow_nonneg three_pos.le _
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr (Int.cast_le.mpr hir)))
  change homogErrorS (1 / 64) 1 0 r (field r) (sigmaBar M r) ≤ _
  calc
    _ ≤ C * (homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) +
        w * homogErrorS (1 / 64) 1 0 i (field r) (sigmaBar M r)) :=
      hDil hir (by norm_num) (by norm_num) (hσ r) (he r) hbb hoff
    _ ≤ C * (B * Real.sqrt γ +
        (w * (4 * qigrowA_prefixError M ω m i γ f K I) + 3 * (L * Real.sqrt γ))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add hback ?_) (zero_le_one.trans hC)
      rw [heq]
      refine (mul_le_mul_of_nonneg_left hnear hw).trans ?_
      dsimp only [qigrowA_prefixError, field]
      rw [mul_add]
      exact add_le_add_right ((mul_le_of_le_one_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
        (add_nonneg (mul_nonneg (inv_nonneg.mpr (hσ i).le) (matrixOperatorNorm_nonneg S)) (abs_nonneg _))) hw1).trans
        (mul_le_mul_of_nonneg_left htotal (by norm_num : (0 : ℝ) ≤ 3))) _
    _ = _ := by dsimp only [w]; ring

end QuenchedIntermittency.Separation
