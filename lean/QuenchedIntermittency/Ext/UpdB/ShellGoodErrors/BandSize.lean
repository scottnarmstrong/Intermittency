module

public import AnomalousScaling.Model.Core.Rotation
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Frozen.Defs.zeroShell
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Perturb.NegGauge
import AnomalousScaling.Weighted.TransferB.BadPrelim
import AnomalousScaling.Weighted.TransferB.Shells
import QuenchedIntermittency.Separation.Background.Errors.Sizes

/-! # The size of a band of bounded shells

Step D5.3 of `sections/13-bshells.tex`: on a cube `Q = y + □_i ⊆ □_r` the sum of the shells
`k ∈ (i, q]`, `q ≤ r`, whose sizes on `□_r` are at most `H`, and its mean over `Q` are at most
`C (q - i) H 3^{γ q}`. For the shells above the cube the derivatives have a geometric sum. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.ShellGoodErrors

variable {d : ℕ}

theorem skewSize_neg (σ : ℝ) (l : ℤ) (U : Set (Vec d)) (K : Vec d → Mat d) :
    skewSize σ l U (fun x ↦ -K x) = skewSize σ l U K := by
  have h1 : fderiv ℝ (fun x ↦ -K x) = fun x ↦ -fderiv ℝ K x := funext fun x ↦ fderiv_fun_neg
  have h2 : (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
      (fderiv ℝ (fun x ↦ -fderiv ℝ K x) x))) = fun x ↦ ENNReal.ofReal
        (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x)) :=
    funext fun x ↦ by
      rw [← perturb_secondDerivativeNorm_neg (fderiv ℝ (fderiv ℝ K) x)]
      exact congrArg (fun D ↦ ENNReal.ofReal
        (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm D)) fderiv_fun_neg
  simp only [skewSize, h1, perturb_derivativeNorm_neg]
  exact congrArg (fun f ↦ ENNReal.ofReal σ⁻¹ * (_ + ENNReal.ofReal ((3 : ℝ) ^ (2 * l)) *
    essSup f (volume.restrict U))) h2

theorem matrixOperatorNorm_average_neg (U : Set (Vec d)) (K : Vec d → Mat d) :
    matrixOperatorNorm (volumeAverageMat U fun x ↦ -K x) =
      matrixOperatorNorm (volumeAverageMat U K) := by
  have h : volumeAverageMat U (fun x ↦ -K x) = -volumeAverageMat U K := by
    ext a b
    change _ * ∫ x in U, -K x a b = -(_ * ∫ x in U, K x a b)
    rw [integral_neg, mul_neg]
  rw [h, matrixOperatorNorm, map_neg, norm_neg, matrixOperatorNorm]

theorem shellSize_mono (γ : ℝ) (k : ℤ) {S T : Set (Vec d)} (h : S ⊆ T) (j : ShellField d) :
    shellSize γ k S j ≤ shellSize γ k T j :=
  mul_le_mul_right (biSup_mono h) _

private theorem op_le (A : Mat d) {B : ℝ} (h : ∀ a b, |A a b| ≤ B) :
    matrixOperatorNorm A ≤ d * d * B := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_)
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ h a b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **The band and its mean on a cube.** -/
theorem band_size_le {γ σ H : ℝ} (hγ : 0 ≤ γ) (hσ : 0 < σ) (hH : 0 ≤ H) {i q r : ℤ} (hiq : i ≤ q)
    {y : Vec d} (hsub : cube y i ⊆ cube 0 r) {ω : ℤ → ShellField d}
    (hω : ∀ k, i < k → k ≤ q → shellSize γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal H) :
    (skewSize σ i (cube y i) (shellBand ω i q)).toReal ≤
      (2 + d * d) * (((q : ℝ) - i) * H * (σ⁻¹ * (3 : ℝ) ^ (γ * (q : ℝ)))) ∧
    σ⁻¹ * matrixOperatorNorm (volumeAverageMat (cube y i) (shellBand ω i q)) ≤
      (2 + d * d) * (((q : ℝ) - i) * H * (σ⁻¹ * (3 : ℝ) ^ (γ * (q : ℝ)))) := by
  obtain ⟨hdom, -, hfin, hvol⟩ := compare_cube_domain y i
  have hb := hdom.isBoundedDomain.isBounded
  have hqi : 0 ≤ (q : ℝ) - i := sub_nonneg.2 (Int.cast_le.2 hiq)
  have hS : transferShellSum γ i q (cube y i) ω ≤ ((q : ℝ) - i) * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun k hk ↦ ?_).trans_eq ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hk
      exact ENNReal.toReal_le_of_le_ofReal hH ((shellSize_mono γ k hsub _).trans (hω k h1 h2))
    · rw [nsmul_eq_mul, Int.card_Ioc]
      congr 1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hiq), Int.cast_sub]
  have hS0 := transferShellSum_nonneg γ i q (cube y i) ω
  have hσ' : 0 < σ⁻¹ := inv_pos.2 hσ
  have h3 : (0 : ℝ) < 3 ^ (γ * (q : ℝ)) := by positivity
  have hdd : (0 : ℝ) ≤ d * d := by positivity
  have hX : 0 ≤ ((q : ℝ) - i) * H * (σ⁻¹ * (3 : ℝ) ^ (γ * (q : ℝ))) := by positivity
  constructor
  · refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (skewSize_shellBand_le hσ hγ hiq hdom.isOpen hb ω)).trans ?_
    calc _ ≤ σ⁻¹ * (2 * (3 : ℝ) ^ (γ * (q : ℝ)) * (((q : ℝ) - i) * H)) := by gcongr
      _ = 2 * (((q : ℝ) - i) * H * (σ⁻¹ * (3 : ℝ) ^ (γ * (q : ℝ)))) := by ring
      _ ≤ _ := by nlinarith
  · have h := norm_volumeAverageMat_shellBand_le γ hiq hb (hvol ▸ by positivity) ω
      (B := (3 : ℝ) ^ (γ * (q : ℝ))) fun k hk ↦ Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (Int.cast_le.2 (Finset.mem_Ioc.1 hk).2) hγ)
    have h1 := op_le _ fun a b ↦ (Matrix.norm_entry_le_entrywise_sup_norm _ (i := a) (j := b)).trans
      (h.trans (mul_le_mul_of_nonneg_left hS h3.le))
    calc _ ≤ σ⁻¹ * (d * d * ((3 : ℝ) ^ (γ * (q : ℝ)) * (((q : ℝ) - i) * H))) := by gcongr
      _ = d * d * (((q : ℝ) - i) * H * (σ⁻¹ * (3 : ℝ) ^ (γ * (q : ℝ)))) := by ring
      _ ≤ _ := by nlinarith

private theorem countShellSup_zeroShell (γ : ℝ) (k : ℤ) (V : Set (Vec d)) :
    countShellSup γ k V (zeroShell : ShellField d) = 0 := by
  refine le_antisymm (iSup₂_le fun z _ ↦ ENNReal.ofReal_le_of_le_toReal ?_) zero_le
  have h1 : matrixOperatorNorm ((zeroShell : ShellField d) z) = 0 := by
    change matrixOperatorNorm (0 : Mat d) = 0
    rw [matrixOperatorNorm, map_zero, norm_zero]
  have h2 : ShellField.matrixDerivativeNorm (ShellField.deriv (zeroShell : ShellField d) z) ≤ 0 :=
    Provider.Stream.matrixDerivativeNorm_zero_le
  have h3 : ShellField.matrixSecondDerivativeNorm
      (ShellField.secondDeriv (zeroShell : ShellField d) z) ≤ 0 :=
    Provider.Stream.matrixSecondDerivativeNorm_zero_le
  rw [countShellSize, h1, zero_add, ENNReal.toReal_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h3))

/-- **The band above a cube**: its derivatives have a geometric sum. -/
theorem band_above_size_le {γ σ H c : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (hσ : 0 < σ) (hH : 0 ≤ H)
    (hc : 0 ≤ c) {r m : ℤ} (hrm : r ≤ m) {ω : ℤ → ShellField d}
    (hω : ∀ k, r < k → k ≤ m → shellSize γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal H)
    (hσγ : σ⁻¹ * (3 : ℝ) ^ (γ * (r : ℝ)) ≤ c * Real.sqrt γ) :
    (skewSize σ r (cube 0 r) (shellBand ω r m)).toReal ≤ 36 * (c * Real.sqrt γ * H) := by
  classical
  -- the shells `k ≤ r` are replaced by the zero shell
  obtain ⟨ω', hω', heq⟩ : ∃ ω' : ℤ → ShellField d,
      (∀ k, ω' k = zeroShell ∨ r < k ∧ ω' k = ω k) ∧ shellBand ω r m = countK ω' r m := by
    rcases shellBand_eq_sum ω hrm with ⟨-, hband⟩ | hband
    · refine ⟨fun k ↦ if r < k then ω k else zeroShell, fun k ↦ ?_, funext fun x ↦ ?_⟩
      · by_cases h : r < k
        · exact .inr ⟨h, ite_eq_left h⟩
        · exact .inl (ite_eq_right h)
      · rw [hband, countK]
        refine Finset.sum_subset_zero_on_sdiff (Finset.Ioc_subset_Ioc_left (by omega))
          (fun k hk ↦ ?_) fun k hk ↦ ?_
        · have hk' : ¬r < k := fun h ↦ (Finset.mem_sdiff.1 hk).2
            (Finset.mem_Ioc.2 ⟨h, (Finset.mem_Ioc.1 (Finset.mem_sdiff.1 hk).1).2⟩)
          simp only [hk', ite_false]
          rfl
        · simp only [(Finset.mem_Ioc.1 hk).1, ite_true]
    · exact ⟨fun _ ↦ zeroShell, fun _ ↦ .inl rfl, funext fun x ↦ by
        rw [hband, countK]
        exact (Finset.sum_eq_zero fun _ _ ↦ rfl).symm⟩
  rw [heq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (Separation.qibackA_K_size hγ hγ' hc ω'
    (ζ := fun _ ↦ H) (r := r) hH (fun _ ↦ hH) (fun _ _ ↦ le_rfl) subset_rfl (fun k hk ↦ ?_) hσ ?_)
  · rcases hω' k with h | ⟨h, h'⟩
    · rw [h, countShellSup_zeroShell]
      exact zero_le
    · rw [h']
      refine le_trans (le_of_eq ?_) (hω k h hk)
      unfold countShellSup shellSize
      simp only [ENNReal.mul_iSup]
      refine iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      rfl
  · rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hσγ

end QuenchedIntermittency.ShellGoodErrors
