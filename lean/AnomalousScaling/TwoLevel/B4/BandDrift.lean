module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.LocalStability.Pairings.Regularity
import AnomalousScaling.Model.Core.Facts

/-!
# Upper-band drift on a descending cube

The drift size on the cube is controlled by the same enlarged-cube
shell maxima used in the other forcing terms in AZ 09:554–562.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.LocalStability
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

/-- The drift bound in 09:554, with the diffusivity ratio to the comparison
cutoff left explicit. Only the shells strictly above the child scale are
needed. -/
theorem exists_twoRem_band_drift_bound (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d) {γ : ℝ}, IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (y : Vec d) (j L m : ℤ), j ≤ L → L ≤ m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ {σ B : ℝ}, 0 < σ → 0 ≤ B → sigmaBar M (j + 2) / σ ≤ B →
      ∃ R : ℝ, 0 ≤ R ∧ (∀ p ∈ cube y j, vecNorm (bandForcing ω m L p) ≤ R) ∧
        ENNReal.ofReal (σ⁻¹ * R * (3 : ℝ) ^ j) ≤ ENNReal.ofReal (C * B * Real.sqrt γ) *
          ∑ k ∈ Finset.Ioc L m, shellSize γ k
            (cube y j + Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) (ω k) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exists_pairings_bandForcing_le d hcstar
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro M γ hM hγ y j L m hjL hLm ω hω σ B hσ hB hratio
  let Q := cube y j
  let S (k : ℤ) := Q + Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
  let a := sigmaBar M (j + 2)
  let F := shellSum γ (fun k ↦ (shellSize γ k Q (ω k)).toReal) L m
  have ha : 0 < a := (Annealed.sigmaBar M (j + 2)).2
  have hF : 0 ≤ F := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hγ₁ : γ ≤ 1 := (hM.1 ▸ M.shellPrefix.gamma_le_quarter).trans (by norm_num)
  let R := (a * (3 : ℝ) ^ (-j)) * (C * Real.sqrt γ * F)
  refine ⟨R, by dsimp only [R]; positivity, ?_, ?_⟩
  · intro p hp
    have h := H γ M hM hγ j L L m hjL le_rfl hLm ω hω Q
      (cube_isDomain y j).2.1 p hp
    have Hpos : 0 < a * (3 : ℝ) ^ (-j) := mul_pos ha (zpow_pos three_pos _)
    have he : a * (3 : ℝ) ^ (-j) * (a⁻¹ * (3 : ℝ) ^ j) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ ha.ne', ← zpow_add₀ three_ne_zero,
        neg_add_cancel, zpow_zero, one_mul]
    have h' := mul_le_mul_of_nonneg_left h Hpos.le
    change a * (3 : ℝ) ^ (-j) * (a⁻¹ * (3 : ℝ) ^ j * vecNorm (bandForcing ω m L p)) ≤ _ at h'
    rw [← mul_assoc, he, one_mul] at h'
    simpa only [sub_self, mul_zero, Real.rpow_zero, mul_one, R, F, mul_assoc] using h'
  · have hscaled : σ⁻¹ * R * (3 : ℝ) ^ j = (a / σ) * (C * Real.sqrt γ * F) := by
      calc
        _ = (a / σ) * (C * Real.sqrt γ * F) * ((3 : ℝ) ^ (-j) * (3 : ℝ) ^ j) := by
          simp only [R, div_eq_mul_inv]
          ring
        _ = _ := by rw [← zpow_add₀ three_ne_zero, neg_add_cancel, zpow_zero, mul_one]
    rw [hscaled]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hratio
      (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hF))).trans ?_
    rw [show B * (C * Real.sqrt γ * F) = C * B * Real.sqrt γ * F by ring,
      ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul' le_rfl
    unfold F shellSum
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hKL : (L : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ioc.1 hk).1.le
    have hpow : (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - L)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hγ₁)) (sub_nonneg.2 hKL))
    refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ENNReal.toReal_nonneg hpow)).trans
      (ENNReal.ofReal_toReal_le.trans ?_)
    have hsub : Q ⊆ S k := fun p hp ↦
      ⟨p, hp, 0, fun _ _ ↦ ⟨neg_lt_zero.2 (zpow_pos three_pos _), zpow_pos three_pos _⟩, add_zero _⟩
    unfold shellSize
    exact mul_le_mul' le_rfl (biSup_mono hsub)

end AnomalousScaling.TwoLevel
