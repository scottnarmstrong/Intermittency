module

public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.TwoLevel.WindowAB.Faces
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-!
# The energy of the solution with affine data at the cutoff

The deterministic estimate of AZ Lemma 9.5(c) (`l.two.window`, 09:293–297): the coarse-grained
Caccioppoli inequality on the good event below `m_Ξ - 3`, and volume comparison with the energy
bound on the whole domain otherwise.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The squared Euclidean norm of the gradient of an `H¹` function is integrable. -/
theorem twoCD_integrable_vecNormSq_grad {U : Set (Vec d)} (u : H1Function U) :
    IntegrableOn (fun y ↦ vecNormSq (u.grad y)) U := by
  have h (i : Fin d) : IntegrableOn (fun y ↦ u.grad y i * u.grad y i) U := by
    simpa only [IntegrableOn, volumeMeasureOn, pow_two] using (u.gradMemL2 i).integrable_sq
  simpa only [IntegrableOn, vecNormSq, vecDot] using!
    integrable_finsetSum Finset.univ fun i _ ↦ h i

/-- Volume comparison for a nonnegative average, from the cube `Ξ` to `(x + □_l) ∩ Ξ`. -/
private theorem twoCD_average_le {z x : Vec d} {m l : ℤ} (hx : x ∈ cube z m)
    {g : Vec d → ℝ} (hg : IntegrableOn g (cube z m)) (hg0 : ∀ y, 0 ≤ g y) :
    volumeAverage (cube x l ∩ cube z m) g ≤
      (4 ^ d * ((3 : ℝ) ^ (m - min l m)) ^ d) * volumeAverage (cube z m) g := by
  have hB := isBox_cube_inter hx l
  obtain ⟨a, b, hab, hside⟩ := hB
  have h3 : (0 : ℝ) < (3 : ℝ) ^ min l m := zpow_pos three_pos _
  have hvol : ((3 : ℝ) ^ min l m / 4) ^ d ≤ (volume (cube x l ∩ cube z m)).toReal := by
    rw [hab, Real.volume_pi_Ioo_toReal fun k ↦ by linarith only [h3, (hside k).1]]
    calc ((3 : ℝ) ^ min l m / 4) ^ d = ∏ _k : Fin d, (3 : ℝ) ^ min l m / 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ k, (b k - a k) := Finset.prod_le_prod₀ (fun _ _ ↦ (div_pos h3 four_pos).le)
          fun k _ ↦ (hside k).1
  have hint : ∫ y in cube x l ∩ cube z m, g y ≤ ∫ y in cube z m, g y :=
    setIntegral_mono_set hg (.of_forall hg0) Set.inter_subset_right.eventuallyLE
  have hI : 0 ≤ ∫ y in cube z m, g y := integral_nonneg hg0
  have hlow : (0 : ℝ) < ((3 : ℝ) ^ min l m / 4) ^ d := pow_pos (div_pos h3 four_pos) _
  have hsplit : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - min l m) * (3 : ℝ) ^ min l m := by
    rw [← zpow_add₀ three_ne_zero, sub_add_cancel]
  unfold volumeAverage
  rw [chain_volume_cube z m]
  calc
    _ ≤ (((3 : ℝ) ^ min l m / 4) ^ d)⁻¹ * ∫ y in cube z m, g y :=
      mul_le_mul (inv_anti₀ hlow hvol) hint (integral_nonneg hg0) (inv_nonneg.2 hlow.le)
    _ = _ := by
      rw [hsplit, mul_pow ((3 : ℝ) ^ (m - min l m)), div_pow]
      field_simp

/-- The energy at the cutoff, up to the exceptional event. Here `Y` bounds the oscillation of
`u - ℓ_e` on the box three scales above, and `E` is the error of `Ξ` at the order `1/16`. -/
theorem exists_two_window_energy (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₁ t C : ℝ, γ₁ ∈ Set.Ioc 0 (1 / 4) ∧ t ∈ Set.Ioc 0 1 ∧ 0 < C ∧
      ∀ γ : ℝ, γ ≤ γ₁ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (z x : Vec d) (m c c' l : ℤ),
      x ∈ cube z m → c ≤ c' → c' < m → c' < l → γ * ((m : ℝ) - c) ≤ 1 →
      ∀ e : Vec d, vecNorm e = 1 → ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
        fun y ↦ u.toFun y - vecDot e y) →
      ∀ Y : ℝ, 0 ≤ Y → (l ≤ m - 4 → cubeOscillation (cube x (l + 3) ∩ cube z m) (l + 3)
        (fun y ↦ u.toFun y - vecDot e y) ≤ Y) →
      let E := cubeError M (1 / 16) z m m ω
      (sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
          normalizedL2On (cube x l ∩ cube z m) (fun y ↦ vecNorm (u.grad y)) ≤
        C * (1 + Y + E) +
          if ∀ k ∈ Finset.Icc c' m, cubeError M (1 / 32) x k m ω ≤ t then 0
          else C * Real.exp (d * ((m : ℝ) - c')) * (1 + 2 * E) := by
  obtain ⟨γc, t, Cc, hγc, ht, hCc, Hc⟩ := exists_two_window_caccioppoli d hd (s := 1 / 4)
    (by norm_num) le_rfl hcstar
  obtain ⟨_, _, Hd⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γd, hγd, Hσ⟩ := Hd cstar hcstar
  let K := 3 * Real.sqrt (4 ^ d) * Real.exp (d * 3)
  have hK : 0 < K := by dsimp only [K]; positivity
  let C := 3 * Cc + 2 * K + 3 * Real.sqrt (4 ^ d)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min γc γd, t, C, ⟨lt_min hγc.1 hγd.1, (min_le_left _ _).trans hγc.2⟩, ht, hC, ?_⟩
  intro γ hγ M hM ω z x m c c' l hx hcc hcm hcl hspan e he u hu hbc Y hY hosc E
  have hγ0 : 0 ≤ γ := hM.1 ▸ M.shellPrefix.gamma_pos.le
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hratio (k : ℤ) (hck : c ≤ k) (hkm : k ≤ m) :
      (Real.sqrt (sigmaBar M c))⁻¹ ≤ 3 * (Real.sqrt (sigmaBar M k))⁻¹ := by
    have h := ((Hσ γ M hM).2 (hγ.trans (min_le_right _ _)) c k hck).2.1
    change sigmaBar M k ≤ 2 * (3 : ℝ) ^ (γ * ((k : ℝ) - c)) * sigmaBar M c at h
    have hexp : γ * ((k : ℝ) - c) ≤ 1 := by
      have : (k : ℝ) ≤ m := by exact_mod_cast hkm
      exact (mul_le_mul_of_nonneg_left (by linarith only [this]) hγ0).trans hspan
    have hpow : (3 : ℝ) ^ (γ * ((k : ℝ) - c)) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_one 3)
    have h9 : sigmaBar M k ≤ 9 * sigmaBar M c :=
      h.trans (mul_le_mul_of_nonneg_right (by linarith only [hpow]) (hσ c).le)
    have hs : Real.sqrt (sigmaBar M k) ≤ 3 * Real.sqrt (sigmaBar M c) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (hσ c).le]
      linarith only [h9]
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (hσ k)),
      inv_mul_le_iff₀ (Real.sqrt_pos.2 (hσ c)), mul_comm]
    exact hs
  have hg : IntegrableOn (fun y ↦ vecNormSq (u.grad y)) (cube z m) :=
    twoCD_integrable_vecNormSq_grad u
  let U := cube x l ∩ cube z m
  let A := Real.sqrt (volumeAverage U fun y ↦ vecNormSq (u.grad y))
  have hnorm : normalizedL2On U (fun y ↦ vecNorm (u.grad y)) = A := by
    unfold normalizedL2On
    simp only [vecNorm_sq_eq_vecNormSq, A]
  have hlhs : (sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu * normalizedL2On U
      (fun y ↦ vecNorm (u.grad y)) = (Real.sqrt (sigmaBar M c))⁻¹ * (Real.sqrt M.nu * A) := by
    rw [hnorm, Real.rpow_neg (hσ c).le, ← Real.sqrt_eq_rpow, mul_assoc]
  change (sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu * normalizedL2On U
    (fun y ↦ vecNorm (u.grad y)) ≤ _
  rw [hlhs]
  have hE : 0 ≤ E := by
    dsimp only [E]
    rw [two_window_cubeError_self]
    exact homogErrorS_nonneg (by norm_num) ..
  have henergy : Real.sqrt M.nu *
      Real.sqrt (volumeAverage (cube z m) fun y ↦ vecNormSq (u.grad y)) ≤
      (1 + 2 * E) * Real.sqrt (sigmaBar M m) := by
    have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (isBox_cube z m).isBounded
    have hsym : ∀ᵐ y ∂volume.restrict (cube z m),
        symmPart (coeffField M.nu m ω y) = M.nu • (1 : Mat d) :=
      .of_forall fun y ↦ FirstOrder.osa_symmPart_coeffField M.nu m ω y
    have H : ∀ v : H1Function (rotCube (1 : Mat d) z m),
        IsDivFormWeakSolutionOn (coeffField M.nu m ω) (rotCube 1 z m) v 0 →
        (∃ w : H10Function (rotCube 1 z m), w.toH1Function.toFun
          =ᵐ[volume.restrict (rotCube 1 z m)] fun y ↦ v.toFun y - vecDot e y) →
        Real.sqrt M.nu * Real.sqrt (volumeAverage (rotCube 1 z m) fun y ↦ vecNormSq (v.grad y)) ≤
          (1 + 2 * E) * Real.sqrt (sigmaBar M m) := by
      have ha' : IsUniformlyElliptic (rotCube 1 z m) (coeffField M.nu m ω) := by
        rwa [compare_rotCube_one]
      have hsym' : ∀ᵐ y ∂volume.restrict (rotCube 1 z m),
          symmPart (coeffField M.nu m ω y) = M.nu • (1 : Mat d) := by rwa [compare_rotCube_one]
      intro v hv hbcv
      have h := compare_energy_affine_le (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
        ha' (hσ m) e v hv hbcv (t := 1 / 16) (by norm_num)
      rw [compare_sqrt_energy M.nu_pos.le hsym', he, mul_one, ← two_window_cubeError_self] at h
      exact h
    rw [compare_rotCube_one] at H
    exact H u hu hbc
  -- volume comparison from `Ξ`
  have hvol : (Real.sqrt (sigmaBar M c))⁻¹ * (Real.sqrt M.nu * A) ≤
      3 * Real.sqrt (4 ^ d) * Real.exp (d * ((m : ℝ) - min l m)) * (1 + 2 * E) := by
    have hA : A ≤ Real.sqrt (4 ^ d) * Real.exp (d * ((m : ℝ) - min l m)) *
        Real.sqrt (volumeAverage (cube z m) fun y ↦ vecNormSq (u.grad y)) := by
      have h := Real.sqrt_le_sqrt (twoCD_average_le (l := l) hx hg fun y ↦ vecNormSq_nonneg _)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        linarith only [Real.add_one_le_exp (2 : ℝ)]
      have hn : (((m - min l m).toNat : ℕ) : ℤ) = m - min l m :=
        Int.toNat_of_nonneg (sub_nonneg.2 (min_le_right _ _))
      have hr : (((m - min l m).toNat : ℕ) : ℝ) = (m : ℝ) - min l m := by exact_mod_cast hn
      rw [Real.sqrt_le_left (Real.exp_nonneg _), ← hn, zpow_natCast, ← pow_mul,
        ← Real.exp_nat_mul]
      calc (3 : ℝ) ^ ((m - min l m).toNat * d) ≤ Real.exp 2 ^ ((m - min l m).toNat * d) :=
            pow_le_pow_left₀ (by norm_num) h3e _
        _ = _ := by
            rw [← Real.exp_nat_mul, Nat.cast_mul, hr]
            congr 1
            push_cast
            ring
    have hm := hratio m (by omega) le_rfl
    calc
      _ ≤ (3 * (Real.sqrt (sigmaBar M m))⁻¹) * (Real.sqrt M.nu *
          (Real.sqrt (4 ^ d) * Real.exp (d * ((m : ℝ) - min l m)) *
            Real.sqrt (volumeAverage (cube z m) fun y ↦ vecNormSq (u.grad y)))) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = (3 * Real.sqrt (4 ^ d) * Real.exp (d * ((m : ℝ) - min l m))) *
          ((Real.sqrt (sigmaBar M m))⁻¹ * (Real.sqrt M.nu *
            Real.sqrt (volumeAverage (cube z m) fun y ↦ vecNormSq (u.grad y)))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (hσ m)), mul_comm (Real.sqrt (sigmaBar M m))]
        exact henergy
  have hsplit : 0 ≤ C * (1 + Y + E) := by
    have : 0 ≤ 1 + Y + E := by linarith only [hY, hE]
    exact mul_nonneg hC.le this
  have hKC : 2 * K ≤ C := by
    dsimp only [C]
    linarith only [hCc, Real.sqrt_nonneg (4 ^ d : ℝ)]
  have h4C : 3 * Real.sqrt (4 ^ d) ≤ C := by dsimp only [C]; linarith only [hCc, hK]
  have h3C : 3 * Cc ≤ C := by
    dsimp only [C]
    linarith only [hK, Real.sqrt_nonneg (4 ^ d : ℝ)]
  by_cases hnear : m - 3 ≤ l
  · have hexp : Real.exp (d * ((m : ℝ) - min l m)) ≤ Real.exp (d * 3) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
      have : m - min l m ≤ 3 := by omega
      exact_mod_cast this
    have hmain : (Real.sqrt (sigmaBar M c))⁻¹ * (Real.sqrt M.nu * A) ≤ C * (1 + Y + E) := by
      refine hvol.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
        (by positivity)) (by linarith only [hE])).trans ?_)
      change K * (1 + 2 * E) ≤ _
      calc K * (1 + 2 * E) ≤ (2 * K) * (1 + Y + E) := by
            nlinarith only [mul_nonneg hK.le hY, hK, mul_nonneg hK.le hE]
        _ ≤ _ := mul_le_mul_of_nonneg_right hKC (by linarith only [hY, hE])
    refine hmain.trans (le_add_of_nonneg_right ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (by linarith only [hE])
  split_ifs with hgood
  · rw [add_zero]
    have hlm : l ≤ m - 4 := by omega
    have hk : l + 3 ∈ Finset.Icc c' m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h := Hc γ (hγ.trans (min_le_left _ _)) M hM ω z x m c' l hx hcl hlm e he u hu hbc
      (by rw [show (1 / 4 : ℝ) / 8 = 1 / 32 by norm_num]; exact hgood _ hk)
    have hl := hratio l (by omega) (by omega)
    calc
      _ ≤ (3 * (Real.sqrt (sigmaBar M l))⁻¹) * (Real.sqrt M.nu * A) :=
        mul_le_mul_of_nonneg_right hl (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = 3 * ((Real.sqrt (sigmaBar M l))⁻¹ * (Real.sqrt M.nu * A)) := mul_assoc ..
      _ ≤ 3 * (Cc * (1 + Y)) := mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hosc hlm)) hCc.le))
          (by norm_num)
      _ = (3 * Cc) * (1 + Y) := (mul_assoc ..).symm
      _ ≤ C * (1 + Y + E) := mul_le_mul h3C (le_add_of_nonneg_right hE)
          (by linarith only [hY]) hC.le
  · refine le_trans ?_ (le_add_of_nonneg_left hsplit)
    refine hvol.trans (mul_le_mul_of_nonneg_right (mul_le_mul h4C ?_ (Real.exp_nonneg _) hC.le)
      (by linarith only [hE]))
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    have : m - min l m ≤ m - c' := by omega
    exact_mod_cast this

end AnomalousScaling.TwoLevel
