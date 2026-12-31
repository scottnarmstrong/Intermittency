module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import ScalarMultifractal.Forced.Comparison.Stream
import AnomalousScaling.FirstOrder.OneShell4.LowerForcing
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.C.Remainders
import ScalarMultifractal.Forced.Comparison.Load
import ScalarMultifractal.Forced.Cube.Cutoff

/-! # The energy of the remainder, with a load (Lemma 13.7, Step 3)

Source: `sections/14-forced.tex:232-235`: `φ_I = φ - F` solves `-∇·a_{l+2}∇φ_I = ∇·(g + g₂)` on
`W = x + □_{l+2}`, `g₂ = (φ - (φ)_W) ∇·(k_m - k_{l+2})`; Lemma 13.2(c), (d) gives its energy on
`x + □_l`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- If `-∇·a_m∇φ = ∇·g` and `-∇·a_{l+2}∇F = 0` on `W = x + □_{l+2}`, `l + 2 ≤ m`, `e(W; m) ≤ 1`,
`e(W; l+2) ≤ 1` and `δ_{l+2}(W; g) ≤ Φ`, then, with `σ̄ = σ̄_{l+2}` and `R = σ̄⁻¹ 3^{γ(l+2)} Z`,
`⨍_{x+□_l} ν|∇(φ-F)|² ≤ C (σ̄ M(W; φ-F)² + σ̄ Φ² + R² (⨍_W ν|∇φ|² + σ̄ Φ²))`. -/
theorem loadedCube_remainder_energy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (γ : ℝ) (x : Vec d) {l m : ℤ},
      l + 2 ≤ m →
      pathError M.nu (sigmaBar M) ∅ 1 ω x (l + 2) m ≤ 1 →
      pathError M.nu (sigmaBar M) ∅ 1 ω x (l + 2) (l + 2) ≤ 1 →
      ∀ (φ F : H1Function (cube x (l + 2))) (g : Vec d → Vec d), MemVectorL2 (cube x (l + 2)) g →
      ∀ Φ : ℝ, 0 ≤ Φ → sizeDelta (sigmaBar M) (l + 2) (cube x (l + 2)) g ≤ ENNReal.ofReal Φ →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x (l + 2)) φ g →
      IsDivFormWeakSolutionOn (coeffField M.nu (l + 2) ω) (cube x (l + 2)) F 0 →
      volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (φ.grad y - F.grad y)) ≤
        C * (sigmaBar M (l + 2) * cubeOscillation (cube x (l + 2)) (l + 2)
              (fun y ↦ φ.toFun y - F.toFun y) ^ 2 + sigmaBar M (l + 2) * Φ ^ 2 +
          ((sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
            shellFieldSize γ x l (shellBand ω (l + 2) m)) ^ 2 *
          (volumeAverage (cube x (l + 2)) (fun y ↦ M.nu * vecNormSq (φ.grad y)) +
            sigmaBar M (l + 2) * Φ ^ 2)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := loadedCube_bounds d
  obtain ⟨C₂, hC₂, H₂⟩ := loadedCube_gamma d
  obtain ⟨K, hK, H₃⟩ := loadedCube_shellForcing d
  refine ⟨C₁ * (8 * (C₂ + K ^ 2)),
    one_le_mul_of_one_le_of_one_le hC₁ (by linarith only [hC₂, sq_nonneg K]), ?_⟩
  intro M ω γ x l m hm he he' φ F g hg Φ hΦ hload hφ hF
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  obtain ⟨hgfin, hΓ⟩ := H₂ M x (l + 2) g Φ hΦ hload
  obtain ⟨hg₂, hg₂fin, hbd⟩ := H₃ M ω γ x hm he φ g hg Φ hΦ hload hφ
  set g₂ := fun y ↦ (φ.toFun y - volumeAverage (cube x (l + 2)) φ.toFun) • bandForcing ω m (l + 2) y
  obtain ⟨hmem, hfin, -, hsum⟩ := oneShell_band_add_forcing hσ x (l + 2) hg hg₂ hgfin hg₂fin
  -- the equation of the difference, (e.fo.loc) and AZ (9.2)
  have h₁ := TwoLevel.weak_change_cutoff (compare_cube_domain x (l + 2)).1 M.nu_pos ω m
    (l + 2) hg hφ .rfl
    (volumeAverage (cube x (l + 2)) φ.toFun)
  have h₂ :=
    TwoLevel.weak_sub (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω
    (cube_isDomain x (l + 2)).2.1)
    hmem MemLp.zero h₁ hF
  rw [sub_zero] at h₂
  have h := (H₁ M ω x le_rfl he' (φ - F) _ hmem hfin h₂).2.2
  rw [show l + 2 - 2 = l by ring, H1Function.sub_toFun, H1Function.sub_grad] at h
  -- the size of the load
  have hΓf (G : Vec d → Vec d) : (sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) *
      (fracSeminorm (1 / 4) (cube x (l + 2)) G).toReal ^ 2 =
        sigmaBar M (l + 2) * foForcing (sigmaBar M (l + 2)) (1 / 4) x (l + 2) G ^ 2 := by
    have h3 : ((3 : ℝ) ^ ((1 / 4 : ℝ) * ((l + 2 : ℤ) : ℝ))) ^ 2 =
      (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast three_pos.le]
      congr 1
      push_cast
      ring
    rw [foForcing, mul_pow, mul_pow, h3]
    field_simp
  rw [hΓf] at hΓ h
  set D := volumeAverage (cube x (l + 2)) fun y ↦ M.nu * vecNormSq (φ.grad y)
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  set R := (sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
    shellFieldSize γ x l (shellBand ω (l + 2) m)
  have hfo (G : Vec d → Vec d) : 0 ≤ foForcing (sigmaBar M (l + 2)) (1 / 4) x (l + 2) G := by
    unfold foForcing
    positivity
  have hsq := pow_le_pow_left₀ (hfo g₂) hbd 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hsq' := mul_le_mul_of_nonneg_left hsq hσ.le
  have hS := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hfo _) hsum 2) hσ.le
  set f₁ := foForcing (sigmaBar M (l + 2)) (1 / 4) x (l + 2) g
  set f₂ := foForcing (sigmaBar M (l + 2)) (1 / 4) x (l + 2) g₂
  set P := sigmaBar M (l + 2) * Φ ^ 2 with hP
  have hP₀ : 0 ≤ P := by positivity
  have hO : 0 ≤ sigmaBar M (l + 2) * cubeOscillation (cube x (l + 2)) (l + 2)
    (fun y ↦ φ.toFun y - F.toFun y) ^ 2 := by positivity
  have hT : 0 ≤ R ^ 2 * (D + P) := by positivity
  have hsq'' : sigmaBar M (l + 2) * f₂ ^ 2 ≤ K ^ 2 * (R ^ 2 * (D + P)) :=
    hsq'.trans_eq (by field_simp)
  have hyoung := mul_nonneg hσ.le (sq_nonneg (f₁ - f₂))
  refine h.trans ?_
  rw [mul_assoc C₁]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₁)
  change _ + sigmaBar M (l + 2) * foForcing _ _ _ _ (g + g₂) ^ 2 ≤
    _ * (sigmaBar M (l + 2) * cubeOscillation (cube x (l + 2)) (l + 2)
      (fun y ↦ φ.toFun y - F.toFun y) ^ 2 + _ + _)
  have hK2 := sq_nonneg K
  have a₁ : sigmaBar M (l + 2) * foForcing (sigmaBar M (l + 2)) (1 / 4) x (l + 2) (g + g₂) ^ 2 ≤
      8 * (C₂ * P) + 8 * (K ^ 2 * (R ^ 2 * (D + P))) := by linarith only [hS, hsq'', hΓ, hyoung]
  have a₂ := mul_nonneg (by linarith only [hC₂, hK2] : 0 ≤ 8 * (C₂ + K ^ 2) - 1) hO
  have a₃ := mul_nonneg hK2 hP₀
  have a₄ := mul_nonneg (zero_le_one.trans hC₂) hT
  linarith only [a₁, a₂, a₃, a₄]

end ScalarMultifractal.Forced
