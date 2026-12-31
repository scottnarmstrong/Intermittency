module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.freshC
public import AnomalousScaling.Frozen.Defs.sideCube
public import AnomalousScaling.Common.SubGaussian.Basic

import AnomalousScaling.Fresh.Fresh.BlockEstimates
import AnomalousScaling.Fresh.Fresh.Concentration
import AnomalousScaling.Fresh.Fresh.Covariance
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Fresh.Fresh.MatrixMoment
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Proof.Recurrence.Parameters

/-! Proof of AZ Theorem 3.7 (the fresh field), proved in Section 6.4. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

open AnomalousScaling.Fresh

noncomputable section

/-- AZ Theorem 3.7 (the fresh field). -/
theorem fresh_field (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      (∀ (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D),
        Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
        Measure.map (fun ω ↦ -freshMatrix M x l g D hD ω) M.P.toMeasure =
          Measure.map (freshMatrix M x l g D hD) M.P.toMeasure ∧
        SubGaussian.psi2Norm (fun ω ↦ Book.Ch02.matrixOperatorNorm (freshMatrix M x l g D hD ω))
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * g))) ∧
      ∀ (y : Vec d) (s : ℝ), 0 < s → s ≤ (3 : ℝ) ^ (l - g) → sideCube y s ⊆ cube x (l - 2) →
      ∀ hQ : MeasurableSet (sideCube y s) ∧ sideCube y s ⊆ cube x l ∧ 0 < volume (sideCube y s),
        (∀ i₁ i₂ i₃ i₄ : Fin d, |∫ ω, freshMatrix M x l g _ hQ ω i₁ i₂ *
            freshMatrix M x l g _ hQ ω i₃ i₄ ∂M.P.toMeasure -
          tau M.nu γ cstar (l - g) g * freshC d i₁ i₂ i₃ i₄| ≤ C * γ) ∧
        ∀ ζ : Vec d, |∫ ω, Book.Ch02.vecNorm (matVecMul (matTranspose
            (1 + freshMatrix M x l g _ hQ ω)) ζ) ^ p ∂M.P.toMeasure -
          Real.exp (growthExponent d p * tau M.nu γ cstar (l - g) g) * Book.Ch02.vecNorm ζ ^ p| ≤
          C * p ^ 2 * γ * Book.Ch02.vecNorm ζ ^ p :=
  by
    let : NeZero d := ⟨by omega⟩
    obtain ⟨Ca, hCa, hdiff⟩ := AnomalousScaling.Prelim.effectiveDiffusivity_comparisons d
    obtain ⟨Cc, hCc, hcov⟩ := exists_abs_freshMatrix_covariance_sub_tau_le d hd
    obtain ⟨Cv, hCv, hmom⟩ := exists_abs_freshMatrix_moment_sub_exp_le d hd
    let K := Ca * cstar⁻¹ ^ 2
    have hK : 0 < K := mul_pos (zero_lt_one.trans_le hCa) (pow_pos (inv_pos.mpr hcstar.1) _)
    let δ := min 1 (2 * K)⁻¹
    have hδ : 0 < δ := lt_min one_pos (inv_pos.mpr (mul_pos two_pos hK))
    obtain ⟨γh, hγh, hγhmax, hblock⟩ :=
      Range.exists_block_length_threshold hκ.1 0 (a := 1 / 2) (by norm_num) 2 hδ
    let γa := Ca⁻¹ ^ 10 * cstar ^ 10
    have hγa : 0 < γa := mul_pos (pow_pos (inv_pos.mpr (zero_lt_one.trans_le hCa)) _) (pow_pos hcstar.1 _)
    refine ⟨0, fun J j J₀ _hJ _hj hJ₀ ↦ ?_⟩
    obtain ⟨C₀, γr, hC₀, hγr, hratio⟩ := exists_freshMatrix_shell_ratio d (B := J₀) hcstar.1
    have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
    let c₀ := min 1 (C₀ * Real.sqrt ((J₀ : ℝ) + 1))⁻¹
    have hc₀ : 0 < c₀ := lt_min one_pos (inv_pos.mpr (by positivity))
    have hc₀1 : c₀ ≤ 1 := min_le_left _ _
    let γ₀ := min γh (min γa γr)
    have hγ₀ : 0 < γ₀ := lt_min hγh (lt_min hγa hγr)
    have hγ₀max : γ₀ ≤ 1 / 256 := (min_le_left _ _).trans hγhmax
    let Cψ := (d : ℝ) ^ 2 * Real.sqrt 48 * C₀
    let Ccov := Cc * C₀ ^ 2 + 20 * (2 * K * J₀ + (J₀ : ℝ) ^ 2)
    let Cmom := Cv * (C₀ ^ 3 * (J₀ : ℝ) ^ 2 + C₀ ^ 2) + Real.exp 4 * (d : ℝ) ^ 4 * Ccov
    have hCψ : 0 ≤ Cψ := by dsimp [Cψ]; positivity
    have hCcov : 0 ≤ Ccov := by dsimp [Ccov]; positivity
    have hCmom : 0 ≤ Cmom := by dsimp [Cmom]; positivity
    let C := 1 + Cψ + Ccov + Cmom
    have hC : 1 ≤ C := by dsimp [C]; linarith only [hCψ, hCcov, hCmom]
    have hCψC : Cψ ≤ C := by dsimp [C]; linarith only [hCcov, hCmom]
    have hCcovC : Ccov ≤ C := by dsimp [C]; linarith only [hCψ, hCmom]
    have hCmomC : Cmom ≤ C := by dsimp [C]; linarith only [hCψ, hCcov]
    refine ⟨C, c₀, hC, hc₀, hc₀1, fun c hc hcc ↦ ⟨γ₀, hγ₀, hγ₀max, ?_⟩⟩
    intro γ p hr M hM hI l x g hg₁ hg
    have hγ : 0 < γ := hr.1
    have hγle : γ ≤ γ₀ := hr.2.1
    have hp : 2 ≤ p := hr.2.2.1
    let h := (blockLength κ γ).toNat
    obtain ⟨hh, hh₄, hrange, _, _, _⟩ := AnomalousScaling.Proof.recurrence_blockLength_range hκ.1 hc
      (hcc.trans hc₀1) hγ₀max hr
    have hh₁ : 1 ≤ h := (by decide : 1 ≤ 4).trans hh₄
    have hg' : g ≤ J₀ * h := by
      rw [← hh, ← Nat.cast_mul] at hg
      exact_mod_cast hg
    obtain ⟨hsmall, hgγ⟩ := fresh_smallness hγ hp hC₀ hc hcc
      (min_le_right _ _) hg' hrange
    have hγ1 : γ ≤ 1 := hγle.trans (hγ₀max.trans (by norm_num))
    have hlog : |Real.log γ| ≤ 2 * (h : ℝ) :=
      (Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ.1 hh).1.trans
        (Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ.1 hh).2
    have hhγ : Real.sqrt γ * (h : ℝ) ^ 2 ≤ δ := by
      have hb := (hblock γ hγ (hγle.trans (min_le_left _ _)) h hh).2
      simpa only [Real.sqrt_eq_rpow, Real.rpow_ofNat] using hb
    let r := K * Real.sqrt γ * |Real.log γ|
    obtain ⟨hr₁, hclock⟩ := fresh_clock_range hγ hγ1 hK.le hh₁ hg' hlog
      (hhγ.trans (min_le_left _ _)) (hhγ.trans (min_le_right _ _))
    let σ := sigmaBar M (l - g)
    have happrox : |σ -
        Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * ((l - (g : ℤ) : ℤ) : ℝ)))| ≤
          r * σ := by
      obtain ⟨_, _, hcmp⟩ := hdiff cstar hcstar.1
      exact (hcmp γ M hM).1 (hγle.trans ((min_le_right _ _).trans (min_le_left _ _))) (l - g)
    have hJpos : (1 : ℝ) ≤ J₀ := by exact_mod_cast (show 1 ≤ J₀ by omega)
    have hγgJ : γ * g ≤ (J₀ : ℝ) := hgγ.trans (by linarith only [hJpos])
    have hscale := hratio γ hγ (hγle.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM
      l g hγgJ
    have hε : 0 ≤ C₀ * Real.sqrt γ := mul_nonneg hC₀pos.le (Real.sqrt_nonneg _)
    refine ⟨fun D hD ↦ ?_, fun y s hs hside hinner hQ ↦ ?_⟩
    · obtain ⟨hmeas, hsym⟩ := freshMatrix_measurable_and_map_neg M x l g D hD
      refine ⟨hmeas, hsym, (psi2Norm_freshMatrix_le_of_shells M hM x l g D hD hε
        (fun k hk ↦ (hscale k hk).2 x D hD.1 hD.2.1 hD.2.2)).trans ?_⟩
      apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48), Real.sqrt_mul hγ.le]
      have h := mul_le_mul_of_nonneg_right hCψC (show 0 ≤ Real.sqrt γ * Real.sqrt (g : ℝ) by positivity)
      dsimp [Cψ] at h
      linarith only [h,
        show (d : ℝ) ^ 2 * (Real.sqrt 48 * Real.sqrt (g : ℝ) * (C₀ * Real.sqrt γ)) =
          ((d : ℝ) ^ 2 * Real.sqrt 48 * C₀) * (Real.sqrt γ * Real.sqrt (g : ℝ)) by ring]
    · have hcov' i j m n :
          |(∫ ω, freshMatrix M x l g _ hQ ω i j * freshMatrix M x l g _ hQ ω m n ∂M.P.toMeasure) -
            tau M.nu γ cstar (l - g) g * freshC d i j m n| ≤ Ccov * γ := by
        refine (hcov M γ cstar hM hI hγ hcstar.1 l g hgγ C₀ r hC₀pos.le hr₁
          (fun k hk ↦ (hscale k hk).1) happrox x y s hs hside hinner hQ i j m n).trans ?_
        calc
          _ ≤ Cc * C₀ ^ 2 * γ + (20 * (2 * K * J₀ + (J₀ : ℝ) ^ 2)) * γ :=
            add_le_add le_rfl hclock
          _ = _ := by dsimp [Ccov]; ring
      refine ⟨fun i j m n ↦ (hcov' i j m n).trans (mul_le_mul_of_nonneg_right hCcovC hγ.le),
        fun ζ ↦ ?_⟩
      have hτ : growthExponent d p * tau M.nu γ cstar (l - g) g ≤ 1 := by
        refine fresh_growth_mul_tau_le_one hd hγ hcstar.1 hp _ _ ?_
        have hC₀₂ : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
        have h := mul_le_mul_of_nonneg_right hC₀₂ (show 0 ≤ p ^ 2 * (γ * (g : ℝ)) by positivity)
        rw [mul_pow, Real.sq_sqrt hγ.le] at hsmall
        linarith only [hsmall, h,
          show C₀ ^ 2 * (p ^ 2 * (γ * (g : ℝ))) = p ^ 2 * (g * (C₀ ^ 2 * γ)) by ring]
      have hm := hmom M x l g (sideCube y s) hQ hp hε (mul_nonneg hCcov hγ.le)
        (fun k hk ↦ (hscale k hk).2 x (sideCube y s) hQ.1 hQ.2.1 hQ.2.2) hsmall hτ hcov' ζ
      refine hm.trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)
      have htaylor := fresh_taylor_range hγ hC₀pos.le hg₁ hg' (hhγ.trans (min_le_left _ _)) hsmall
      refine (add_le_add (mul_le_mul_of_nonneg_left htaylor hCv) le_rfl).trans ?_
      calc
        _ = Cmom * (p ^ 2 * γ) := by dsimp [Cmom]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hCmomC (by positivity)).trans_eq (by ring)

end

end AnomalousScaling.Provider
