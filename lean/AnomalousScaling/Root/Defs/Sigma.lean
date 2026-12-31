module

public import AnomalousScaling.Common.Range.Arithmetic
public import AnomalousScaling.Frozen.Defs.blockLength
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Disorder.Cstar
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section4.Provider.Annular.ShomContinuityUngated

/-!
# The effective diffusivities over small ranges of scales

AZ `sections/07-root.tex:18-24`, (e.root.sigma), for ABK26's `σ̄_l`: from ABK26's induction
bounds and the continuity of the running diffusivity.
-/

public section

open Algsuperdiff.Section3

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- The model profile `S_m = (ν² + c_* γ⁻¹ 3^{2γm})^{1/2}`. -/
private theorem rootSigmaProfile (ν : ℝ) {cstar γ : ℝ} (hc : 0 ≤ cstar) (hγ : 0 < γ)
    {l l' : ℤ} (hll : l ≤ l') :
    let S : ℤ → ℝ := fun m ↦ Real.sqrt (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)))
    (∀ m : ℤ, Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤ S m) ∧
      S l ≤ S l' ∧ S l' ≤ (3 : ℝ) ^ (γ * ((l' : ℝ) - l)) * S l := by
  intro S
  have hsq : ∀ t : ℝ, ((3 : ℝ) ^ (γ * t)) ^ 2 = (3 : ℝ) ^ (2 * γ * t) := fun t ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_three]
    congr 1
    push_cast
    ring
  have hl : (l : ℝ) ≤ l' := by exact_mod_cast hll
  have hcγ : 0 ≤ cstar * γ⁻¹ := mul_nonneg hc (inv_nonneg.2 hγ.le)
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hc, Real.sq_sqrt hγ.le, hsq]
    exact le_add_of_nonneg_left (sq_nonneg ν)
  · refine Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hcγ))
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · have hq : 1 ≤ (3 : ℝ) ^ (γ * ((l' : ℝ) - l)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le (sub_nonneg.2 hl))
    have hsplit : (3 : ℝ) ^ (2 * γ * (l' : ℝ)) =
        ((3 : ℝ) ^ (γ * ((l' : ℝ) - l))) ^ 2 * (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by
      rw [hsq, ← Real.rpow_add three_pos]
      congr 1
      ring
    rw [← Real.sqrt_sq (zero_le_one.trans hq), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ν ^ 2 ≤ ((3 : ℝ) ^ (γ * ((l' : ℝ) - l))) ^ 2 * ν ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg ν) (one_le_pow₀ hq)
    rw [hsplit, mul_add]
    exact add_le_add h1 (le_of_eq (by ring))

/-- **(e.root.sigma)** (`07:18-23`): for small `γ` and integers `l ≤ l'`,
`σ̄_l⁻¹ 3^{γl} ≤ 2 c_*^{-1/2} √γ`, `σ̄_l ≤ 2σ̄_{l'} ≤ 4·3^{γ(l'-l)} σ̄_l` and
`Θ_{l,l'} ≤ C γ (l' - l + |log γ|²) 3^{γ(l'-l)}`. -/
theorem sigmaBar_root_bounds (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ → ∀ l l' : ℤ, l ≤ l' →
        (Annealed.sigmaBar M l : ℝ)⁻¹ * (3 : ℝ) ^ (M.gamma * (l : ℝ)) ≤
            2 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma ∧
          (Annealed.sigmaBar M l : ℝ) ≤ 2 * (Annealed.sigmaBar M l' : ℝ) ∧
          2 * (Annealed.sigmaBar M l' : ℝ) ≤
            4 * (3 : ℝ) ^ (M.gamma * ((l' : ℝ) - l)) * (Annealed.sigmaBar M l : ℝ) ∧
          |(Annealed.sigmaBar M l' : ℝ) / (Annealed.sigmaBar M l : ℝ) - 1| +
              |(Annealed.sigmaBar M l : ℝ) / (Annealed.sigmaBar M l' : ℝ) - 1| ≤
            C * M.gamma * ((l' : ℝ) - l + |Real.log M.gamma| ^ 2) *
              (3 : ℝ) ^ (M.gamma * ((l' : ℝ) - l)) := by
  obtain ⟨Ci, hCi, hind⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  obtain ⟨Cd, hCd6, -, hdef⟩ :=
    Algsuperdiff.Section4.Provider.Annular.exists_sigmaBar_defect_ge d 0
  have hCd : 0 < Cd := by linarith only [hCd6]
  set γ₀ : ℝ := min (min ((Ci⁻¹) ^ 10 * cstar ^ 10) ((Cd⁻¹) ^ 10 * cstar ^ 10))
    ((cstar ^ 2 / (16 * Ci)) ^ 4) with hγ₀
  refine ⟨max 1 (Cd * (1 + (cstar ^ 2)⁻¹)), γ₀, le_max_left _ _,
    lt_min (lt_min (by positivity) (by positivity)) (by positivity),
    fun M hM hγM l l' hll ↦ ?_⟩
  set γ := M.gamma with hγdef
  have hγ : 0 < γ := M.shellPrefix.gamma_pos
  have hl : (l : ℝ) ≤ l' := by exact_mod_cast hll
  -- the relative error of the model profile is at most `1/4`
  set ε : ℝ := Ci * cstar⁻¹ ^ 2 * Real.sqrt γ * |Real.log γ| with hε
  have hε0 : 0 ≤ ε := by positivity
  have hγ1 : γ ≤ 1 := M.shellPrefix.gamma_le_quarter.trans (by norm_num)
  have hε4 : ε ≤ 1 / 4 := by
    set q : ℝ := γ ^ (1 / 4 : ℝ) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hγ _
    have hq4 : q ^ 4 = γ := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
      norm_num
    have hsqrt : Real.sqrt γ = q ^ 2 := by
      rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg q)]
    have hlog : |Real.log γ| ≤ 4 * q⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ1), ← hq4, Real.log_pow]
      have h := Real.log_le_self (inv_nonneg.2 hq0.le)
      rw [Real.log_inv] at h
      push_cast
      linarith only [h]
    have hqs : q ≤ cstar ^ 2 / (16 * Ci) := by
      refine (pow_le_pow_iff_left₀ hq0.le (by positivity) four_ne_zero).1 ?_
      rw [hq4]
      exact hγM.trans (min_le_right _ _)
    calc ε ≤ Ci * cstar⁻¹ ^ 2 * q ^ 2 * (4 * q⁻¹) := by
          rw [hε, hsqrt]
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * Ci * cstar⁻¹ ^ 2 * q := by field_simp
      _ ≤ 4 * Ci * cstar⁻¹ ^ 2 * (cstar ^ 2 / (16 * Ci)) :=
          mul_le_mul_of_nonneg_left hqs (by positivity)
      _ = 1 / 4 := by
          field_simp
          norm_num
  have hI := (hind M (by rw [hM]; exact hγM.trans ((min_le_left _ _).trans (min_le_left _ _)))).2
  rw [hM] at hI
  set S : ℤ → ℝ := fun m ↦
    Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) with hS
  obtain ⟨hlow, hmono, hgrow⟩ := rootSigmaProfile M.nu hc.le hγ hll
  have hσ : ∀ m : ℤ, 0 < (Annealed.sigmaBar M m : ℝ) := fun m ↦ (Annealed.sigmaBar M m).2
  have hclose : ∀ m : ℤ, (3 / 4) * (Annealed.sigmaBar M m : ℝ) ≤ S m ∧
      S m ≤ (5 / 4) * (Annealed.sigmaBar M m : ℝ) := fun m ↦ by
    have h := abs_le.1 ((hI m).trans (mul_le_mul_of_nonneg_right hε4 (hσ m).le))
    simp only [hS]
    constructor <;> linarith only [h.1, h.2]
  have hq : 0 ≤ (3 : ℝ) ^ (γ * ((l' : ℝ) - l)) := Real.rpow_nonneg zero_le_three _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
        2 * (Annealed.sigmaBar M l : ℝ) :=
      (hlow l).trans ((hclose l).2.trans (by linarith only [hσ l]))
    have hsc : 0 < Real.sqrt cstar := Real.sqrt_pos.2 hc
    have hsg : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (inv_nonneg.2 hsc.le) hsg.le)
    have h3 : (Real.sqrt cstar)⁻¹ * Real.sqrt γ *
        (Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ))) =
        (3 : ℝ) ^ (γ * (l : ℝ)) := by
      field_simp
    rw [h3] at h2
    rw [inv_mul_le_iff₀ (hσ l)]
    exact h2.trans_eq (by ring)
  · have h := (hclose l).1.trans (hmono.trans (hclose l').2)
    linarith only [h, hσ l']
  · have h := (hclose l').1.trans (hgrow.trans (mul_le_mul_of_nonneg_left (hclose l).2 hq))
    have h' := mul_nonneg hq (hσ l).le
    linarith only [h, h']
  · have h := hdef M (by rw [hM]; exact hγM.trans ((min_le_left _ _).trans (min_le_right _ _)))
      l' l hll
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, hM] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hq)
    have hll0 : 0 ≤ (l' : ℝ) - l := sub_nonneg.2 hl
    have hmin : min 1 (γ * ((l' : ℝ) - l) + (cstar ^ 2)⁻¹ * (γ * |Real.log γ| ^ 2)) ≤
        (1 + (cstar ^ 2)⁻¹) * (γ * ((l' : ℝ) - l + |Real.log γ| ^ 2)) := by
      refine (min_le_right _ _).trans ?_
      have h1 : 0 ≤ (cstar ^ 2)⁻¹ * (γ * ((l' : ℝ) - l)) := by positivity
      have h2 : 0 ≤ γ * |Real.log γ| ^ 2 := by positivity
      linarith only [h1, h2]
    refine (mul_le_mul_of_nonneg_left hmin hCd.le).trans ?_
    rw [← mul_assoc, mul_assoc (max _ _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `Θ_{l,l'} ≤ C γ h²` when `l' - l ≤ 2 N_* h` (`07:24`). -/
theorem sigmaBar_root_defect_le (d : ℕ) {cstar κ : ℝ} (hc : 0 < cstar) (hκ : 2 / 3 < κ)
    (hκ1 : κ < 1) (Nstar : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ → ∀ h : ℕ,
        (h : ℤ) = AnomalousScaling.blockLength κ M.gamma → ∀ l l' : ℤ, l ≤ l' → l' - l ≤ 2 * Nstar * h →
          |(Annealed.sigmaBar M l' : ℝ) / (Annealed.sigmaBar M l : ℝ) - 1| +
              |(Annealed.sigmaBar M l : ℝ) / (Annealed.sigmaBar M l' : ℝ) - 1| ≤
            C * M.gamma * (h : ℝ) ^ 2 := by
  obtain ⟨C, γ₀, hC, hγ₀, hmain⟩ := sigmaBar_root_bounds d hc
  have h81 : (1 : ℝ) ≤ (3 : ℝ) ^ (4 * (Nstar : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨C * (2 * Nstar + 4) * (3 : ℝ) ^ (4 * (Nstar : ℝ)), min γ₀ (1 / 256), ?_,
    lt_min hγ₀ (by norm_num), fun M hM hγM h hh l l' hll hrange ↦ ?_⟩
  · have h4 : (1 : ℝ) ≤ 2 * Nstar + 4 := by
      have : (0 : ℝ) ≤ Nstar := Nat.cast_nonneg _
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC h4) h81
  have hγ : 0 < M.gamma := M.shellPrefix.gamma_pos
  have h256 : M.gamma ≤ 1 / 256 := hγM.trans (min_le_right _ _)
  have hγ1 : M.gamma ≤ 1 := h256.trans (by norm_num)
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast AnomalousScaling.Range.four_le_block_length hγ h256 hκ hh
  have hlogh := (AnomalousScaling.Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ hh)
  have hlog : |Real.log M.gamma| ≤ 2 * h := hlogh.1.trans hlogh.2
  -- `γ h ≤ 2`
  have hγh : M.gamma * h ≤ 2 := by
    have hup := (AnomalousScaling.Range.block_length_bounds hh).2
    have h3 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le three_pos]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have hlb : |Real.logb 3 M.gamma| ≤ |Real.log M.gamma| := by
      rw [← Real.log_div_log, abs_div, abs_of_pos (zero_lt_one.trans_le h3)]
      exact div_le_self (abs_nonneg _) h3
    have hγlog : M.gamma * |Real.log M.gamma| ≤ 1 := by
      have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 hγ)
      rw [Real.log_inv] at h5
      rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ1)]
      have h6 := mul_le_mul_of_nonneg_left h5 hγ.le
      rw [mul_sub, mul_inv_cancel₀ hγ.ne', mul_one] at h6
      linarith only [h6, hγ]
    have h7 : (h : ℝ) ≤ |Real.log M.gamma| + 1 := hup.trans (add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) hκ1.le).trans hlb) le_rfl)
    have h8 := mul_le_mul_of_nonneg_left h7 hγ.le
    rw [mul_add, mul_one] at h8
    linarith only [h8, hγlog, hγ1]
  have hr : (l' : ℝ) - l ≤ 2 * Nstar * h := by exact_mod_cast hrange
  have hll0 : (0 : ℝ) ≤ (l' : ℝ) - l := sub_nonneg.2 (by exact_mod_cast hll)
  have hpow : (3 : ℝ) ^ (M.gamma * ((l' : ℝ) - l)) ≤ (3 : ℝ) ^ (4 * (Nstar : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    refine (mul_le_mul_of_nonneg_left hr hγ.le).trans ?_
    have h9 := mul_le_mul_of_nonneg_left hγh (show (0 : ℝ) ≤ 2 * Nstar by positivity)
    linarith only [h9]
  have hsum : (l' : ℝ) - l + |Real.log M.gamma| ^ 2 ≤ (2 * Nstar + 4) * (h : ℝ) ^ 2 := by
    have h1 : (h : ℝ) ≤ (h : ℝ) ^ 2 := le_self_pow₀ (by linarith only [h4]) two_ne_zero
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hlog 2
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * Nstar by positivity)
    linarith only [hr, h2, h3]
  refine ((hmain M hM (hγM.trans (min_le_left _ _)) l l' hll).2.2.2).trans ?_
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  calc C * M.gamma * ((l' : ℝ) - l + |Real.log M.gamma| ^ 2) *
        (3 : ℝ) ^ (M.gamma * ((l' : ℝ) - l))
      ≤ C * M.gamma * ((2 * Nstar + 4) * (h : ℝ) ^ 2) * (3 : ℝ) ^ (4 * (Nstar : ℝ)) := by
        have := Real.rpow_nonneg zero_le_three (M.gamma * ((l' : ℝ) - l))
        have := mul_nonneg hC0 hγ.le
        gcongr
    _ = _ := by ring

end AnomalousScaling.Root
