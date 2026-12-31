module

public import IntermittentField.Propagation.Law.Meas
public import IntermittentField.Propagation.Semigroup.Norm
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Propagation.Step.Main
import IntermittentField.Propagation.Step.StatHyp
import IntermittentField.Propagation.Law.Scales
import IntermittentField.Heights.Profile
import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Ceiling.Basic.Molecular

/-! # Step 2: the one-step estimate for the laws of one and two copies (`04:105`–`04:141`)

`pgstep_one_step` with the structure functions bounded by `gndesc_structureFn_le` (`H_s(n_j) ≤ B`):
`|⟨g⟩_s - ⟨g⟩_{s-h} - log (S_s / S_{s-h}) ⟨𝓛g⟩_{s-h}| ≤ e γ ‖g‖*`, for `pglawOne` (`N = 1`) and
`pglawTwo` (`N = 2`). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- **The one-step estimate on `Fin N → Fin r → Mat d`**, `N = 1, 2`, with the structure functions
bounded in terms of the height bound `B`. -/
theorem pglaw_step (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∀ (r : ℕ) (K R B : ℝ), ∃ Hstar e γ₀ : ℝ, 1 ≤ Hstar ∧ 0 ≤ e ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ D : Design d r, r ≠ 0 → D.HasMarginalConstant K → (∀ j, nflat ≤ D.slot j) →
    ∀ m s : ℤ, s ≤ m → D.ambient + 2 + j₁ * blockLength κ γ ≤ s →
      (∀ j, height M.nu γ cstar m (D.slot j) ≤ B) →
    (∀ g : (Fin 1 → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ⊤ →
      |∫ x, g x ∂pglawOne M D s - ∫ x, g x ∂pglawOne M D (s - blockLength κ γ) -
        (Real.log (profile M.nu γ cstar (s : ℝ)) -
          Real.log (profile M.nu γ cstar ((s - blockLength κ γ : ℤ) : ℝ))) *
          ∫ x, pgsemiL g x ∂pglawOne M D (s - blockLength κ γ)| ≤ e * γ * (pgsemiNorm g).toReal) ∧
    (∀ g : (Fin 2 → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ⊤ →
      |∫ x, g x ∂pglawTwo M D s - ∫ x, g x ∂pglawTwo M D (s - blockLength κ γ) -
        (Real.log (profile M.nu γ cstar (s : ℝ)) -
          Real.log (profile M.nu γ cstar ((s - blockLength κ γ : ℤ) : ℝ))) *
          ∫ x, pgsemiL g x ∂pglawTwo M D (s - blockLength κ γ)| ≤ e * γ * (pgsemiNorm g).toReal) := by
  obtain ⟨Hs1, hH1, J₁, hcore⟩ := pgstep_one_step d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ r K R B ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := hcore J j₀ j₁ hJ hJ1 hj₀ hj₁
  obtain ⟨Hs2, hH2, Cs, γs, hγs, Hg⟩ := gndesc_structureFn_le d hd cstar hcstar κ hκ B 2 le_rfl
  refine ⟨max Hs1 Hs2, |C| * |K| * (2 * r * |Cs|), min γ₀ γs, le_max_of_le_left hH1, by positivity,
    lt_min hγ₀ hγs, ?_⟩
  intro γ hγ hγle hh M hM hRot nflat hflat D hr hK hnf m s hsm hamb hB
  have := neZero_of_model M
  have hR0 : 0 ≤ R := (molecularRatio_nonneg M.nu hγ hcstar.1 _).trans hflat
  have hh1 : Hs1 * (1 + R) ≤ blockLength κ γ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hh
  have hh2 : Hs2 * (1 + R) ≤ blockLength κ γ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hh
  have hh0 : (0 : ℤ) ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  obtain ⟨j0⟩ : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  have hnfa : nflat ≤ D.ambient := (hnf j0).trans (D.slot_le j0)
  have hj₁h : (j₁ : ℤ) * blockLength κ γ = j₀ * blockLength κ γ + J * blockLength κ γ + blockLength κ γ := by rw [hj₁]; push_cast; ring
  have hj0h : (0 : ℤ) ≤ j₀ * blockLength κ γ := mul_nonneg (by positivity) hh0
  have hJh : (0 : ℤ) ≤ J * blockLength κ γ := mul_nonneg (by positivity) hh0
  have hm : nflat + 2 + j₁ * blockLength κ γ ≤ s := by linarith
  have hDm : D.ambient + 2 ≤ s := by linarith
  have hDL : D.ambient + 2 ≤ s - blockLength κ γ := by linarith
  have hL : ∀ j, D.slot j + 2 ≤ s - blockLength κ γ := fun j ↦ by linarith [D.slot_le j]
  have hL' : ∀ j, D.slot j + 2 ≤ s - blockLength κ γ - j₀ * blockLength κ γ := fun j ↦ by linarith [D.slot_le j]
  obtain ⟨e', he'⟩ : ∃ e' : Vec d, vecNorm e' = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, bkrem_vecNorm_single _⟩
  obtain ⟨P1, P2⟩ := H R hR0 γ hγ (hγle.trans (min_le_left _ _)) hh1 M hM hRot nflat hflat s hm e' he' r D K
    hK hnf hamb hDm hDL hL hL'
  have hS : ∀ j, structureFn M e' 2 (s - blockLength κ γ) (D.slot j) (hL j) ≤ ENNReal.ofReal Cs ∧
      structureFn M e' 2 (s - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j) ≤ ENNReal.ofReal Cs := fun j ↦ by
    have hρ : molecularRatio M.nu γ cstar (D.slot j + 2) ≤ R :=
      (pglaw_molecular_anti _ hγ hcstar.1 (by linarith [hnf j])).trans hflat
    have hγ' := hγle.trans (min_le_right _ _)
    exact ⟨Hg R hR0 γ hγ hγ' hh2 M hM hRot _ _ hρ
      ((gndesc_height_mono hγ hcstar.1 (hL j) (by linarith)).trans (hB j)) (hL j) e' he',
      Hg R hR0 γ hγ hγ' hh2 M hM hRot _ _ hρ
      ((gndesc_height_mono hγ hcstar.1 (hL' j) (by linarith)).trans (hB j)) (hL' j) e' he'⟩
  have hSum : ∑ j, (structureFn M e' 2 (s - blockLength κ γ) (D.slot j) (hL j) +
      structureFn M e' 2 (s - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)) ≤ ENNReal.ofReal (2 * r * |Cs|) := by
    calc _ ≤ ∑ _j : Fin r, ENNReal.ofReal (2 * |Cs|) := Finset.sum_le_sum fun j _ ↦ by
          calc _ ≤ ENNReal.ofReal |Cs| + ENNReal.ofReal |Cs| :=
                add_le_add ((hS j).1.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
                  ((hS j).2.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
            _ = _ := by
              rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; congr 1; ring
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
  have wrap : ∀ {x n : ℝ}, 0 ≤ n → ENNReal.ofReal |x| ≤ ENNReal.ofReal (C * K * n * γ) *
      ∑ j, (structureFn M e' 2 (s - blockLength κ γ) (D.slot j) (hL j) +
        structureFn M e' 2 (s - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)) → |x| ≤ |C| * |K| * (2 * r * |Cs|) * γ * n :=
    fun {x n} hn hP ↦ by
    have hCK : C * K * n * γ ≤ |C| * |K| * n * γ := by
      have := (le_abs_self (C * K)).trans (abs_mul C K).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hn) hγ.le
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    calc ENNReal.ofReal |x| ≤ _ := hP
      _ ≤ ENNReal.ofReal (|C| * |K| * n * γ) * ENNReal.ofReal (2 * r * |Cs|) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hCK) hSum
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  refine ⟨fun g hg hgn ↦ ?_, fun g hg hgn ↦ ?_⟩
  · set g₁ : (Fin r → Mat d) → ℝ := fun U ↦ g (fun _ ↦ U) with hg₁def
    have hg₁ : ContDiff ℝ 4 g₁ := hg.comp (contDiff_pi.2 fun _ ↦ contDiff_id)
    have hgeq : (fun W : Fin 1 → Fin r → Mat d ↦ g₁ (W 0)) = g := by
      funext W; simp only [hg₁def]; congr 1; funext i; rw [Subsingleton.elim i 0]
    have hn1 : pgsemiNorm (fun W : Fin 1 → Fin r → Mat d ↦ g₁ (W 0)) ≠ ⊤ := hgeq ▸ hgn
    have key := P1 g₁ hg₁ hn1
    rw [hgeq] at key
    have e1 : ∫ U, g₁ U ∂designLaw M D s hDm = ∫ x, g x ∂pglawOne M D s :=
      (pglawOne_integral M D hDm hg.continuous).symm
    have e2 : ∫ U, g₁ U ∂designLaw M D (s - blockLength κ γ) hDL = ∫ x, g x ∂pglawOne M D (s - blockLength κ γ) :=
      (pglawOne_integral M D hDL hg.continuous).symm
    have e3 : ∫ U, generator g₁ U ∂designLaw M D (s - blockLength κ γ) hDL = ∫ x, pgsemiL g x ∂pglawOne M D (s - blockLength κ γ) := by
      rw [pglawOne_integral M D hDL (pgsemiL_continuous hg)]
      refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
      have := pgsemi_generator_one (hg₁.of_le (by norm_num)) (fun _ ↦ U)
      rw [hgeq] at this
      exact this.symm
    have hp := profile_pos (ν := M.nu) hγ hcstar.1
    rw [Real.log_div (hp _).ne' (hp _).ne', e1, e2, e3] at key
    have := wrap ENNReal.toReal_nonneg key
    simp only [Int.cast_sub]
    exact this
  · have key := P2 g hg hgn
    have e1 := pglawTwo_integral M D hDm hg.continuous
    have e2 := pglawTwo_integral M D hDL hg.continuous
    have e3 := pglawTwo_integral M D hDL (pgsemiL_continuous hg)
    have hp := profile_pos (ν := M.nu) hγ hcstar.1
    rw [Real.log_div (hp _).ne' (hp _).ne', ← e1, ← e2, ← e3] at key
    have := wrap ENNReal.toReal_nonneg key
    simp only [Int.cast_sub]
    exact this

end IntermittentField
