module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Exports.Normalized
import AnomalousScaling.Exports.ResidueInputs
import AnomalousScaling.Frozen.tau_properties
import IntermittentField.Frozen.structureFn_eq_structureFunction

/-!
# (e.ex.step): the normalized one-block inequality at positive viscosity (08:15-19)

Under the molecular condition at `n` (`ϱ_{n+2} ≤ 1/h`), at every scale `m = n + 2 + g` with
`g ≥ (j₁ - 1) h`,
`𝒮^ν_p(m + h; n)/(1+β)^p ≤ (3^{γ A_d(p) h} + C p² γ) 𝒮^ν_p(m; n)/(1+β')^p`, where `1 + β = b_{m+h}` and
`1 + β' = b_m` are the mean factors of the cells `□_{m-2}` (`meanFactor`, AZ `betaAt`).
This is AZ (4.8) (`normalized_ratio_and_monotone`) with the hypotheses of Lemma 4.2 supplied by
`residueInputs_of_le_blockLength`, and the multiplier `e^{A τ} ≤ 3^{γ A h}` by `tau_properties`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- (e.ex.step) (08:15-19). `h = blockLength κ γ`; the scale `m = n + 2 + g`, and `m + h` is
`n + 2 + (g + h)`. -/
theorem exconv_step (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∃ j₁ : ℕ, 1 ≤ j₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (blockLength κ γ : ℝ) →
      ∀ g : ℕ, (j₁ - 1) * (blockLength κ γ).toNat ≤ g →
        0 < structureFn M e' p (n + 2 + g) n (by omega) ∧
        structureFn M e' p (n + 2 + g) n (by omega) < ⊤ ∧
        0 < structureFn M e' p (n + 2 + ((g + (blockLength κ γ).toNat : ℕ) : ℤ)) n (by omega) ∧
        structureFn M e' p (n + 2 + ((g + (blockLength κ γ).toNat : ℕ) : ℤ)) n (by omega) < ⊤ ∧
        0 < meanFactor M (n + 2 + g) ∧
        0 < meanFactor M (n + 2 + ((g + (blockLength κ γ).toNat : ℕ) : ℤ)) ∧
        (structureFn M e' p (n + 2 + ((g + (blockLength κ γ).toNat : ℕ) : ℤ)) n
            (by omega)).toReal /
          meanFactor M (n + 2 + ((g + (blockLength κ γ).toNat : ℕ) : ℤ)) ^ p ≤
        ((3 : ℝ) ^ (γ * growthExponent d p * (blockLength κ γ : ℝ)) + C * p ^ 2 * γ) *
          ((structureFn M e' p (n + 2 + g) n (by omega)).toReal /
            meanFactor M (n + 2 + g) ^ p) := by
  obtain ⟨j, J₀, hj, hJ₀, K, hK, hinputs⟩ :=
    AnomalousScaling.Exports.residueInputs_of_le_blockLength d hd cstar hcstar κ hκ
  obtain ⟨C', hnorm⟩ := AnomalousScaling.Exports.normalized_ratio_and_monotone d hd cstar hcstar κ hκ
    j J₀ hj hJ₀ K hK
  let D := max 1 C'
  have hD₁ : 1 ≤ D := le_max_left _ _
  obtain ⟨c, δ, hc, hc1, hδ, hδmax, hinputs⟩ := hinputs D hD₁
  obtain ⟨δh, hδh, -, hthr⟩ := Range.exists_block_length_threshold hκ.1 (max 2 (2 * D))
    zero_lt_one 0 zero_lt_one
  refine ⟨min δ δh, c, D, lt_min hδ hδh, hc, zero_lt_one.trans_le hD₁, J₀, by omega, ?_⟩
  intro γ hγ hγδ M hM hR e' he' p hp hpmax n hmol g hg
  have hγ1 : γ ≤ δ := hγδ.trans (min_le_left _ _)
  have hγ2 : γ ≤ δh := hγδ.trans (min_le_right _ _)
  obtain ⟨⟨hblock, hnine, hsmallD, hK8⟩, hinputs⟩ := hinputs γ hγ hγ1 p hp hpmax
  obtain ⟨hstartK, hresidue⟩ := hinputs M hM hR n e' e' he' he'
  have hγmax := hγ1.trans hδmax
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hblock.le
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hhM : blockLength κ M.gamma = (h : ℤ) := by rw [hM.1]; exact hh.symm
  have hth := (hthr γ hγ hγ2 h hh).1
  have hh2 : (2 : ℝ) ≤ h := (le_max_left _ _).trans hth
  have hh2C : 2 * D ≤ (h : ℝ) := (le_max_right _ _).trans hth
  have hhpos : 0 < h := by
    have : (0 : ℝ) < h := by linarith
    exact_mod_cast this
  have hC'D : C' ≤ D := le_max_right _ _
  have hρ0 : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  have hρ1 : molecularRatio M.nu γ cstar (n + 2) ≤ 1 := by
    rw [hhR] at hmol
    refine hmol.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  have hbig : C' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ := by
    rw [hhR]
    nlinarith [mul_le_mul_of_nonneg_right hC'D (by linarith : 0 ≤ 1 + molecularRatio M.nu γ cstar (n + 2))]
  have hsmall : C' * p ^ 2 * γ * (blockLength κ γ : ℝ) ≤ 1 :=
    (show C' * p ^ 2 * γ * (blockLength κ γ : ℝ) ≤ D * p ^ 2 * γ * (blockLength κ γ : ℝ) by
      gcongr).trans hsmallD
  have hε : C' * p ^ 2 * γ ≤ D * p ^ 2 * γ := by gcongr
  have hε2 : D * p ^ 2 * γ ≤ 1 / 2 := by
    have h1 : D * p ^ 2 * γ * h ≤ 1 := by rw [← hhR]; exact hsmallD
    have h3 : 0 ≤ D * p ^ 2 * γ := by positivity
    by_contra hcon
    nlinarith [not_le.1 hcon]
  -- the residue of `g`
  let r : Fin (blockLength κ M.gamma).toNat := ⟨g % h, by rw [hM.1]; exact Nat.mod_lt _ hhpos⟩
  obtain ⟨μ, hβ, hμ, hmeanK, hrecK⟩ := hresidue r
  let β (a : ℕ) := betaAt M (residueScale n (blockLength κ M.gamma) r a)
  obtain ⟨hratio, -⟩ := hnorm γ hγ hγmax M hM hR n e' e' he' he' p hp r hnine hsmall hbig hstartK
    β μ hβ hμ hmeanK hrecK
  have hγ256 : γ ≤ 1 / 256 := hγmax
  let a := g / h
  have hb : J₀ ≤ a + 1 := by
    have := (Nat.le_div_iff_mul_le hhpos).2 hg
    omega
  have hga : g % h + a * h = g := by
    have := Nat.mod_add_div g h
    rw [mul_comm]
    exact this
  have hs0 : residueScale n (blockLength κ M.gamma) r ((a : ℕ) : ℤ) = n + 2 + g := by
    simp only [residueScale, hhM, r]
    have : ((g % h : ℕ) : ℤ) + (a : ℤ) * h = g := by exact_mod_cast hga
    linarith
  have hs1 : residueScale n (blockLength κ M.gamma) r (((a + 1 : ℕ) : ℤ)) =
      n + 2 + ((g + h : ℕ) : ℤ) := by
    simp only [residueScale, hhM, r]
    have : ((g % h : ℕ) : ℤ) + (a : ℤ) * h = g := by exact_mod_cast hga
    push_cast
    linarith
  have hsm : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
  have hgh : n + 2 ≤ n + 2 + (g : ℤ) := by omega
  have hgh' : n + 2 ≤ n + 2 + ((g + h : ℕ) : ℤ) := by omega
  have hS0 : structureFunction M n e' e' p (residueScale n (blockLength κ M.gamma) r ((a : ℕ) : ℤ)) =
      structureFn M e' p (n + 2 + g) n hgh := by
    rw [hs0]
    exact (structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ256⟩ M hM hR n e' e' he' he' p
      hp _ hgh).symm
  have hS1 : structureFunction M n e' e' p (residueScale n (blockLength κ M.gamma) r (((a + 1 : ℕ) : ℤ))) =
      structureFn M e' p (n + 2 + ((g + h : ℕ) : ℤ)) n hgh' := by
    rw [hs1]
    exact (structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ256⟩ M hM hR n e' e' he' he' p
      hp _ hgh').symm
  have hB0 : 1 + β a = meanFactor M (n + 2 + g) := by simp only [β, meanFactor, hs0]
  have hB1 : 1 + β (a + 1) = meanFactor M (n + 2 + ((g + h : ℕ) : ℤ)) := by
    simp only [β, meanFactor, hs1]
  obtain ⟨hy0, hyb⟩ := hratio (a + 1) hb
  simp only [Nat.add_sub_cancel, hsm, hS0, hS1, hB0, hB1] at hy0 hyb
  rw [hs0] at hyb
  have hβ' : ∀ a' : ℕ, 7 / 8 ≤ 1 + β a' := fun a' ↦ by
    have := (abs_le.1 ((hβ a').trans hK8)).1
    linarith
  have hBp0 : 0 < meanFactor M (n + 2 + g) := by rw [← hB0]; linarith [hβ' a]
  have hBp1 : 0 < meanFactor M (n + 2 + ((g + h : ℕ) : ℤ)) := by rw [← hB1]; linarith [hβ' (a + 1)]
  have hB0p := Real.rpow_pos_of_pos hBp0 p
  have hB1p := Real.rpow_pos_of_pos hBp1 p
  have hS0 := (div_pos_iff_of_pos_right hB0p).1 hy0
  have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  obtain ⟨-, htau, -⟩ := tau_properties cstar hcstar γ ⟨hγ, hγ256⟩ M.nu M.nu_pos
  obtain ⟨htau1, htau2⟩ := htau (n + 2 + g) h
  have hτ0 : 0 ≤ tau M.nu γ cstar (n + 2 + g) h := by
    refine le_trans ?_ htau1
    have := hcstar.1
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have : 0 ≤ molecularRatio M.nu γ cstar (n + 2 + g) := by
      unfold molecularRatio
      positivity
    positivity
  set E := Real.exp (growthExponent d p * tau M.nu γ cstar (n + 2 + g) h) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hA hτ0)
  have hE3 : E ≤ (3 : ℝ) ^ (γ * growthExponent d p * (blockLength κ γ : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num), hhR]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left htau2 hA]
  have hε1 : C' * p ^ 2 * γ ≤ 1 / 2 := hε.trans hε2
  set y0 := (structureFn M e' p (n + 2 + g) n hgh).toReal / meanFactor M (n + 2 + g) ^ p with hy0d
  set y1 := (structureFn M e' p (n + 2 + ((g + h : ℕ) : ℤ)) n hgh').toReal /
    meanFactor M (n + 2 + ((g + h : ℕ) : ℤ)) ^ p with hy1d
  obtain ⟨hlo, hhi⟩ := abs_le.1 hyb
  have hrat : 1 / 2 ≤ y1 / y0 := by linarith
  have hy1 : 0 < y1 := by
    have := (le_div_iff₀ hy0).1 hrat
    linarith
  have hS1 := (div_pos_iff_of_pos_right hB1p).1 hy1
  have hle : y1 ≤ (3 ^ (γ * growthExponent d p * (blockLength κ γ : ℝ)) + D * p ^ 2 * γ) * y0 := by
    have := (div_le_iff₀ hy0).1 (show y1 / y0 ≤ E + C' * p ^ 2 * γ by linarith)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hy0.le)
    linarith
  exact ⟨ENNReal.toReal_pos_iff.1 hS0 |>.1, (ENNReal.toReal_pos_iff.1 hS0).2,
    (ENNReal.toReal_pos_iff.1 hS1).1, (ENNReal.toReal_pos_iff.1 hS1).2, hBp0, hBp1, hle⟩

end IntermittentField
