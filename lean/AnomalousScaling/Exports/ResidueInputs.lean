module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.betaAt
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Frozen.first_scales
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.recurrence
import AnomalousScaling.Frozen.residueScale_step
import AnomalousScaling.Proof.Recurrence.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inputs to the induction along a residue

AZ, `sections/04-proof.tex:196-198`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Exports

/-- Choose the induction parameters and supply the first scales, mean bounds and recurrence of
Lemma 4.2. The caller chooses its cutoff `D` after the induction parameters are fixed. -/
theorem residueInputs_of_le_blockLength (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ j J₀ : ℕ, 4 ≤ j ∧ j + 2 ≤ J₀ ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ D : ℝ, 1 ≤ D →
    ∃ c γ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      (0 < blockLength κ γ ∧ γ * blockLength κ γ ^ 9 ≤ 1 ∧
        D * p ^ 2 * γ * blockLength κ γ ≤ 1 ∧ K * Real.sqrt γ ≤ 1 / 8) ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      (∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
        0 < structureFunction M n e e' p (n + 2 + g) ∧
        structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
        |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ K * p * Real.sqrt γ) ∧
    ∀ r : Fin (blockLength κ M.gamma).toNat, ∃ μ : ℕ → ℝ,
      (∀ a : ℕ, |betaAt M (residueScale n (blockLength κ M.gamma) r a)| ≤ K * Real.sqrt γ) ∧
      (∀ b, J₀ ≤ b → |μ b| ≤ K * γ * blockLength κ γ ^ 4) ∧
      (∀ b, J₀ ≤ b →
        |(1 + betaAt M (residueScale n (blockLength κ M.gamma) r ((b - 1 - j : ℕ) : ℤ))) * μ b -
          betaAt M (residueScale n (blockLength κ M.gamma) r b) +
          betaAt M (residueScale n (blockLength κ M.gamma) r ((b - 1 : ℕ) : ℤ))| ≤ K * γ) ∧
      (∀ b : ℕ, J₀ ≤ b → AlmostMonotone M n e e' p κ r 2 (b - 1) →
        structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b) < ⊤ ∧
        |(structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b)).toReal -
            Real.exp (growthExponent d p * tau M.nu γ cstar
              (residueScale n (blockLength κ M.gamma) r (b - 1)) (blockLength κ γ).toNat) *
              (structureFunction M n e e' p
                (residueScale n (blockLength κ M.gamma) r (b - 1))).toReal -
            p * μ b * (structureFunction M n e e' p
              (residueScale n (blockLength κ M.gamma) r (b - 1 - j))).toReal| ≤
          K * p ^ 2 * γ * (structureFunction M n e e' p
            (residueScale n (blockLength κ M.gamma) r (b - 1))).toReal) := by
  obtain ⟨Js, hstart⟩ := first_scales d hd cstar hcstar κ hκ
  obtain ⟨Jm, hmean⟩ := coarse_slope_mean d hd cstar hcstar κ hκ
  obtain ⟨Jr, hrec⟩ := recurrence d hd cstar hcstar κ hκ
  let J := max 1 (max Js (max Jm Jr))
  let j := 2 * J + 2
  let J₀ := j + J + 1
  have hJs : Js ≤ J := by omega
  have hJm : Jm ≤ J := by omega
  have hJr : Jr ≤ J := by omega
  have hj : 4 ≤ j := by omega
  have hJ₀ : j + 2 ≤ J₀ := by omega
  obtain ⟨Cs, cs, hCs, hcs, hcs1, hstart⟩ := hstart J j J₀ hJs le_rfl rfl
  obtain ⟨Cm, δm, hδm, hmean⟩ := hmean J j J₀ hJm le_rfl rfl
  obtain ⟨Cr, cr, -, hcr, -, hrec⟩ := hrec J j J₀ hJr le_rfl rfl
  obtain ⟨δi, Ci, hδi, -, -, hinner⟩ := (inner_smallest_scale d hd cstar hcstar).2
  let K := max (max Cs Cr) (max Cm Ci)
  have hKs : Cs ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKr : Cr ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKm : Cm ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKi : Ci ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := hCs.trans hKs
  refine ⟨j, J₀, hj, hJ₀, K, hK, ?_⟩
  intro D hD₁
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  let c := min (min cs cr) (Real.sqrt D)⁻¹
  have hc : 0 < c := lt_min (lt_min hcs hcr) (inv_pos.mpr (Real.sqrt_pos.mpr hD))
  have hccs : c ≤ cs := (min_le_left _ _).trans (min_le_left _ _)
  have hccr : c ≤ cr := (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := hccs.trans hcs1
  have hcD : D * c ^ 2 ≤ 1 := by
    have hsq : c ^ 2 ≤ (Real.sqrt D)⁻¹ ^ 2 := pow_le_pow_left₀ hc.le (min_le_right _ _) 2
    rw [inv_pow, Real.sq_sqrt hD.le] at hsq
    exact (mul_le_mul_of_nonneg_left hsq hD.le).trans_eq (mul_inv_cancel₀ hD.ne')
  obtain ⟨δs, hδs, hδsmax, hstart⟩ := hstart c hc hccs
  obtain ⟨δr, hδr, -, hrec⟩ := hrec c hc hccr
  obtain ⟨δh, hδh, -, hthreshold⟩ :=
    Range.exists_block_length_threshold hκ.1 0 zero_lt_one 9 zero_lt_one
  let δ := min δs (min δr (min δm (min δi δh)))
  have hδ : 0 < δ := lt_min hδs (lt_min hδr (lt_min hδm (lt_min hδi hδh)))
  have hδs' : δ ≤ δs := min_le_left _ _
  have hδr' : δ ≤ δr := (min_le_right _ _).trans (min_le_left _ _)
  have hδm' : δ ≤ δm := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδi' : δ ≤ δi :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδh' : δ ≤ δh :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
  let δ₀ := min δ ((1 / (8 * K)) ^ 2)
  have hroot : 0 < 1 / (8 * K) := by positivity
  have hδ₀ : 0 < δ₀ := lt_min hδ (pow_pos hroot 2)
  refine ⟨c, δ₀, hc, hc1, hδ₀, (min_le_left _ _).trans (hδs'.trans hδsmax), ?_⟩
  intro γ hγ hγ₀ p hp hpmax
  have hγδ : γ ≤ δ := hγ₀.trans (min_le_left _ _)
  have hγmax := hγδ.trans (hδs'.trans hδsmax)
  have hrange : (γ, p) ∈ admissibleRange κ c δs := ⟨hγ, hγδ.trans hδs', hp, hpmax⟩
  obtain ⟨hh, hh4, hprange, -⟩ := Proof.recurrence_blockLength_range hκ.1 hc hc1 hδsmax hrange
  let h := (blockLength κ γ).toNat
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hnine := (hthreshold γ hγ (hγδ.trans hδh') h hh).2
  rw [Real.rpow_one, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hnine
  have hsmall : D * p ^ 2 * γ * blockLength κ γ ≤ 1 := by
    rw [hhR]
    nlinarith only [hcD, mul_le_mul_of_nonneg_left hprange hD.le]
  have hKsγ : K * Real.sqrt γ ≤ 1 / 8 := calc
    _ ≤ K * (1 / (8 * K)) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
      rw [← Real.sqrt_sq hroot.le]
      exact Real.sqrt_le_sqrt (hγ₀.trans (min_le_right _ _))
    _ = _ := by field_simp
  refine ⟨⟨by omega, by rwa [hhR], hsmall, hKsγ⟩, ?_⟩
  intro M hM hR n e e' he he'
  have hstartK (a : ℕ) (ha : (a : ℤ) ≤ J₀ * blockLength κ γ) :
      0 < structureFunction M n e e' p (n + 2 + a) ∧
      structureFunction M n e e' p (n + 2 + a) < ⊤ ∧
      |Real.log ((structureFunction M n e e' p (n + 2 + a)).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) a| ≤ K * p * Real.sqrt γ := by
    obtain ⟨hpos, hfin, herr⟩ := hstart γ p hrange M hM hR n e e' he he' a ha
    exact ⟨hpos, hfin, herr.trans (by gcongr)⟩
  refine ⟨hstartK, ?_⟩
  intro r
  have hs (a : ℕ) (ha : J₀ ≤ a) := residueScale_step (n := n) r (j := j) (b := a) (by omega)
  classical
  let μ (a : ℕ) : ℝ := if ha : J₀ ≤ a then meanSlope M (hs a ha) else 0
  have hβ (a : ℕ) : |betaAt M (residueScale n (blockLength κ M.gamma) r a)| ≤ K * Real.sqrt γ :=
    ((hinner γ hγ (hγδ.trans hδi') M hM hR).1.1 _).trans
      (mul_le_mul_of_nonneg_right hKi (Real.sqrt_nonneg γ))
  have hmean' (a : ℕ) (ha : J₀ ≤ a) :=
    hmean γ hγ (hγδ.trans hδm') hγmax M hM hR n r a ha _ _ _ rfl rfl rfl (hs a ha)
  have hμ (a : ℕ) (ha : J₀ ≤ a) : |μ a| ≤ K * γ * blockLength κ γ ^ 4 := by
    simp only [μ, dite_eq_left ha]
    have H := hmean' a ha
    exact (H.2.2.1.trans H.2.2.2.1).trans (by rw [hhR]; gcongr)
  have hmeanK (a : ℕ) (ha : J₀ ≤ a) :
      |(1 + betaAt M (residueScale n (blockLength κ M.gamma) r ((a - 1 - j : ℕ) : ℤ))) * μ a -
          betaAt M (residueScale n (blockLength κ M.gamma) r a) +
          betaAt M (residueScale n (blockLength κ M.gamma) r ((a - 1 : ℕ) : ℤ))| ≤ K * γ := by
    have ha₁ : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
    have ha₂ : ((a - 1 - j : ℕ) : ℤ) = (a : ℤ) - 1 - j := by omega
    simp only [μ, dite_eq_left ha, ha₁, ha₂]
    exact (hmean' a ha).2.2.2.2.trans (by gcongr)
  have hrecK (a : ℕ) (ha : J₀ ≤ a) (H : AlmostMonotone M n e e' p κ r 2 (a - 1)) :
      structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a) < ⊤ ∧
      |(structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a)).toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar
            (residueScale n (blockLength κ M.gamma) r (a - 1)) h) *
            (structureFunction M n e e' p
                (residueScale n (blockLength κ M.gamma) r (a - 1))).toReal -
          p * μ a * (structureFunction M n e e' p
            (residueScale n (blockLength κ M.gamma) r (a - 1 - j))).toReal| ≤
        K * p ^ 2 * γ * (structureFunction M n e e' p
          (residueScale n (blockLength κ M.gamma) r (a - 1))).toReal := by
    obtain ⟨hfin, herr⟩ := hrec γ p ⟨hγ, hγδ.trans hδr', hp, hpmax⟩ M hM hR n e e' he he' r a ha
      H _ _ _ rfl rfl rfl (hs a ha)
    simp only [μ, dite_eq_left ha]
    exact ⟨hfin, herr.trans (by gcongr)⟩
  exact ⟨μ, hβ, hμ, hmeanK, hrecK⟩

end AnomalousScaling.Exports
