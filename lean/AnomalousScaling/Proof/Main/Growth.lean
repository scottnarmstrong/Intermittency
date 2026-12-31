module

public import AnomalousScaling.Model.Block.Means
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Proof.Induction.Residue
import AnomalousScaling.Proof.Main.Normalization
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Step.Tau.Basic
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! # Theorem 1.3 from the first scales, the coarse-slope mean, and the recurrence -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

private theorem main_tau_sum (ν γ cstar : ℝ) (hcstar : 0 < cstar) (hγ : 0 < γ)
    (n : ℤ) (r h k : ℕ) :
    ∀ b : ℕ, k ≤ b →
      tau ν γ cstar (n + 2) (r + b * h) =
        tau ν γ cstar (n + 2) (r + k * h) +
          ∑ a ∈ Finset.Icc (k + 1) b, tau ν γ cstar
            (residueScale n h r ((a : ℤ) - 1)) h := by
  have hadd := Tau.tau_add hcstar hγ
    (ϱ := molecularRatio ν γ cstar) (τ := tau ν γ cstar) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Icc_succ_top (show k + 1 ≤ b + 1 by omega), ← add_assoc, ← ih]
    have hsplit : r + (b + 1) * h = (r + b * h) + h := by ring
    rw [hsplit, hadd]
    congr 2
    simp only [residueScale, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_sub_cancel_right]
    ring

/-- The uniform structure-function estimate of Theorem 1.3 from the results of Section 3. -/
theorem fixed_p_growth_of_inputs
    (h_first_scales : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      0 < structureFunction M n e e' p (n + 2 + g) ∧ structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
      |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ)
    (h_coarse_slope_mean : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure =
        meanSlope M hs • (1 : Mat d) ∧
      |meanSlope M hs| ≤ ⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ∧
      (⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) ≤
        C * γ * blockLength κ γ ^ 4 ∧
      |(1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L| ≤ C * γ)
    (h_recurrence : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      structureFunction M n e e' p m < ⊤ ∧
      |(structureFunction M n e e' p m).toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) *
            (structureFunction M n e e' p L).toReal -
          p * meanSlope M hs * (structureFunction M n e e' p L').toReal| ≤
        C * p ^ 2 * γ * (structureFunction M n e e' p L).toReal)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
      |Real.log ((structureFunction M n e e' p m).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
        C * p * Real.sqrt γ + C / blockLength κ γ * growthExponent d p * γ * (m - (n + 2)) := by
  obtain ⟨Jstart, hstart⟩ := h_first_scales d hd cstar hcstar κ hκ
  obtain ⟨Jmean, hmean⟩ := h_coarse_slope_mean d hd cstar hcstar κ hκ
  obtain ⟨Jrec, hrec⟩ := h_recurrence d hd cstar hcstar κ hκ
  let J := max 1 (max Jstart (max Jmean Jrec))
  let j := 2 * J + 2
  let J₀ := j + J + 1
  have hJstart : Jstart ≤ J := le_trans (le_max_left _ _) (le_max_right _ _)
  have hJmean : Jmean ≤ J := le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have hJrec : Jrec ≤ J := le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have hJ : 1 ≤ J := le_max_left _ _
  have hj : 4 ≤ j := by dsimp [j]; omega
  have hJ₀ : j + 2 ≤ J₀ := by dsimp [J₀]; omega
  obtain ⟨Cs, cs, hCs, hcs, hcs1, hstart⟩ := hstart J j J₀ hJstart le_rfl rfl
  obtain ⟨Cm, δm, hδm, hmean⟩ := hmean J j J₀ hJmean le_rfl rfl
  obtain ⟨Cr, cr, hCr, hcr, hcr1, hrec⟩ := hrec J j J₀ hJrec le_rfl rfl
  obtain ⟨δi, Ci, hδi, _, hCi, hinner⟩ := (AnomalousScaling.inner_smallest_scale d hd cstar hcstar).2
  let K := max (max Cs Cr) (max Cm Ci)
  have hKs : Cs ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKr : Cr ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKm : Cm ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKi : Ci ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := hCs.trans hKs
  obtain ⟨K', hind⟩ := induction_residue d hd cstar hcstar κ hκ j J₀ hj hJ₀ K hK
  let D := max 1 K'
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hK'D : K' ≤ D := le_max_right _ _
  let c := min (min cs cr) (Real.sqrt D)⁻¹
  have hc : 0 < c := lt_min (lt_min hcs hcr) (inv_pos.mpr (Real.sqrt_pos.mpr hD))
  have hccs : c ≤ cs := (min_le_left _ _).trans (min_le_left _ _)
  have hccr : c ≤ cr := (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := hccs.trans hcs1
  have hcD : D * c ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (min cs cr) (Real.sqrt D)⁻¹)
      (Real.sqrt_nonneg D)
    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hD).ne'] at hmul
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (Real.sqrt_nonneg D)) hmul 2
    rw [mul_pow, Real.sq_sqrt hD.le, one_pow, mul_comm] at hsq
    exact hsq
  obtain ⟨δs, hδs, hδsmax, hstart⟩ := hstart c hc hccs
  obtain ⟨δr, hδr, _, hrec⟩ := hrec c hc hccr
  refine ⟨c, hc, hc1, ?_⟩
  intro Cmol hCmol
  obtain ⟨δh, hδh, _, hthreshold⟩ :=
    Range.exists_block_length_threshold hκ.1 (D * (1 + Cmol)) zero_lt_one 9 zero_lt_one
  let δ := min δs (min δr (min δm (min δi δh)))
  have hδ : 0 < δ := lt_min hδs (lt_min hδr (lt_min hδm (lt_min hδi hδh)))
  have hδs' : δ ≤ δs := min_le_left _ _
  have hδr' : δ ≤ δr := (min_le_right _ _).trans (min_le_left _ _)
  have hδm' : δ ≤ δm := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδi' : δ ≤ δi :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδh' : δ ≤ δh :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let C := max (K + D) (2 * ((d : ℝ) + 2) * D + Cmol * Real.log 3)
  have hC : 1 ≤ C := le_trans (by linarith only [hK, hD₁]) (le_max_left _ _)
  refine ⟨C, δ, hC, hδ, hδs'.trans hδsmax, ?_⟩
  intro γ hγ hγδ p hp hpmax M hM hR n hmol e e' he he' m hm
  let v := (Book.Ch02.vecNorm e')⁻¹ • e'
  have hv : Book.Ch02.vecNorm v = 1 := by
    rw [Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_pos (inv_pos.mpr (main_vecNorm_pos he')),
      inv_mul_cancel₀ (main_vecNorm_pos he').ne']
  have hvS (l : ℤ) (hl : n + 2 ≤ l) :
      structureFunction M n e v p l = structureFunction M n e e' p l :=
    main_structureFunction_smul M hl e e' p (inv_ne_zero (main_vecNorm_pos he').ne')
  rw [← hvS m hm, ← hvS (n + 2) le_rfl]
  let h := (blockLength κ γ).toNat
  have hγmax := hγδ.trans (hδs'.trans hδsmax)
  obtain ⟨hh, hh4, hprange, _⟩ := recurrence_blockLength_range hκ.1 hc hc1 hδsmax
    (show (γ, p) ∈ admissibleRange κ c δs from ⟨hγ, hγδ.trans hδs', hp, hpmax⟩)
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hhpos : 0 < h := by omega
  obtain ⟨hbig, hnine⟩ := hthreshold γ hγ (hγδ.trans hδh') h hh
  rw [Real.rpow_one, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hnine
  have hsmall : K' * p ^ 2 * γ * blockLength κ γ ≤ 1 := by
    rw [hhR]
    nlinarith only [hcD, mul_le_mul_of_nonneg_left hprange hD.le,
      mul_le_mul_of_nonneg_right hK'D (show 0 ≤ p ^ 2 * γ * h by positivity)]
  let ρ := molecularRatio M.nu γ cstar (n + 2)
  have hmol' : ρ ≤ Cmol / (h : ℝ) := by rwa [hhR] at hmol
  have hmol'' : ρ ≤ Cmol := hmol'.trans (div_le_self hCmol hh1)
  have hρ : 0 ≤ ρ := by dsimp [ρ, molecularRatio]; have := hcstar.1; positivity
  have hbig' : K' * (1 + ρ) ≤ blockLength κ γ := by
    rw [hhR]
    exact (mul_le_mul hK'D (by linarith only [hmol'']) (by positivity) hD.le).trans hbig
  let g := (m - (n + 2)).toNat
  have hg : (g : ℤ) = m - (n + 2) := Int.toNat_of_nonneg (by omega)
  let r : Fin (blockLength κ M.gamma).toNat :=
    ⟨g % h, by rw [hM.1]; exact Nat.mod_lt _ hhpos⟩
  let b := g / h
  have hgb : (r : ℕ) + b * h = g := by
    dsimp [r, b]
    rw [mul_comm]
    exact Nat.mod_add_div g h
  have hhM : blockLength κ M.gamma = (h : ℤ) := by rw [hM.1, hh]
  have hscale (a : ℕ) :
      residueScale n (blockLength κ M.gamma) r a = n + 2 + ((r : ℕ) + a * h : ℕ) := by
    simp only [residueScale, hhM, Nat.cast_add, Nat.cast_mul]
    ring
  have hm' : residueScale n (blockLength κ M.gamma) r b = m := by rw [hscale, hgb, hg]; ring
  let β (a : ℕ) := betaAt M (residueScale n (blockLength κ M.gamma) r a)
  have hs (a : ℕ) (ha : J₀ ≤ a) := residueScale_step (n := n) r (j := j) (b := a) (by omega)
  classical
  let μ (a : ℕ) : ℝ := if ha : J₀ ≤ a then meanSlope M (hs a ha) else 0
  have hβ (a : ℕ) : |β a| ≤ K * Real.sqrt γ :=
    ((hinner γ hγ (hγδ.trans hδi') M hM hR).1.1 _).trans
      (mul_le_mul_of_nonneg_right hKi (Real.sqrt_nonneg γ))
  have hstart' (a : ℕ) (ha : (a : ℤ) ≤ J₀ * blockLength κ γ) :=
    hstart γ p ⟨hγ, hγδ.trans hδs', hp, hpmax⟩ M hM hR n e v he hv a ha
  have hstartK (a : ℕ) (ha : (a : ℤ) ≤ J₀ * blockLength κ γ) :
      0 < structureFunction M n e v p (n + 2 + a) ∧
      structureFunction M n e v p (n + 2 + a) < ⊤ ∧
      |Real.log ((structureFunction M n e v p (n + 2 + a)).toReal /
          (structureFunction M n e v p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) a| ≤ K * p * Real.sqrt γ := by
    obtain ⟨hpos, hfin, herr⟩ := hstart' a ha
    exact ⟨hpos, hfin, herr.trans (by gcongr)⟩
  have hmean' (a : ℕ) (ha : J₀ ≤ a) :=
    hmean γ hγ (hγδ.trans hδm') hγmax M hM hR n r a ha _ _ _ rfl rfl rfl (hs a ha)
  have hμ (a : ℕ) (ha : J₀ ≤ a) : |μ a| ≤ K * γ * blockLength κ γ ^ 4 := by
    simp only [μ, dite_eq_left ha]
    have H := hmean' a ha
    exact (H.2.2.1.trans H.2.2.2.1).trans (by rw [hhR]; gcongr)
  have hmeanK (a : ℕ) (ha : J₀ ≤ a) :
      |(1 + β (a - 1 - j)) * μ a - β a + β (a - 1)| ≤ K * γ := by
    have ha₁ : (↑(a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
    have ha₂ : (↑(a - 1 - j : ℕ) : ℤ) = (a : ℤ) - 1 - j := by omega
    simp only [β, μ, dite_eq_left ha, ha₁, ha₂]
    exact (hmean' a ha).2.2.2.2.trans (by gcongr)
  have hrecK (a : ℕ) (ha : J₀ ≤ a) (H : AlmostMonotone M n e v p κ r 2 (a - 1)) :
      structureFunction M n e v p (residueScale n (blockLength κ M.gamma) r a) < ⊤ ∧
      |(structureFunction M n e v p (residueScale n (blockLength κ M.gamma) r a)).toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar
            (residueScale n (blockLength κ M.gamma) r (a - 1)) h) *
            (structureFunction M n e v p (residueScale n (blockLength κ M.gamma) r (a - 1))).toReal -
          p * μ a * (structureFunction M n e v p
            (residueScale n (blockLength κ M.gamma) r (a - 1 - j))).toReal| ≤
        K * p ^ 2 * γ * (structureFunction M n e v p
          (residueScale n (blockLength κ M.gamma) r (a - 1))).toReal := by
    obtain ⟨hfin, herr⟩ :=
      hrec γ p ⟨hγ, hγδ.trans hδr', hp, hpmax⟩ M hM hR n e v he hv r a ha H
        _ _ _ rfl rfl rfl (hs a ha)
    simp only [μ, dite_eq_left ha]
    exact ⟨hfin, herr.trans (by gcongr)⟩
  obtain ⟨hmono, hsum⟩ := hind γ hγ hγmax M hM hR n e v he hv p hp r
    (by rwa [hhR]) hsmall hbig' hstartK β μ hβ hμ hmeanK hrecK
  obtain ⟨hpos, hfin, _⟩ := hmono b b b le_rfl le_rfl
  change 0 < structureFunction M n e v p (residueScale n (blockLength κ M.gamma) r b) at hpos
  change structureFunction M n e v p (residueScale n (blockLength κ M.gamma) r b) < ⊤ at hfin
  rw [hm'] at hpos hfin
  refine ⟨hpos, hfin, ?_⟩
  let A := growthExponent d p
  let S := fun l ↦ (structureFunction M n e v p l).toReal
  let τ := tau M.nu γ cstar
  have hA := (Range.growth_exponent_bounds hp (show (2 : ℝ) ≤ d by exact_mod_cast hd)).1
  change p ^ 2 / (2 * ((d : ℝ) + 2)) ≤ A at hA
  have hA₀ : 0 ≤ A := le_trans (by positivity) hA
  have hpA : p ^ 2 ≤ 2 * ((d : ℝ) + 2) * A := by
    have H := (div_le_iff₀ (by positivity)).mp hA
    linarith only [H]
  have hg₀ : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  have herr :
      |Real.log (S m / S (n + 2)) - A * τ (n + 2) g| ≤
        (K + D) * p * Real.sqrt γ + D / h * p ^ 2 * γ * g := by
    have hr : (r : ℕ) < h := by simpa only [hM.1] using r.isLt
    have hinit (a : ℕ) (ha : a < J₀) := by
      have hhg : (r : ℕ) + a * h ≤ J₀ * h := by
        calc
          _ ≤ (a + 1) * h := by rw [Nat.add_mul, one_mul]; omega
          _ ≤ _ := Nat.mul_le_mul_right h (by omega)
      have hhg' : (↑((r : ℕ) + a * h) : ℤ) ≤ J₀ * blockLength κ γ := by
        rw [← hh]
        exact_mod_cast hhg
      exact hstartK _ hhg'
    by_cases hb : b < J₀
    · have H := (hinit b hb).2.2
      rw [hgb, hg, show n + 2 + (m - (n + 2)) = m by ring] at H
      have H₁ : K * p * Real.sqrt γ ≤ (K + D) * p * Real.sqrt γ := by
        gcongr
        linarith only [hD]
      exact H.trans (H₁.trans (le_add_of_nonneg_right (by positivity)))
    · let k := J₀ - 1
      have hk : k < J₀ := by dsimp [k]; omega
      have hk1 : k + 1 = J₀ := by dsimp [k]; omega
      let l := residueScale n (blockLength κ M.gamma) r k
      obtain ⟨hlpos, hlfin, hlerr⟩ := hinit k hk
      obtain ⟨hbasepos, hbasefin, _⟩ := hstartK 0 (by rw [← hh]; positivity)
      have hbase : 0 < S (n + 2) := ENNReal.toReal_pos_iff.mpr (by simpa using And.intro hbasepos hbasefin)
      have hL : 0 < S l := ENNReal.toReal_pos_iff.mpr (by dsimp only [l]; rw [hscale]; exact ⟨hlpos, hlfin⟩)
      have hMp : 0 < S m := ENNReal.toReal_pos_iff.mpr ⟨hpos, hfin⟩
      have hkcast : (k : ℤ) = (J₀ : ℤ) - 1 := by dsimp [k]; omega
      have H := hsum b (by omega)
      rw [hm', ← hkcast] at H
      have hτsum := main_tau_sum M.nu γ cstar hcstar.1 hγ n r h k b (by omega)
      rw [hgb, hk1, ← hhM] at hτsum
      have hsplit :
          Real.log (S m / S (n + 2)) - A * τ (n + 2) g =
            (Real.log (S l / S (n + 2)) - A * τ (n + 2) ((r : ℕ) + k * h)) +
              (Real.log (S m / S l) -
                A * ∑ a ∈ Finset.Icc J₀ b, τ (residueScale n (blockLength κ M.gamma) r (a - 1)) h) := by
        dsimp only [τ]
        rw [hτsum, Real.log_div hMp.ne' hbase.ne', Real.log_div hL.ne' hbase.ne',
          Real.log_div hMp.ne' hL.ne']
        ring
      rw [hsplit]
      have hcount : ((b : ℝ) - J₀ + 1) * h ≤ (g : ℝ) := by
        have hNat : (b - k) * h ≤ g := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
          (by rw [← hgb]; omega)
        have hCast : (↑(b - k) : ℝ) * h ≤ (g : ℝ) := by exact_mod_cast hNat
        have hJCast : (k : ℝ) + 1 = (J₀ : ℝ) := by exact_mod_cast hk1
        rw [Nat.cast_sub (show k ≤ b by omega)] at hCast
        convert hCast using 1
        rw [← hJCast]
        ring
      have hcount' : (b : ℝ) - J₀ + 1 ≤ (g : ℝ) / h :=
        (le_div_iff₀ (by positivity)).mpr hcount
      have hcount₀ : (0 : ℝ) ≤ (b : ℝ) - J₀ + 1 := by
        have : (J₀ : ℝ) ≤ b := by exact_mod_cast (show J₀ ≤ b by omega)
        linarith only [this]
      have hlerr' : |Real.log (S l / S (n + 2)) - A * τ (n + 2) ((r : ℕ) + k * h)| ≤
          K * p * Real.sqrt γ := by
        dsimp only [l]
        rw [hscale]
        exact hlerr
      have H' : _ ≤ D * p * Real.sqrt γ + D * ((g : ℝ) / h) * p ^ 2 * γ :=
        H.trans (by
        calc
          _ ≤ D * p * Real.sqrt γ + D * (b - J₀ + 1) * p ^ 2 * γ := by
            gcongr
          _ ≤ D * p * Real.sqrt γ + D * ((g : ℝ) / h) * p ^ 2 * γ := by gcongr)
      exact ((abs_add_le _ _).trans (add_le_add hlerr' H')).trans_eq (by ring)
  have clock := Tau.tau_defect_bounds hcstar.1 hγ
    (ϱ := molecularRatio M.nu γ cstar) (τ := τ) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (n + 2) g
  have hdiff : |A * τ (n + 2) g - Real.log 3 * A * γ * (g : ℝ)| ≤
      Cmol * Real.log 3 / h * A * γ * g := by
    have hΔ : 0 ≤ Real.log 3 * γ * g - τ (n + 2) g := clock.1
    rw [show A * τ (n + 2) g - Real.log 3 * A * γ * (g : ℝ) =
      -(A * (Real.log 3 * γ * g - τ (n + 2) g)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hA₀ hΔ)]
    calc
      _ ≤ A * (ρ * (Real.log 3 * γ * g)) :=
        mul_le_mul_of_nonneg_left (clock.2.trans (min_le_left _ _)) hA₀
      _ ≤ A * (Cmol / (h : ℝ) * (Real.log 3 * γ * g)) := by gcongr
      _ = _ := by ring
  have hgR : (g : ℝ) = (m : ℝ) - (↑(n + 2) : ℝ) := by exact_mod_cast hg
  simp only [Int.cast_add, Int.cast_ofNat] at hgR
  rw [← hgR, hhR]
  change |Real.log (S m / S (n + 2)) - Real.log 3 * A * γ * g| ≤
    C * p * Real.sqrt γ + C / h * A * γ * g
  calc
    _ ≤ |Real.log (S m / S (n + 2)) - A * τ (n + 2) g| +
        |A * τ (n + 2) g - Real.log 3 * A * γ * (g : ℝ)| := by
      rw [show Real.log (S m / S (n + 2)) - Real.log 3 * A * γ * (g : ℝ) =
        (Real.log (S m / S (n + 2)) - A * τ (n + 2) g) +
          (A * τ (n + 2) g - Real.log 3 * A * γ * (g : ℝ)) by ring]
      exact abs_add_le _ _
    _ ≤ (K + D) * p * Real.sqrt γ + D / h * p ^ 2 * γ * g +
        Cmol * Real.log 3 / h * A * γ * g := add_le_add herr hdiff
    _ ≤ C * p * Real.sqrt γ + C / h * A * γ * g := by
      have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc
        _ ≤ C * p * Real.sqrt γ + D / h * (2 * ((d : ℝ) + 2) * A) * γ * g +
            Cmol * Real.log 3 / h * A * γ * g := by
          gcongr
          exact le_max_left _ _
        _ = C * p * Real.sqrt γ + (2 * ((d : ℝ) + 2) * D + Cmol * Real.log 3) / h * A * γ * g := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

end AnomalousScaling.Proof
