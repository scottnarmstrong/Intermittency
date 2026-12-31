module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.betaAt
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.tau
public import Mathlib.Order.Monotone.Basic
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Induct.Clock
import AnomalousScaling.Ext.Induct.Initial
import AnomalousScaling.Ext.Range.Choice
import AnomalousScaling.Ext.Step.Recurrence
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.residueScale_step
import AnomalousScaling.Frozen.tau_properties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viscous pressure growth at orders one through two

*The multifractal structure*, `sections/02-results.tex:68-72` and `sections/06-pressure.tex:44-57`.
The residue induction uses the proved low-order step and AZ's slope means.
-/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Pressure

/-- For small `γ` the block length exceeds `K`, `γ h⁹ ≤ 1`, and the order two is in the range
`p ≤ c (γ h)^{-1/2}`. -/
theorem pressure_block_threshold {κ c : ℝ} (hκ : 2 / 3 < κ) (K : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      let h := (blockLength κ γ).toNat
      (h : ℤ) = blockLength κ γ ∧ 1 ≤ (h : ℝ) ∧ K ≤ (h : ℝ) ∧ γ * (h : ℝ) ^ 9 ≤ 1 ∧
      2 ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨δ, hδ, -, hblock⟩ :=
    Range.exists_block_length_threshold hκ (max 1 K) (a := 1) zero_lt_one 9
      (lt_min zero_lt_one (by positivity : 0 < c ^ 2 / 4))
  refine ⟨δ, hδ, ?_⟩
  intro γ hγ hγδ h
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _)))
  obtain ⟨hheight, hsmall⟩ := hblock γ hγ hγδ h hh
  rw [Real.rpow_one, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsmall
  have hh₁ : 1 ≤ (h : ℝ) := (le_max_left _ _).trans hheight
  refine ⟨hh, hh₁, (le_max_right _ _).trans hheight, hsmall.trans (min_le_left _ _), ?_⟩
  have hhpos : 0 < (h : ℝ) := zero_lt_one.trans_le hh₁
  have hγh : γ * h ≤ c ^ 2 / 4 :=
    ((mul_le_mul_of_nonneg_left (le_self_pow₀ hh₁ (by decide : 9 ≠ 0)) hγ.le).trans hsmall).trans
      (min_le_right _ _)
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  apply le_of_sq_le_sq _ hc.le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [hγh]

/-- At orders in `[1,2]`, the normalized residue ratios are controlled by
the AZ clock, and the same induction bounds growth at every scale. The
molecular cutoff may decrease with `Cmol`, with the other constants fixed. -/
theorem pressure_growth_of_one_le_of_le_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₀ : ℕ, ∃ c C Hstar γ₀ : ℝ,
      0 < c ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γmol : ℝ, 0 < γmol ∧ γmol ≤ γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    let h := (blockLength κ γ).toNat
    2 * Hstar ≤ (h : ℝ) ∧ γ * (h : ℝ) ^ 9 ≤ 1 ∧
    2 ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) ∧ (γ ≤ γmol → Cmol ≤ (h : ℝ)) ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
    ∀ R : ℝ, 0 ≤ R → Hstar * (1 + R) ≤ h →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 →
      let x (g : ℕ) := structureFunction M n e e' p (n + 2 + g)
      let X (r : Fin h) (a : ℕ) := x ((r : ℕ) + a * h)
      let y (r : Fin h) (a : ℕ) :=
        (X r a).toReal / (1 + betaAt M (n + 2 + ((r : ℕ) + a * h : ℕ))) ^ p
      (∀ g, g ≤ J₀ * h → |Real.log (x g).toReal| ≤ C * p * Real.sqrt γ) ∧
      (∀ r a a', a ≤ a' → 0 < X r a ∧ X r a < ⊤ ∧
        X r a ≤ ENNReal.ofReal (3 / 2) * X r a' ∧ x 0 ≤ ENNReal.ofReal (3 / 2) * X r a') ∧
      (∀ r b, J₀ ≤ b → 0 < y r (b - 1) ∧
        |y r b / y r (b - 1) - Real.exp (growthExponent d p *
          tau M.nu γ cstar (n + 2 + ((r : ℕ) + (b - 1) * h : ℕ)) h)| ≤ C * p ^ 2 * γ) ∧
      (∀ r, MonotoneOn (y r) (Set.Ici (J₀ - 1))) ∧
      ∀ g, 0 < x g ∧ x g < ⊤ ∧
        let H := tau M.nu γ cstar (n + 2) g
        let A := growthExponent d p
        |Real.log ((x g).toReal / (x 0).toReal) - A * H| ≤
          C * p * Real.sqrt γ + C * A / h *
            min ((1 + R) * H) (H + (1 / 2 : ℝ) * Real.log (1 + R)) ∧
        (γ ≤ γmol → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          |Real.log ((x g).toReal / (x 0).toReal) - A * H| ≤
            C * p * Real.sqrt γ + C * A * H / h) := by
  obtain ⟨Jm, hmean⟩ := coarse_slope_mean d hd cstar hcstar κ hκ
  obtain ⟨Jr, hrec⟩ := Step.pressure_recurrence d hd cstar hcstar κ hκ
  let J := max 1 (max Jm Jr)
  let j := 2 * J + 2
  let J₀ := j + J + 1
  have hJm : Jm ≤ J := by omega
  have hJr : Jr ≤ J := by omega
  have hJ₀ : j + 2 ≤ J₀ := by omega
  obtain ⟨Cm, δm, hδm, hmean⟩ := hmean J j J₀ hJm le_rfl rfl
  obtain ⟨Cr, δr, hCr, hδr, hδrmax, hrec⟩ := hrec J j J₀ hJr le_rfl rfl
  obtain ⟨Cs, δs, _, hδs, _, hstart⟩ := pressure_first_scales d hd cstar hcstar κ hκ J₀
  obtain ⟨δi, Ci, hδi, _, _, hinner⟩ := (inner_smallest_scale d hd cstar hcstar).2
  let K := max (max Cs Ci) (max Cm Cr)
  have hKs : Cs ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKi : Ci ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKm : Cm ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKr : Cr ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := hCr.trans hKr
  obtain ⟨c, D, G, hc, hD, hG, hgrowth⟩ := pressure_growth_of_recurrence d j J₀ hJ₀ K hK
  obtain ⟨δh, hδh, hblock⟩ := pressure_block_threshold hκ.1 (2 * D) hc
  let δ := min δr (min δm (min δs (min δi δh)))
  have hδr' : δ ≤ δr := min_le_left _ _
  have hδm' : δ ≤ δm := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδs' : δ ≤ δs := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδi' : δ ≤ δi := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδh' : δ ≤ δh := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hδ : 0 < δ := lt_min hδr (lt_min hδm (lt_min hδs (lt_min hδi hδh)))
  let C := K + D + G
  have hCK : K ≤ C := by dsimp only [C]; linarith only [hD, hG]
  have hCD : D ≤ C := by dsimp only [C]; linarith only [hK, hG]
  have hCG : G ≤ C := by dsimp only [C]; linarith only [hK, hD]
  refine ⟨J₀, c, C, D, δ, hc, hK.trans hCK, hD, hδ, hδr'.trans hδrmax, ?_⟩
  intro Cmol hCmol
  obtain ⟨δmol, hδmol, hblockmol⟩ := pressure_block_threshold hκ.1 Cmol hc
  refine ⟨min δ δmol, lt_min hδ hδmol, min_le_left _ _, ?_⟩
  intro γ hγ hγδ h
  obtain ⟨hh, hh₁, hheight, hnine, htwo⟩ : (h : ℤ) = blockLength κ γ ∧ 1 ≤ (h : ℝ) ∧
      2 * D ≤ (h : ℝ) ∧ γ * (h : ℝ) ^ 9 ≤ 1 ∧ 2 ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hblock γ hγ (hγδ.trans hδh')
  have hmolh (hγmol : γ ≤ min δ δmol) : Cmol ≤ (h : ℝ) :=
    (hblockmol γ hγ (hγmol.trans (min_le_right _ _))).2.2.1
  refine ⟨hheight, hnine, htwo, hmolh, ?_⟩
  intro p hp hp₂ hpr R hR hbig M hM hrot n hρ e e' he he' x X y
  have hγmax := hγδ.trans (hδr'.trans hδrmax)
  have hhN : (blockLength κ M.gamma).toNat = h := by rw [hM.1]
  have hinit (g : ℕ) (hg : g ≤ J₀ * h) :
      0 < (x g).toReal ∧ |Real.log (x g).toReal| ≤ K * p * Real.sqrt γ := by
    have hg' : (g : ℤ) ≤ J₀ * blockLength κ γ := by rw [← hh]; exact_mod_cast hg
    obtain ⟨hpos, hlog⟩ := (hstart γ hγ (hγδ.trans hδs') p hp hp₂ M hM hrot n e e' he he').1 g hg'
    exact ⟨hpos, hlog.trans (by gcongr)⟩
  let scale (r : Fin h) (a : ℕ) : ℤ := n + 2 + ((r : ℕ) + a * h : ℕ)
  let β (r : Fin h) (a : ℕ) := betaAt M (scale r a)
  let rM (r : Fin h) := r.cast hhN.symm
  have hscale (r : Fin h) (a : ℕ) :
      residueScale n (blockLength κ M.gamma) (rM r) a = scale r a := by
    simp only [residueScale, rM, Fin.val_cast, hM.1, ← hh, scale, Nat.cast_add, Nat.cast_mul]
    ring
  have hprev (r : Fin h) (b : ℕ) (hb : J₀ ≤ b) :
      residueScale n (blockLength κ M.gamma) (rM r) ((b : ℤ) - 1) = scale r (b - 1) := by
    rw [← show ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 by omega, hscale]
  have hlag (r : Fin h) (b : ℕ) (hb : J₀ ≤ b) :
      residueScale n (blockLength κ M.gamma) (rM r) ((b : ℤ) - 1 - j) =
        scale r (b - 1 - j) := by
    rw [← show ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j by omega, hscale]
  have hs (r : Fin h) (b : ℕ) (hb : J₀ ≤ b) :
      n + 2 ≤ scale r (b - 1 - j) ∧
        scale r (b - 1 - j) ≤ scale r (b - 1) ∧ scale r (b - 1) ≤ scale r b := by
    simpa only [hscale, hprev r b hb, hlag r b hb] using
      residueScale_step (n := n) (rM r) (j := j) (b := b) (by omega)
  classical
  let μ (r : Fin h) (b : ℕ) := if hb : J₀ ≤ b then meanSlope M (hs r b hb) else 0
  have hβ (r : Fin h) (a : ℕ) : |β r a| ≤ K * Real.sqrt γ :=
    ((hinner γ hγ (hγδ.trans hδi') M hM hrot).1.1 _).trans
      (mul_le_mul_of_nonneg_right hKi (Real.sqrt_nonneg γ))
  have hmean' (r : Fin h) (b : ℕ) (hb : J₀ ≤ b) :=
    hmean γ hγ (hγδ.trans hδm') hγmax M hM hrot n (rM r) b hb _ _ _ (hscale r b).symm
      (hprev r b hb).symm (hlag r b hb).symm (hs r b hb)
  have hμ (r : Fin h) (b : ℕ) (hb : J₀ ≤ b) : |μ r b| ≤ K * γ * (h : ℝ) ^ 4 := by
    have H := hmean' r b hb
    simp only [μ, dite_eq_left hb]
    have hcast : ((blockLength κ γ : ℤ) : ℝ) = h := by rw [← hh, Int.cast_natCast]
    exact (H.2.2.1.trans H.2.2.2.1).trans (by rw [hcast]; gcongr)
  have hcancel (r : Fin h) (b : ℕ) (hb : J₀ ≤ b) :
      |(1 + β r (b - 1 - j)) * μ r b - β r b + β r (b - 1)| ≤ K * γ := by
    simpa only [β, μ, dite_eq_left hb] using
      (hmean' r b hb).2.2.2.2.trans (mul_le_mul_of_nonneg_right hKm hγ.le)
  have hstep (r : Fin h) (b : ℕ) (hb : J₀ ≤ b)
      (H : ∀ a a', a ≤ a' → a' ≤ b - 1 →
        0 < X r a ∧ X r a < ⊤ ∧ X r a ≤ ENNReal.ofReal 2 * X r a' ∧
          x 0 ≤ ENNReal.ofReal 2 * X r a') :
      X r b < ⊤ ∧ |(X r b).toReal - Real.exp (growthExponent d p *
          tau M.nu γ cstar (scale r (b - 1)) h) * (X r (b - 1)).toReal -
        p * μ r b * (X r (b - 1 - j)).toReal| ≤
        K * γ * ((X r (b - 1)).toReal + (X r (b - 1 - j)).toReal) := by
    have HA : AlmostMonotone M n e e' p κ (rM r) 2 (b - 1) := by
      intro a a' haa' ha'
      simpa only [X, x, rM, Fin.val_cast, hM.1, ← hh, Nat.cast_add, Nat.cast_mul, Nat.cast_zero,
        add_zero, add_assoc] using H a a' haa' ha'
    have Hr := hrec γ p hγ (hγδ.trans hδr') hp hp₂ M hM hrot n e e' he he' (rM r) b hb
      HA _ _ _ (hscale r b).symm (hprev r b hb).symm (hlag r b hb).symm (hs r b hb)
    obtain ⟨hfin, herr⟩ := Hr
    refine ⟨hfin, ?_⟩
    rw [show μ r b = meanSlope M (hs r b hb) by simp only [μ, dite_eq_left hb]]
    exact herr.trans (by gcongr)
  obtain ⟨hmono, hratio, hy, hgrow⟩ := hgrowth (n + 2) hcstar.1 hcstar.2 M.nu_pos hγ hγmax
    hp hp₂ hpr hR hρ hnine hbig x hinit β μ hβ hμ hcancel hstep
  refine ⟨fun g hg ↦ (hinit g hg).2.trans (by gcongr), hmono, ?_, hy, ?_⟩
  · intro r b hb
    exact ⟨(hratio r b hb).1, (hratio r b hb).2.trans (by gcongr)⟩
  · intro g
    obtain ⟨hpos, hfin, hg, hmol⟩ := hgrow g
    have hH : 0 ≤ tau M.nu γ cstar (n + 2) g := by
      have := (tau_properties cstar hcstar γ ⟨hγ, hγmax⟩ M.nu M.nu_pos).2.1 (n + 2) g
      apply le_trans _ this.1
      have hcstar0 := hcstar.1
      unfold molecularRatio
      positivity
    have hA := (Constants.growthExponent_bounds_of_one_le d hp).1
    have hA0 : 0 ≤ growthExponent d p := le_trans (by positivity) hA
    have hmin : 0 ≤ min ((1 + R) * tau M.nu γ cstar (n + 2) g)
        (tau M.nu γ cstar (n + 2) g + (1 / 2 : ℝ) * Real.log (1 + R)) :=
      le_min (by positivity) (by
        have := Real.log_nonneg (show 1 ≤ 1 + R by linarith only [hR])
        positivity)
    refine ⟨hpos, hfin, hg.trans (by gcongr), ?_⟩
    intro hγmol hρmol
    exact (hmol Cmol hCmol (hmolh hγmol) hρmol).trans (by gcongr)

end AnomalousScaling.Pressure
