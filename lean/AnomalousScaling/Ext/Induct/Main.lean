module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.betaAt
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.tau
public import Mathlib.Order.Monotone.Basic
import AnomalousScaling.Exports.GrowthTau
import AnomalousScaling.Exports.Normalized
import AnomalousScaling.Exports.ResidueInputs
import AnomalousScaling.Ext.Induct.Clock
import AnomalousScaling.Ext.Induct.Growth
import AnomalousScaling.Frozen.induction_residue
import AnomalousScaling.Frozen.inner_smallest_scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viscous pressure growth at every order `1 ≤ p ≤ c (γ h)^{-1/2}`

*The multifractal structure*, `sections/02-results.tex:68-72` (positive viscosity) with the normalized ratio
(`e.pr.normstep`) and the monotonicity from `sections/06-pressure.tex`. Orders at least two use the AZ recurrence, and
orders in `[1,2]` use `pressure_growth_of_one_le_of_le_two`.
-/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Pressure

/-- The orders `p ≥ 2`, from the AZ recurrence and induction. -/
private theorem pressure_growth_of_two_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₀ : ℕ, ∃ c C Hstar γ₀ : ℝ,
      0 < c ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    let h := (blockLength κ γ).toNat
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
    ∀ R : ℝ, Hstar * (1 + R) ≤ h →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 →
      let x (g : ℕ) := structureFunction M n e e' p (n + 2 + g)
      let X (r : Fin h) (a : ℕ) := x ((r : ℕ) + a * h)
      let y (r : Fin h) (a : ℕ) :=
        (X r a).toReal / (1 + betaAt M (n + 2 + ((r : ℕ) + a * h : ℕ))) ^ p
      |Real.log (x 0).toReal| ≤ C * p * Real.sqrt γ ∧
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
        ∀ Cmol : ℝ, Cmol ≤ h → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          |Real.log ((x g).toReal / (x 0).toReal) - A * H| ≤
            C * p * Real.sqrt γ + C * A * H / h := by
  obtain ⟨j, J₀, hj, hJ₀, K, hK, hinputs⟩ :=
    Exports.residueInputs_of_le_blockLength d hd cstar hcstar κ hκ
  obtain ⟨K₁, hind⟩ := induction_residue d hd cstar hcstar κ hκ j J₀ hj hJ₀ K hK
  obtain ⟨K₂, hnorm⟩ := Exports.normalized_ratio_and_monotone d hd cstar hcstar κ hκ j J₀ hj hJ₀ K hK
  let D := max 1 (max K₁ K₂)
  have hD : 1 ≤ D := le_max_left _ _
  have hK₁ : K₁ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : K₂ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c₁, δ₁, hc₁, -, hδ₁, hδmax, hinputs⟩ := hinputs D hD
  obtain ⟨c₂, B, D', δ₂, hc₂, hc₂', hB, hD', hδ₂, -, hgrow⟩ :=
    Exports.log_structureFunction_sub_tau_le_of_le_blockLength d hd cstar hcstar κ hκ
  obtain ⟨-, δ₃, Ci, hδ₃, -, hCi, hinner⟩ := inner_smallest_scale d hd cstar hcstar
  let G := 4 * ((d : ℝ) + 2) * D'
  have hG : 0 ≤ G := by positivity
  let C := Ci + D + (B + D') + G
  have hC : Ci ≤ C ∧ D ≤ C ∧ B + D' ≤ C ∧ G ≤ C := by
    dsimp only [C]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hCi, hD, hB, hD', hG]
  refine ⟨J₀, min c₁ c₂, C, max D D', min δ₁ (min δ₂ δ₃), lt_min hc₁ hc₂, hD.trans hC.2.1,
    hD.trans (le_max_left _ _), lt_min hδ₁ (lt_min hδ₂ hδ₃), (min_le_left _ _).trans hδmax, ?_⟩
  intro γ hγ hγδ h p hp hpr R hbig M hM hrot n hρR e e' he he' x X y
  simp only [le_min_iff] at hγδ
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ := hγδ
  obtain rfl := hM.1
  have hh : (h : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhR : ((blockLength κ M.gamma : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hp0 : 0 < p := two_pos.trans_le hp
  have hpow : 0 ≤ (M.gamma * h) ^ (-(1 / 2 : ℝ)) := by positivity
  have hpr₁ := hpr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow)
  have hpr₂ := hpr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow)
  have hρ : 0 ≤ 1 + molecularRatio M.nu M.gamma cstar (n + 2) := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  have hR : 0 ≤ 1 + R := by linarith only [hρ, hρR]
  have hbig' {E : ℝ} (hE : 0 ≤ E) (hED : E ≤ max D D') :
      E * (1 + molecularRatio M.nu M.gamma cstar (n + 2)) ≤ blockLength κ M.gamma := by
    rw [hhR]
    exact (mul_le_mul hED (by linarith only [hρR]) hρ (hE.trans hED)).trans hbig
  obtain ⟨⟨hblock, hnine, hsmall, -⟩, hinputs⟩ := hinputs _ hγ hγ₁ p hp (by rwa [hhR])
  obtain ⟨hstart, hresidue⟩ := hinputs M hM hrot n e e' he he'
  have hhpos : 0 < h := by omega
  have hh₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hhpos
  have hDbig := hbig' (zero_le_one.trans hD) (le_max_left _ _)
  have hsm {E : ℝ} (hE : E ≤ D) : E * p ^ 2 * M.gamma * blockLength κ M.gamma ≤ 1 := by
    refine le_trans ?_ hsmall
    rw [hhR]
    gcongr
  have hx₀ : |Real.log (x 0).toReal| ≤ Ci * p * Real.sqrt M.gamma := by
    have hpγ : p ≤ M.gamma ^ (-(1 / 2 : ℝ)) := by
      refine hpr₂.trans ((mul_le_of_le_one_left hpow hc₂').trans ?_)
      exact Real.rpow_le_rpow_of_nonpos hγ (le_mul_of_one_le_right hγ.le hh₁) (by norm_num)
    have H := (((hinner _ hγ hγ₃ M hM hrot).2 n e e' he he').2 p hp hpγ).2.2
    simpa only [x, Nat.cast_zero, add_zero] using H
  have hscale (r : Fin h) (a : ℕ) :
      residueScale n (blockLength κ M.gamma) r a = n + 2 + ((r : ℕ) + a * h : ℕ) := by
    simp only [residueScale, ← hh, Nat.cast_add, Nat.cast_mul]
    ring
  have hres (r : Fin h) :
      (∀ b : ℕ, AlmostMonotone M n e e' p κ r (3 / 2) b) ∧
      (∀ b, J₀ ≤ b → 0 < y r (b - 1) ∧
        |y r b / y r (b - 1) - Real.exp (growthExponent d p *
          tau M.nu M.gamma cstar (n + 2 + ((r : ℕ) + (b - 1) * h : ℕ)) h)| ≤
            K₂ * p ^ 2 * M.gamma) ∧
      MonotoneOn (y r) (Set.Ici (J₀ - 1)) := by
    obtain ⟨μ, hβ, hμ, hmean, hrec⟩ := hresidue r
    let β (a : ℕ) := betaAt M (residueScale n (blockLength κ M.gamma) r a)
    have H₁ := hind _ hγ (hγ₁.trans hδmax) M hM hrot n e e' he he' p hp r hnine (hsm hK₁)
      ((mul_le_mul_of_nonneg_right hK₁ hρ).trans hDbig) hstart β μ hβ hμ hmean hrec
    obtain ⟨H₂, H₃⟩ := hnorm _ hγ (hγ₁.trans hδmax) M hM hrot n e e' he he' p hp r hnine (hsm hK₂)
      ((mul_le_mul_of_nonneg_right hK₂ hρ).trans hDbig) hstart β μ hβ hμ hmean hrec
    have hy (a : ℕ) : y r a = (structureFunction M n e e' p
        (residueScale n (blockLength κ M.gamma) r a)).toReal / (1 + β a) ^ p := by
      simp only [y, X, x, β, hscale]
    refine ⟨H₁.1, fun b hb ↦ ?_, fun a ha a' ha' haa' ↦ ?_⟩
    · have H := H₂ b hb
      rw [← show ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 by omega, hscale r (b - 1)] at H
      rw [hy, hy]
      exact H
    · rw [hy, hy]
      exact H₃ ha ha' haa'
  refine ⟨hx₀.trans (by gcongr; exact hC.1), fun r a a' haa' ↦ ?_, fun r b hb ↦ ?_,
    fun r ↦ (hres r).2.2, fun g ↦ ?_⟩
  · simpa only [X, x, ← hh, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, add_zero, add_assoc] using
      (hres r).1 a' a a' haa' le_rfl
  · exact ⟨((hres r).2.1 b hb).1, ((hres r).2.1 b hb).2.trans (by gcongr; exact hK₂.trans hC.2.1)⟩
  · obtain ⟨hpos, hfin, H⟩ := hgrow _ hγ hγ₂ p hp (by rwa [hhR]) M hM hrot n
      (hbig' (zero_le_one.trans hD') (le_max_right _ _)) e e' he he' (n + 2 + g) (by omega)
    have hg : (n + 2 + (g : ℤ) - (n + 2)).toNat = g := by omega
    have herr := pressure_depth_error_le (d := d) (n + 2) g hcstar ⟨hγ, hγ₁.trans hδmax⟩ M.nu_pos
      (one_le_two.trans hp) hρR (zero_lt_one.trans_le hh₁) (zero_le_one.trans hD') hC.2.2.2
    rw [hg, hhR, show D' / (h : ℝ) * p ^ 2 * M.gamma * (((n + 2 + (g : ℤ) : ℤ) : ℝ) - (n + 2)) =
      D' * (p ^ 2 * M.gamma) * (g / (h : ℝ)) by push_cast; ring] at H
    have hCp : (B + D') * p * Real.sqrt M.gamma ≤ C * p * Real.sqrt M.gamma := by
      gcongr
      exact hC.2.2.1
    simp only [x, Nat.cast_zero, add_zero]
    exact ⟨hpos, hfin, H.trans (add_le_add hCp herr.1),
      fun Cmol hCmol hmol ↦ H.trans (add_le_add hCp (herr.2 Cmol hCmol hmol))⟩

/-- *The multifractal structure*, `t.pressure.endpoint`, `ν > 0`, `1 ≤ p ≤ c (γ h)^{-1/2}`: the initial log bound,
almost monotonicity, the normalized residue ratio and its monotonicity, and the growth error relative to the clock
height `H = log (S_m / S_{n+2}) = τ_{n+2}(m - n - 2)`. The constants depend only on the data; only `γmol` depends on
`Cmol`. For `γ ≤ γmol`, the molecular condition with `Cmol ≤ h` and `2 Hstar ≤ h` allows the choice `R = 1`. -/
theorem pressure_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₀ : ℕ, ∃ c C Hstar γ₀ : ℝ,
      0 < c ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γmol : ℝ, 0 < γmol ∧ γmol ≤ γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    let h := (blockLength κ γ).toNat
    2 * Hstar ≤ (h : ℝ) ∧ 2 ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) ∧ (γ ≤ γmol → Cmol ≤ (h : ℝ)) ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
    ∀ R : ℝ, 0 ≤ R → Hstar * (1 + R) ≤ h →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 →
      let x (g : ℕ) := structureFunction M n e e' p (n + 2 + g)
      let X (r : Fin h) (a : ℕ) := x ((r : ℕ) + a * h)
      let y (r : Fin h) (a : ℕ) :=
        (X r a).toReal / (1 + betaAt M (n + 2 + ((r : ℕ) + a * h : ℕ))) ^ p
      |Real.log (x 0).toReal| ≤ C * p * Real.sqrt γ ∧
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
  obtain ⟨J₁, c₁, C₁, H₁, δ₁, hc₁, hC₁, hH₁, hδ₁, hδ₁', low⟩ :=
    pressure_growth_of_one_le_of_le_two d hd cstar hcstar κ hκ
  obtain ⟨J₂, c₂, C₂, H₂, δ₂, hc₂, hC₂, -, hδ₂, -, high⟩ :=
    pressure_growth_of_two_le d hd cstar hcstar κ hκ
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  obtain ⟨δ₃, hδ₃, hblock⟩ := pressure_block_threshold hκ.1 (2 * max H₁ H₂) hc
  let C := max C₁ C₂
  have hC₁C : C₁ ≤ C := le_max_left _ _
  have hC₂C : C₂ ≤ C := le_max_right _ _
  refine ⟨max J₁ J₂, c, C, max H₁ H₂, min δ₁ (min δ₂ δ₃), hc, hC₁.trans hC₁C,
    hH₁.trans (le_max_left _ _), lt_min hδ₁ (lt_min hδ₂ hδ₃), (min_le_left _ _).trans hδ₁', ?_⟩
  intro Cmol hCmol
  obtain ⟨δ₄, hδ₄, -, low⟩ := low Cmol hCmol
  refine ⟨min (min δ₁ (min δ₂ δ₃)) δ₄, lt_min (lt_min hδ₁ (lt_min hδ₂ hδ₃)) hδ₄,
    min_le_left _ _, ?_⟩
  intro γ hγ hγδ h
  simp only [le_min_iff] at hγδ
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ := hγδ
  obtain ⟨-, hh₁, hheight, -, htwo⟩ := hblock γ hγ hγ₃
  obtain ⟨-, -, -, hmolh, low⟩ := low γ hγ hγ₁
  refine ⟨hheight, htwo, fun hm ↦ hmolh (hm.trans (min_le_right _ _)), ?_⟩
  intro p hp hpr R hR hbig M hM hrot n hρR e e' he he' x X y
  have hpow : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
  have hpr₁ := hpr.trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hpow)
  have hpr₂ := hpr.trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hpow)
  have hbig₁ := (mul_le_mul_of_nonneg_right (le_max_left H₁ H₂)
    (by linarith only [hR] : 0 ≤ 1 + R)).trans hbig
  have hbig₂ := (mul_le_mul_of_nonneg_right (le_max_right H₁ H₂)
    (by linarith only [hR] : 0 ≤ 1 + R)).trans hbig
  -- The two errors are nonnegative, so the constant may be increased.
  have hnn (g : ℕ) := pressure_depth_error_le (d := d) (D := 0) (G := 1) (n + 2) g hcstar
    ⟨hγ, hγ₁.trans hδ₁'⟩ M.nu_pos hp hρR (zero_lt_one.trans_le hh₁) le_rfl (by norm_num)
  simp only [zero_mul, one_mul] at hnn
  have hup {K E : ℝ} (hK : K ≤ C) (hE : 0 ≤ E) :
      K * p * Real.sqrt γ + K * E ≤ C * p * Real.sqrt γ + C * E := by gcongr
  rcases le_total p 2 with hp₂ | hp₂
  · obtain ⟨hinit, hmono, hratio, hy, hgrow⟩ :=
      low p hp hp₂ hpr₁ R hR hbig₁ M hM hrot n hρR e e' he he'
    refine ⟨(hinit 0 (Nat.zero_le _)).trans (by gcongr), hmono, fun r b hb ↦ ?_, fun r ↦ ?_,
      fun g ↦ ?_⟩
    · obtain ⟨hpos, hr⟩ := hratio r b ((le_max_left _ _).trans hb)
      exact ⟨hpos, hr.trans (by gcongr)⟩
    · exact (hy r).mono (Set.Ici_subset_Ici.mpr (Nat.sub_le_sub_right (le_max_left _ _) 1))
    · obtain ⟨hpos, hfin, hg, hmol⟩ := hgrow g
      refine ⟨hpos, hfin, hg.trans ?_, fun hm hρ ↦ (hmol (hm.trans (min_le_right _ _)) hρ).trans ?_⟩
      · simpa only [mul_div_assoc, mul_assoc] using hup hC₁C (hnn g).1
      · simpa only [mul_div_assoc, mul_assoc] using hup hC₁C ((hnn g).2 Cmol (hmolh (hm.trans (min_le_right _ _))) hρ)
  · obtain ⟨hinit, hmono, hratio, hy, hgrow⟩ :=
      high γ hγ hγ₂ p hp₂ hpr₂ R hbig₂ M hM hrot n hρR e e' he he'
    refine ⟨hinit.trans (by gcongr), hmono, fun r b hb ↦ ?_, fun r ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨hpos, hr⟩ := hratio r b ((le_max_right _ _).trans hb)
      exact ⟨hpos, hr.trans (by gcongr)⟩
    · exact (hy r).mono (Set.Ici_subset_Ici.mpr (Nat.sub_le_sub_right (le_max_right _ _) 1))
    · obtain ⟨hpos, hfin, hg, hmol⟩ := hgrow g
      refine ⟨hpos, hfin, hg.trans ?_, fun hm hρ ↦ (hmol Cmol (hmolh (hm.trans (min_le_right _ _))) hρ).trans ?_⟩
      · simpa only [mul_div_assoc, mul_assoc] using hup hC₂C (hnn g).1
      · simpa only [mul_div_assoc, mul_assoc] using hup hC₂C ((hnn g).2 Cmol (hmolh (hm.trans (min_le_right _ _))) hρ)

end AnomalousScaling.Pressure
