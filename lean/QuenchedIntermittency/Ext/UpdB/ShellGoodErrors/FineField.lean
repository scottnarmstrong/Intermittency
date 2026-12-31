module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Events
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.CutoffShift
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.FarNear
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.FullField

/-! # The errors of the fine field on the good event

Step D5.4 of `sections/13-bshells.tex`: the error `ℰ_{1/64}(□_r; 𝐚_{r_*}, σ̄_{r_*})`, `r_* = r - 3L - 3`,
through the errors of the far tiles and the error of the full field on `□_{r - 2L + 1}`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open QuenchedIntermittency.ShellTiltLaw

namespace QuenchedIntermittency.ShellGoodErrors

variable {d : ℕ}

/-- The error of a tile of `□_p`, for a field elliptic on `□_p`. -/
private theorem tile_error_le [NeZero d] {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) {l p : ℤ} (hl : l ≤ p)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d l p) {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube 1 0 p) a) :
    homogErrorS s 1 ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l a σ ≤
      (3 : ℝ) ^ (s * ((p - l : ℤ) : ℝ)) * homogErrorS s 1 0 p a σ := by
  have h := perturb_subcube_error_sq_le (one_mem _) hl hz ha hs hσ
  rw [zero_add] at h
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (by positivity) (homogErrorS_nonneg hs ..)) (h.trans_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  congr 2
  push_cast
  ring

/-- **The fine field on the central cube** `□_{r - 2L + 1}`: with `Y = 3^{(L + 4)/128} ℰ_{1/128}` for the
error `ℰ_{1/128}` of the full field on this cube, the error of `𝐚_{r_*}` is at most
`C (Y + L^{3/2} √γ)`. -/
theorem exists_fine_error_centre_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar)
    {Cs : ℝ} (hCs : 1 ≤ Cs) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ L : ℕ, 1 ≤ L → C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ≤ 1 →
      ∀ (ω : ℤ → ShellField d) (r : ℤ),
      (∀ k, r - 3 * L - 3 < k → k ≤ r → ω ∈ shellEvent M L (Cs * Real.sqrt L) k) →
      ∀ Y : ℝ, Y ≤ 1 → (3 : ℝ) ^ ((1 / 128 : ℝ) * (L + 4)) *
        homogErrorS (1 / 128) 1 0 (r - 2 * L + 1) (coeffField M.nu (r - 2 * L + 1) ω)
          (sigmaBar M (r - 2 * L + 1)) ≤ Y →
      homogErrorS (1 / 64) 1 0 (r - 2 * L + 1) (coeffField M.nu (r - 3 * L - 3) ω)
        (sigmaBar M (r - 3 * L - 3)) ≤ C * (Y + (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) := by
  obtain ⟨C₂, g₂, hC₂, hg₂, h₂⟩ := exists_error_cutoff_le d hd hc (s := 1 / 128) (by norm_num)
    (by norm_num)
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (strictIndexConst (1 / 64) (1 / 128)) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg _
  have hCC : 1 ≤ C₂ * Cs := one_le_mul_of_one_le_of_one_le hC₂ hCs
  have hK : C₂ * Cs ≤ (7 + S) * (C₂ * Cs) := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨(7 + S) * (C₂ * Cs), g₂, hCC.trans hK, hg₂, ?_⟩
  intro M γ hM hγ L hL hsmall ω r hsh Y hY1 hY
  have hMγ : γ = M.gamma := hM.1.symm
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨X, hX⟩ : ∃ X, X = (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ := ⟨_, rfl⟩
  have hLH : L * (Cs * Real.sqrt L) * Real.sqrt γ = Cs * X := by
    rw [hX, rpow_mul_sqrt_eq, Real.sqrt_mul L.cast_nonneg]; ring
  have hX1 : L * Real.sqrt γ ≤ X := by
    rw [hX, rpow_mul_sqrt_eq, Real.sqrt_mul L.cast_nonneg]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (Real.one_le_sqrt.2 hL1)) L.cast_nonneg
  have hX0 : 0 ≤ X := le_trans (by positivity) hX1
  rw [← hX] at hsmall ⊢
  have hsm {c : ℝ} (h : c ≤ (7 + S) * (C₂ * Cs)) : c * X ≤ 1 :=
    (mul_le_mul_of_nonneg_right h hX0).trans hsmall
  have hLγ : 7 * L * Real.sqrt γ ≤ 1 := by
    have := hsm (c := 7) (by nlinarith)
    linarith
  have hH : 1 ≤ Cs * Real.sqrt L := one_le_mul_of_one_le_of_one_le hCs (Real.one_le_sqrt.2 hL1)
  have hell (l k : ℤ) := coeffField_isUniformlyElliptic M.nu_pos l ω
    (rotCube_isDomain (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (0 : Vec d) k).2.1
  have hσ (l : ℤ) : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hY0 : 0 ≤ Y := (mul_nonneg (by positivity)
    (homogErrorS_nonneg (by norm_num) ..)).trans hY
  have hl : r - 3 * L - 3 ≤ r - 2 * L + 1 := by omega
  have htile : ∀ z ∈ cellIndex d (r - 3 * L - 3) (r - 2 * L + 1), homogErrorS (1 / 128) 1
      ((3 : ℝ) ^ (r - 3 * L - 3) • fun i ↦ (z i : ℝ)) (r - 3 * L - 3)
      (coeffField M.nu (r - 3 * L - 3) ω) (sigmaBar M (r - 3 * L - 3)) ≤ C₂ * (Y + Cs * X) := by
    intro z hz
    have h1 := tile_error_le (s := 1 / 128) (by norm_num) (hσ (r - 2 * L + 1)) hl hz
      (hell (r - 2 * L + 1) _)
    rw [show ((r - 2 * L + 1 - (r - 3 * L - 3) : ℤ) : ℝ) = L + 4 by push_cast; ring] at h1
    have hsub := perturb_subcube_subset (1 : Mat d) 0 hl hz
    rw [compare_rotCube_one, compare_rotCube_one, zero_add] at hsub
    have h := (h₂ M γ hM hγ L hL hLγ _ hH (by rw [hLH, ← mul_assoc]; exact hsm hK) ω _
      (r - 3 * L - 3) (r - 2 * L + 1) r hl (by omega) (hsub.trans (compare_cube_mono 0 (by omega)))
      fun k h3 h4 ↦ hMγ ▸ shellSize_le_of_shellEvent (hsh k h3 (by omega)) (by omega)).2
      ((h1.trans hY).trans hY1)
    rw [hLH] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (h1.trans hY) _) (by linarith))
  have h := error_le_of_tiles (v := 1 / 64) (w := 1 / 128) (by norm_num) (by norm_num) hl
    (hell (r - 3 * L - 3) _) (hσ _) (by positivity) htile
  rw [← hS] at h
  refine h.trans ?_
  have h5 : C₂ * (Y + Cs * X) ≤ C₂ * Cs * (Y + X) := by
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hY0 hCs) (by linarith : 0 ≤ C₂)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hS0
  have h7 : 0 ≤ C₂ * Cs * (Y + X) := by positivity
  linarith

/-- `L 3^{-3L/128} ≤ 43`. -/
private theorem mul_rpow_le (L : ℕ) : (L : ℝ) * (3 : ℝ) ^ (-(3 / 128 * L : ℝ)) ≤ 43 := by
  rcases L.eq_zero_or_pos with rfl | hL
  · norm_num
  · have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have h := rpow_neg_mul_le (u := 3 / 128) (ε := 128 / (3 * L)) (x := L) (by norm_num)
      (by positivity) (le_of_eq (by field_simp))
    refine (mul_le_mul_of_nonneg_left h hL'.le).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith

/-- **Step D5.4, the fine field**: if `ℰ_{1/128}(□_{r - 2L + 1}; 𝐚, σ̄) ≤ K L^{3/2} √γ` for the field of
scale `r - 2L + 1`, then `ℰ_{1/64}(□_r; 𝐚_{r_*}, σ̄_{r_*}) ≤ C √(L γ)`. -/
theorem exists_fine_error_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar)
    {Cu Cs K : ℝ} (hCu : 1 ≤ Cu) (hCs : 1 ≤ Cs) (hK : 1 ≤ K) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ L : ℕ, 1 ≤ L →
      C * ((3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ≤ 1 →
      ∀ (ω : ℤ → ShellField d) (r : ℤ), ω ∈ unmodEvent M L (Cu * Real.sqrt (L * γ)) r →
      (∀ k, r - 3 * L - 3 < k → k ≤ r → ω ∈ shellEvent M L (Cs * Real.sqrt L) k) →
      homogErrorS (1 / 128) 1 0 (r - 2 * L + 1) (coeffField M.nu (r - 2 * L + 1) ω)
        (sigmaBar M (r - 2 * L + 1)) ≤ K * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) →
      homogErrorS (1 / 64) 1 0 r (coeffField M.nu (r - 3 * L - 3) ω) (sigmaBar M (r - 3 * L - 3)) ≤
        C * Real.sqrt (L * γ) := by
  obtain ⟨C₂, g₂, hC₂, hg₂, h₂⟩ := exists_fine_error_centre_le d hd hc hCs
  obtain ⟨C₃, hC₃, h₃⟩ := exists_error_le_of_farTiles d hd (v := 1 / 64) (w := 1 / 256)
    (by norm_num) (by norm_num) (by norm_num)
  have hC23 : 1 ≤ C₃ * C₂ := one_le_mul_of_one_le_of_one_le hC₃ hC₂
  have hCK : 1 ≤ C₂ * K := one_le_mul_of_one_le_of_one_le hC₂ hK
  refine ⟨C₃ * (Cu + 129 * (C₂ * K)), g₂, one_le_mul_of_one_le_of_one_le hC₃ (by linarith), hg₂, ?_⟩
  intro M γ hM hγ L hL hsmall ω r hun hsh hE
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [mul_assoc ((3 : ℝ) ^ _)] at hsmall
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (L * γ) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  have h₂' := h₂ M γ hM hγ L hL
  rw [rpow_mul_sqrt_eq, ← hb] at hsmall hE h₂'
  rw [← hb] at hun ⊢
  have hX0 : 0 ≤ L * b := by positivity
  -- the powers of `3`
  obtain ⟨p, hp⟩ : ∃ p, p = (3 : ℝ) ^ ((1 / 128 : ℝ) * L) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (3 : ℝ) ^ (-(2 * (1 / 64) * L : ℝ)) := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := hp ▸ Real.one_le_rpow (by norm_num) (by positivity)
  have hδ0 : 0 ≤ δ := hδ ▸ by positivity
  have hp2 : p ≤ (3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) :=
    hp ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp3 : (3 : ℝ) ^ ((1 / 128 : ℝ) * (L + 4)) ≤ 2 * p := by
    have h34 : (3 : ℝ) ^ ((1 / 128 : ℝ) * 4) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num)
        (by norm_num : (1 / 128 : ℝ) * 4 ≤ 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h
      exact h.trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    rw [mul_add, Real.rpow_add (by norm_num), ← hp, mul_comm]
    exact mul_le_mul_of_nonneg_right h34 (by linarith)
  have hδp : δ * p * L ≤ 43 := by
    have h : δ * p = (3 : ℝ) ^ (-(3 / 128 * L : ℝ)) := by
      rw [hδ, hp, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [h, mul_comm]
    exact mul_rpow_le L
  -- the smallness conditions
  have hsm {c : ℝ} (h0 : 0 ≤ c) (h : c ≤ C₃ * (Cu + 129 * (C₂ * K))) : c * (p * (L * b)) ≤ 1 :=
    (mul_le_mul h (mul_le_mul_of_nonneg_right hp2 hX0) (by positivity) (by positivity)).trans hsmall
  have hbig : 129 * (C₂ * K) ≤ C₃ * (Cu + 129 * (C₂ * K)) :=
    le_trans (by linarith) (le_mul_of_one_le_left (by positivity) hC₃)
  have hKK : K ≤ C₂ * K := le_mul_of_one_le_left (by linarith) hC₂
  have hC2K : C₂ ≤ C₂ * K := le_mul_of_one_le_right (by linarith) hK
  have hXp : L * b ≤ p * (L * b) := le_mul_of_one_le_left hX0 hp1
  have h4 := h₂' ((mul_le_mul_of_nonneg_left hXp (by linarith)).trans
      (hsm (c := C₂) (by linarith) (by linarith))) ω r hsh (2 * K * (p * (L * b)))
    (hsm (by positivity) (by linarith)) (by
      refine (mul_le_mul hp3 hE (homogErrorS_nonneg (by norm_num) ..) (by positivity)).trans_eq ?_
      ring)
  have h := h₃ L hL r (coeffField M.nu (r - 3 * L - 3) ω)
    (fun R hR y k ↦ coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain hR y k).2.1)
    _ (Annealed.sigmaBar M (r - 3 * L - 3)).2 (Cu * b) (by positivity) fun z hz ↦ hun z hz
  rw [← hδ] at h
  refine h.trans ?_
  rw [mul_assoc C₃]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 hδ0)).trans ?_
  have h5 : C₂ * (2 * K * (p * (L * b)) + L * b) ≤ C₂ * (3 * K * (p * (L * b))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := mul_le_mul hK hXp hX0 (by linarith)
    linarith
  have h6 := mul_le_mul_of_nonneg_left hδp (by positivity : 0 ≤ 3 * (C₂ * K) * b)
  have h7 := mul_le_mul_of_nonneg_left h5 hδ0
  linarith

end QuenchedIntermittency.ShellGoodErrors
