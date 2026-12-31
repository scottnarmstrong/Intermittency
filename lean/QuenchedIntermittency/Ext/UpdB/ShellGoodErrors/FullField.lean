module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Events
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.BandSize
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.CutoffShift
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.FarNear

/-! # The errors of the full field on the good event

Step D5.3 of `sections/13-bshells.tex`: the one-step inequality for `ℰ_{1/128}(□_r; 𝐚_r, σ̄_r)` and its
induction on `r`. The neighbourhood of `□_{r - 2L}` is the cube `□_{r - 2L + 1}`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open QuenchedIntermittency.ShellTiltLaw

namespace QuenchedIntermittency.ShellGoodErrors

variable {d : ℕ}

/-- `L^{3/2} √γ = L √(L γ)`. -/
theorem rpow_mul_sqrt_eq (L : ℕ) (γ : ℝ) :
    (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ = L * Real.sqrt (L * γ) := by
  have hL : (0 : ℝ) ≤ L := L.cast_nonneg
  rw [Real.sqrt_mul hL, ← mul_assoc, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg hL zero_le_one (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow (L : ℝ)]

/-- The events `A_sh(k)` bound the shells on every centred cube of scale at most `k + 3L + 10`. -/
theorem shellSize_le_of_shellEvent [NeZero d] {M : ABKModel d} {L : ℕ} {H : ℝ} {k r : ℤ}
    {ω : ℤ → ShellField d} (h : ω ∈ shellEvent M L H k) (hr : r ≤ k + 3 * L + 10) :
    shellSize M.gamma k (cube 0 r) (ω k) ≤ ENNReal.ofReal H :=
  (shellSize_mono _ _ (compare_cube_mono 0 hr) _).trans h

/-- **Step D5.3, the one-step inequality** for the errors of the full field. -/
theorem exists_full_error_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar)
    {Cu Cs : ℝ} (hCu : 1 ≤ Cu) (hCs : 1 ≤ Cs) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ L : ℕ, 1 ≤ L → C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ≤ 1 →
      ∀ (ω : ℤ → ShellField d) (r : ℤ), ω ∈ unmodEvent M L (Cu * Real.sqrt (L * γ)) r →
      (∀ k, r - 3 * L - 3 < k → k ≤ r → ω ∈ shellEvent M L (Cs * Real.sqrt L) k) →
      homogErrorS (1 / 128) 1 0 (r - 2 * L + 1) (coeffField M.nu (r - 2 * L + 1) ω)
        (sigmaBar M (r - 2 * L + 1)) ≤ 1 →
      homogErrorS (1 / 128) 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
        C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) + C * (3 : ℝ) ^ (-(2 * (1 / 128) * L : ℝ)) *
          homogErrorS (1 / 128) 1 0 (r - 2 * L + 1) (coeffField M.nu (r - 2 * L + 1) ω)
            (sigmaBar M (r - 2 * L + 1)) := by
  obtain ⟨C₁, g₁, hC₁, hg₁, h₁⟩ := exists_error_cutoff_le d hd hc (s := 1 / 256) (by norm_num)
    (by norm_num)
  obtain ⟨C₂, g₂, hC₂, hg₂, h₂⟩ := exists_error_cutoff_le d hd hc (s := 1 / 128) (by norm_num)
    (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_error_le_of_farTiles d hd (v := 1 / 128) (w := 1 / 256)
    (by norm_num) (by norm_num) (by norm_num)
  have hP1 : C₁ + C₂ ≤ (C₁ + C₂) * (Cu + Cs) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hP2 : Cu + Cs ≤ (C₁ + C₂) * (Cu + Cs) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hP3 : (C₁ + C₂) * (Cu + Cs) ≤ C₃ * ((C₁ + C₂) * (Cu + Cs)) :=
    le_mul_of_one_le_left (by nlinarith) hC₃
  set K := C₃ * ((C₁ + C₂) * (Cu + Cs)) with hK
  refine ⟨7 * K, min g₁ g₂, by linarith, lt_min hg₁ hg₂, ?_⟩
  intro M γ hM hγ L hL hsmall ω r hun hsh hnear
  have hMγ : γ = M.gamma := hM.1.symm
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [rpow_mul_sqrt_eq] at hsmall ⊢
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (L * γ) := ⟨_, rfl⟩
  have hLH : L * (Cs * Real.sqrt L) * Real.sqrt γ = Cs * (L * b) := by
    rw [hb, Real.sqrt_mul L.cast_nonneg]; ring
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  have hab : Real.sqrt γ ≤ b := by
    rw [hb, Real.sqrt_mul L.cast_nonneg]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 hL1)
  rw [← hb] at hun hsmall ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = L * b := ⟨_, rfl⟩
  have hbX : b ≤ X := hX ▸ le_mul_of_one_le_left hb0 hL1
  have hX0 : 0 ≤ X := hb0.trans hbX
  rw [← hX] at hLH hsmall ⊢
  have hsm {c : ℝ} (h : c ≤ 7 * K) : c * X ≤ 1 :=
    (mul_le_mul_of_nonneg_right h hX0).trans hsmall
  have hLγ : 7 * L * Real.sqrt γ ≤ 1 := by
    have h1 : L * Real.sqrt γ ≤ X := hX ▸ mul_le_mul_of_nonneg_left hab L.cast_nonneg
    have := hsm (c := 7) (by linarith)
    linarith
  have hH : 1 ≤ Cs * Real.sqrt L := one_le_mul_of_one_le_of_one_le hCs (Real.one_le_sqrt.2 hL1)
  have hsh' : ∀ k, r - 3 * L - 3 < k → k ≤ r →
      shellSize γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (Cs * Real.sqrt L) := fun k h1 h2 ↦
    hMγ ▸ shellSize_le_of_shellEvent (hsh k h1 h2) (by omega)
  have hC₁s : C₁ * Cs ≤ 7 * K := by nlinarith
  have hC₂s : C₂ * Cs ≤ 7 * K := by nlinarith
  have hsub {i : ℤ} {z : Fin d → ℤ} (hi : i ≤ r) (hz : z ∈ cellIndex d i r) :
      cube ((3 : ℝ) ^ i • fun j ↦ (z j : ℝ)) i ⊆ cube 0 r := by
    have h := perturb_subcube_subset (1 : Mat d) 0 hi hz
    rwa [compare_rotCube_one, compare_rotCube_one, zero_add] at h
  have hfar : ∀ z ∈ farTiles d L r, homogErrorS (1 / 256) 1
      ((3 : ℝ) ^ (r - 3 * L - 3) • fun i ↦ (z i : ℝ)) (r - 3 * L - 3) (coeffField M.nu r ω)
      (sigmaBar M r) ≤ C₁ * ((Cu + Cs) * X) := by
    intro z hz
    have hE : homogErrorS (1 / 256) 1 ((3 : ℝ) ^ (r - 3 * L - 3) • fun i ↦ (z i : ℝ))
        (r - 3 * L - 3) (coeffField M.nu (r - 3 * L - 3) ω) (sigmaBar M (r - 3 * L - 3)) ≤
        Cu * X := (hun z hz).trans (mul_le_mul_of_nonneg_left hbX (by linarith))
    have h := (h₁ M γ hM (hγ.trans (min_le_left _ _)) L hL hLγ _ hH
      (by rw [hLH, ← mul_assoc]; exact hsm hC₁s) ω _ (r - 3 * L - 3) r r (by omega) (by omega)
      (hsub (by omega) hz.1) hsh').1 (hE.trans (hsm (by linarith)))
    rw [hLH] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    linarith
  have hnear' := (h₂ M γ hM (hγ.trans (min_le_right _ _)) L hL hLγ _ hH
    (by rw [hLH, ← mul_assoc]; exact hsm hC₂s) ω 0 (r - 2 * L + 1) r r (by omega) (by omega)
    (compare_cube_mono 0 (by omega)) fun k h1 h2 ↦ hsh' k (by omega) h2).1 hnear
  rw [hLH] at hnear'
  have h := h₃ L hL r (coeffField M.nu r ω) (fun R hR y k ↦ coeffField_isUniformlyElliptic M.nu_pos r ω
    (rotCube_isDomain hR y k).2.1) _ (Annealed.sigmaBar M r).2 _ (by positivity) hfar
  refine h.trans ?_
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (3 : ℝ) ^ (-(2 * (1 / 128) * L : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδ ▸ by positivity
  have hδ1 : δ ≤ 1 := hδ ▸ Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith)
  rw [← hδ]
  have hE0 := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 128) (1 : Mat d) 0 (r - 2 * L + 1)
    (coeffField M.nu (r - 2 * L + 1) ω) (sigmaBar M (r - 2 * L + 1))
  set E := homogErrorS (1 / 128) 1 0 (r - 2 * L + 1) (coeffField M.nu (r - 2 * L + 1) ω)
    (sigmaBar M (r - 2 * L + 1))
  have h4 : δ * (C₂ * (E + Cs * X)) ≤ C₂ * (δ * E) + C₂ * (Cs * X) := by
    have : δ * (C₂ * (Cs * X)) ≤ C₂ * (Cs * X) := mul_le_of_le_one_left (by positivity) hδ1
    linarith
  have h5 : C₁ * ((Cu + Cs) * X) + C₂ * (Cs * X) ≤ (C₁ + C₂) * (Cu + Cs) * X := by
    have : 0 ≤ C₂ * (Cu * X) := by positivity
    linarith
  have h6 : C₂ * (δ * E) ≤ (C₁ + C₂) * (Cu + Cs) * (δ * E) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ C₃ * (C₁ * ((Cu + Cs) * X) + δ * (C₂ * (E + Cs * X))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear' hδ0))
          (by linarith)
    _ ≤ C₃ * ((C₁ + C₂) * (Cu + Cs) * X + (C₁ + C₂) * (Cu + Cs) * (δ * E)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = K * X + K * (δ * E) := by rw [hK]; ring
    _ ≤ 7 * K * X + 7 * K * δ * E := by
      have : 0 ≤ K * X := mul_nonneg (by linarith) hX0
      have : 0 ≤ K * (δ * E) := mul_nonneg (by linarith) (by positivity)
      linarith

/-- `3^{-u L} ≤ ε` for `L ≥ (u ε)⁻¹`. -/
theorem rpow_neg_mul_le {u ε x : ℝ} (hu : 0 < u) (hε : 0 < ε) (hx : (u * ε)⁻¹ ≤ x) :
    (3 : ℝ) ^ (-(u * x)) ≤ ε := by
  have hx' : ε⁻¹ ≤ u * x := by
    rw [mul_inv, ← div_eq_inv_mul, div_le_iff₀' hu] at hx
    exact hx
  have hx0 : 0 ≤ u * x := (inv_pos.2 hε).le.trans hx'
  have hlog : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).2
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h : u * x ≤ (3 : ℝ) ^ (u * x) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 3 * (u * x))
    nlinarith
  rw [Real.rpow_neg (by norm_num)]
  exact inv_le_of_inv_le₀ hε (hx'.trans h)

/-- **Step D5.3, the full field on the good event**: under the hypothesis `2 C₅' L^{3/2} √γ ≤ 1`,
`ℰ_{1/128}(□_r; 𝐚_r, σ̄_r) ≤ 2 C₅' L^{3/2} √γ` for `n_tilt - 2L ≤ r ≤ m`, and the same bound holds for
`ℰ_{1/64}(□_r; 𝐚_r, σ̄_r)`. -/
theorem exists_full_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar)
    {Cu Cs : ℝ} (hCu : 1 ≤ Cu) (hCs : 1 ≤ Cs) :
    ∃ (C γ₀ : ℝ) (L₁ : ℕ), 1 ≤ C ∧ 0 < γ₀ ∧ 1 ≤ L₁ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (J L : ℕ), L₁ ≤ L → 2 * C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ≤ 1 →
      ∀ (F : ℤ → ShellField d) (Hf : ℝ) (n m : ℤ),
      ∀ ω ∈ totalGood M F J L (Cu * Real.sqrt (L * γ)) (Cs * Real.sqrt L) Hf n m,
      ∀ r, n - 3 * L - 10 - 2 * L ≤ r → r ≤ m →
        homogErrorS (1 / 128) 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
          2 * C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ∧
        homogErrorS (1 / 64) 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
          2 * C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) := by
  obtain ⟨C, γ₀, hC, hγ₀, hstep⟩ := exists_full_error_step d hd hc hCu hCs
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (2 * (1 / 128) * (1 / (4 * (C + Cu))) : ℝ)⁻¹
  refine ⟨C + Cu, γ₀, L₁ + 1, by linarith, hγ₀, by omega, ?_⟩
  intro M γ hM hγ J L hL hsmall F Hf n m ω hω r hr hrm
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨X, hX⟩ : ∃ X, X = (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ := ⟨_, rfl⟩
  have hbX : Real.sqrt (L * γ) ≤ X := by
    rw [hX, rpow_mul_sqrt_eq]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hL1
  have hX0 : 0 ≤ X := (Real.sqrt_nonneg _).trans hbX
  have hstep' := hstep M γ hM hγ L (by omega)
  rw [← hX] at hsmall hstep' ⊢
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (3 : ℝ) ^ (-(2 * (1 / 128) * L : ℝ)) := ⟨_, rfl⟩
  have hδ1 : (C + Cu) * δ ≤ 1 / 4 := by
    have h : δ ≤ 1 / (4 * (C + Cu)) := hδ ▸ rpow_neg_mul_le (by norm_num) (by positivity)
      (hL₁.trans (by exact_mod_cast (by omega : L₁ ≤ L)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  rw [← hδ] at hstep'
  have hδ0 : 0 ≤ δ := hδ ▸ by positivity
  obtain ⟨-, hbase, hun, hsh, -⟩ := hω
  have key : ∀ (N : ℕ) (q : ℤ), q = n - 3 * L - 10 - 2 * L + N → q ≤ m →
      homogErrorS (1 / 128) 1 0 q (coeffField M.nu q ω) (sigmaBar M q) ≤ 2 * (C + Cu) * X := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro q hq hqm
      have hCX : 0 ≤ C * X := by positivity
      have hCuX : 0 ≤ Cu * X := by positivity
      rcases lt_or_ge q (n - 3 * L - 10) with h | h
      · refine (hbase q (by omega) h).trans ?_
        have := mul_le_mul_of_nonneg_left hbX (zero_le_one.trans hCu)
        linarith
      · have hE := ih (N - 2 * L + 1) (by omega) (q - 2 * L + 1) (by omega) (by omega)
        refine (hstep' (by linarith) ω q (hun q h hqm)
          (fun k h1 h2 ↦ hsh k (by omega) (by omega)) (hE.trans hsmall)).trans ?_
        have h1 : C * δ ≤ 1 / 4 := by
          have : 0 ≤ Cu * δ := by positivity
          linarith
        have h2 := (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ C * δ)).trans
          (mul_le_mul_of_nonneg_right h1 (by positivity))
        linarith
  have h := key (r - (n - 3 * L - 10 - 2 * L)).toNat r (by omega) hrm
  exact ⟨h, (homogErrorS_antitone (by norm_num) (by norm_num) ..).trans h⟩

end QuenchedIntermittency.ShellGoodErrors
