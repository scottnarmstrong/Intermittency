module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Good
public import QuenchedIntermittency.Frozen.Defs.Separation_qibTilde
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.CutoffShift
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.FineField
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.FullField

/-! # The errors on the good event

Step D5 of `sections/13-bshells.tex`, (e.bsD.errors): on `G_tot`, the errors of index `1/64` of the full
field `(𝐚_r, σ̄_r)`, of the fine field `(𝐚_{r_*}, σ̄_{r_*})`, `r_* = r - 3L - 3`, and of the field
`𝐚_m - (𝐤_m - 𝐤_r)_{□_r}` on the cubes `□_r`; and the same bounds with the probability of `G_tot`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open QuenchedIntermittency.ShellGrowth QuenchedIntermittency.ShellTilt
open QuenchedIntermittency.ShellTiltLaw

namespace QuenchedIntermittency.ShellGoodErrors

/-- **Step D5.4, the error `e(r)`**: the shells above `□_r`, centred on `□_r`, on the good event. -/
theorem exists_tilde_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar)
    {Cs K : ℝ} (hCs : 1 ≤ Cs) (hK : 1 ≤ K) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ L : ℕ, 1 ≤ L → C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ≤ 1 →
      ∀ (ω : ℤ → ShellField d) (r m : ℤ), r ≤ m →
      (∀ k, r < k → k ≤ m → ω ∈ shellEvent M L (Cs * Real.sqrt L) k) →
      homogErrorS (1 / 64) 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
        K * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) →
      homogErrorS (1 / 64) 1 0 r (Separation.qibTilde M.nu ω m r) (sigmaBar M r) ≤
        C * ((L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := exists_error_tilde_le d hd hc (s := 1 / 64) (by norm_num)
    (by norm_num)
  have h1 : K + Cs ≤ C * (K + Cs) := le_mul_of_one_le_left (by linarith) hC
  refine ⟨C * (K + Cs), γ₀, by linarith, hγ₀, ?_⟩
  intro M γ hM hγ L hL hsmall ω r m hrm hsh hE
  have hMγ : γ = M.gamma := hM.1.symm
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨X, hX⟩ : ∃ X, X = (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ := ⟨_, rfl⟩
  have hHX : Cs * Real.sqrt L * Real.sqrt γ ≤ Cs * X := by
    rw [hX, rpow_mul_sqrt_eq, mul_assoc, ← Real.sqrt_mul L.cast_nonneg]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL1) (by linarith)
  have hX0 : 0 ≤ X := hX ▸ by positivity
  rw [← hX] at hsmall hE ⊢
  have hCK : 0 ≤ C * (K * X) := by positivity
  have hCC : 0 ≤ C * (Cs * X) := by positivity
  have hHX' := mul_le_mul_of_nonneg_left hHX (zero_le_one.trans hC)
  have hE1 : K * X ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hX0).trans hsmall
  refine (h M γ hM hγ (Cs * Real.sqrt L) (by positivity) (by linarith) ω r m hrm
    (fun k h2 h3 ↦ hMγ ▸ shellSize_le_of_shellEvent (hsh k h2 h3) (by omega)) (hE.trans hE1)).trans ?_
  have := mul_le_mul_of_nonneg_left hE (zero_le_one.trans hC)
  linarith

/-- **(e.bsD.errors)**, Step D5 of `sections/13-bshells.tex`. For the constants `C_u`, `C_s` of `G_tot`
there are `C₅`, `C₆`, `L₁` and `γ₀`, depending only on `d`, `c_*`, `C_u` and `C_s`, such that for
`L ≥ L₁`, `γ ≤ γ₀` and `C₆ 3^{2tL} L^{3/2} √γ ≤ 1`, `t = 1/64`, on `G_tot`:
`E_full(r) ≤ C₅ L^{3/2} √γ` and `E_fine(r) ≤ C₅ √(L γ)` for `n_tilt ≤ r ≤ m`, `n_tilt = n - 3L - 10`, and
`e(r) ≤ C₅ L^{3/2} √γ ≤ 1` for `n ≤ r ≤ m`. -/
theorem exists_errors_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar)
    {Cu Cs : ℝ} (hCu : 1 ≤ Cu) (hCs : 1 ≤ Cs) :
    ∃ (C₅ C₆ γ₀ : ℝ) (L₁ : ℕ), 1 ≤ C₅ ∧ 1 ≤ C₆ ∧ 0 < γ₀ ∧ 1 ≤ L₁ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ J L : ℕ, L₁ ≤ L →
      C₆ * ((3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ≤ 1 →
      ∀ (F : ℤ → ShellField d) (Hf : ℝ) (n m : ℤ),
      ∀ ω ∈ totalGood M F J L (Cu * Real.sqrt (L * γ)) (Cs * Real.sqrt L) Hf n m,
      (∀ r, n - 3 * L - 10 ≤ r → r ≤ m →
        homogErrorS (1 / 64) 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
          C₅ * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ ∧
        homogErrorS (1 / 64) 1 0 r (coeffField M.nu (r - 3 * L - 3) ω)
          (sigmaBar M (r - 3 * L - 3)) ≤ C₅ * Real.sqrt (L * γ)) ∧
      (∀ r, n ≤ r → r ≤ m →
        homogErrorS (1 / 64) 1 0 r (Separation.qibTilde M.nu ω m r) (sigmaBar M r) ≤
          C₅ * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ∧
      C₅ * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ ≤ 1 := by
  obtain ⟨A, g₁, L₁, hA, hg₁, hL₁, h₁⟩ := exists_full_error_le d hd hc hCu hCs
  obtain ⟨B, g₂, hB, hg₂, h₂⟩ := exists_fine_error_step d hd hc hCu hCs
    (by linarith : (1 : ℝ) ≤ 2 * A)
  obtain ⟨D, g₃, hD, hg₃, h₃⟩ := exists_tilde_error_le d hd hc hCs (by linarith : (1 : ℝ) ≤ 2 * A)
  refine ⟨2 * A + B + D, 2 * A + B + D, min g₁ (min g₂ g₃), L₁, by linarith, by linarith,
    lt_min hg₁ (lt_min hg₂ hg₃), hL₁, ?_⟩
  intro M γ hM hγ J L hL hsmall F Hf n m ω hω
  have hL0 : 1 ≤ L := hL₁.trans hL
  obtain ⟨X, hX⟩ : ∃ X, X = (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ by positivity
  have h3 : 1 ≤ (3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  have h₁' := h₁ M γ hM (hγ.trans (min_le_left _ _)) J L hL
  have h₂' := h₂ M γ hM (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) L hL0
  have h₃' := h₃ M γ hM (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) L hL0
  simp only [mul_assoc _ ((L : ℝ) ^ (3 / 2 : ℝ))] at hsmall h₂' ⊢
  rw [← hX] at hsmall h₁' h₂' h₃' ⊢
  have h3X : X ≤ (3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) * X := le_mul_of_one_le_left hX0 h3
  have hsm {c : ℝ} (h : c ≤ 2 * A + B + D) :
      c * ((3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) * X) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h (hX0.trans h3X)).trans hsmall
  have hsmX {c : ℝ} (h0 : 0 ≤ c) (h : c ≤ 2 * A + B + D) : c * X ≤ 1 :=
    (mul_le_mul_of_nonneg_left h3X h0).trans (hsm h)
  have hup {c : ℝ} (h : c ≤ 2 * A + B + D) {x : ℝ} (hx : 0 ≤ x) : c * x ≤ (2 * A + B + D) * x :=
    mul_le_mul_of_nonneg_right h hx
  have hfull := h₁' (hsmX (by linarith) (by linarith)) F Hf n m ω hω
  refine ⟨fun r hr hrm ↦ ⟨?_, ?_⟩, fun r hr hrm ↦ ?_, hsmX (by linarith) le_rfl⟩
  · exact (hfull r (by omega) hrm).2.trans (hup (by linarith) hX0)
  · exact (h₂' (hsm (by linarith)) ω r (hω.2.2.1 r hr hrm)
      (fun k hk hk' ↦ hω.2.2.2.1 k (by omega) (by omega))
      (hfull (r - 2 * L + 1) (by omega) (by omega)).1).trans (hup (by linarith) (Real.sqrt_nonneg _))
  · exact (h₃' (hsmX (by linarith) (by linarith)) ω r m hrm
      (fun k hk hk' ↦ hω.2.2.2.1 k (by omega) hk') (hfull r (by omega) hrm).2).trans
      (hup (by linarith) hX0)

/-- **Step D5** of `sections/13-bshells.tex`: the probability `P̃[G_tot] ≥ e^{-(N + 10L)}` of
`exists_totalGood_probability` and the bounds (e.bsD.errors) on `G_tot`, with constants which depend
only on `d` and `c_*`. -/
theorem exists_goodEvent_errors (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ (Cu Cs Cf C₅ C₆ γ₀ : ℝ) (L₁ : ℕ), 1 ≤ Cu ∧ 1 ≤ Cs ∧ 1 ≤ Cf ∧ 1 ≤ C₅ ∧ 1 ≤ C₆ ∧ 0 < γ₀ ∧
      γ₀ ≤ 1 / 2048 ∧ aOff d + 4 ≤ L₁ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ J L : ℕ, 2 ≤ J → L₁ ≤ L →
      (∀ z ∈ Z, siteCell z ⊆ cube 0 L) → γ * (3 * L + 10) ≤ 1 →
      C₆ * ((3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ≤ 1 →
      ∀ (n m : ℤ) (N : ℕ), m = n + N → ∀ F : ℤ → ShellField d,
      let P := stackTilt M β Z A (Finset.Icc (n - 3 * L - 10) m)
      (∀ k x a b, F k x a b = ∫ ω, ω k x a b ∂P) →
      let G := totalGood M F J L (Cu * Real.sqrt (L * γ)) (Cs * Real.sqrt L)
        (Cf * Real.sqrt (J * L * γ)) n m
      MeasurableSet G ∧ Real.exp (-(N + 10 * L)) ≤ P.real G ∧ ∀ ω ∈ G,
        (∀ r, n - 3 * L - 10 ≤ r → r ≤ m →
          homogErrorS (1 / 64) 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
            C₅ * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ ∧
          homogErrorS (1 / 64) 1 0 r (coeffField M.nu (r - 3 * L - 3) ω)
            (sigmaBar M (r - 3 * L - 3)) ≤ C₅ * Real.sqrt (L * γ)) ∧
        (∀ r, n ≤ r → r ≤ m →
          homogErrorS (1 / 64) 1 0 r (Separation.qibTilde M.nu ω m r) (sigmaBar M r) ≤
            C₅ * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ) ∧
        C₅ * (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt γ ≤ 1 := by
  obtain ⟨Cu, Cs, Cf, c₆, g, hCu, hCs, hCf, hc₆, hg, hg', hP⟩ := exists_totalGood_probability d hd hc
  obtain ⟨C₅, C₆, γ₀, L₁, hC₅, hC₆, hγ₀, hL₁, hE⟩ := exists_errors_le d hd hc hCu hCs
  refine ⟨Cu, Cs, Cf, C₅, C₆ + c₆, min g γ₀, L₁ + (aOff d + 4), hCu, hCs, hCf, hC₅, by linarith,
    lt_min hg hγ₀, (min_le_left _ _).trans hg', by omega, ?_⟩
  intro M γ hM hR hγ Z A hA β hβ hβ' J L hJ hL hZ hγL hsmall n m N hN F P hF G
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) *
    Real.sqrt γ := ⟨_, rfl⟩
  rw [← hY] at hsmall
  have hbY : Real.sqrt (L * γ) ≤ Y := by
    rw [hY, mul_assoc, rpow_mul_sqrt_eq]
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL1).trans (le_mul_of_one_le_left
      (by positivity) (Real.one_le_rpow (by norm_num) (by positivity)))
  have hY0 : 0 ≤ Y := (Real.sqrt_nonneg _).trans hbY
  have h1 : c₆ * Y ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hY0).trans hsmall
  have h2 : C₆ * Y ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hY0).trans hsmall
  have hY1 : Y ≤ 1 := (le_mul_of_one_le_left hY0 hc₆).trans h1
  have h3 : L * γ ≤ Y := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ L * γ), sq]
    exact (mul_le_mul hbY (hbY.trans hY1) (Real.sqrt_nonneg _) hY0).trans_eq (mul_one _)
  obtain ⟨hG, hPG⟩ := hP M γ hM hR (hγ.trans (min_le_left _ _)) Z A hA β hβ hβ' J L hJ (by omega) hZ
    hγL ((mul_le_mul_of_nonneg_left h3 (by linarith)).trans h1) n m N hN F hF
  exact ⟨hG, hPG, hE M γ hM (hγ.trans (min_le_right _ _)) J L (by omega) (hY ▸ h2) F _ n m⟩

end QuenchedIntermittency.ShellGoodErrors
