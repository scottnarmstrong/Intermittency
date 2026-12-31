module

public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Exponents.Joining.WindowB.Window
public import AnomalousScaling.Frozen.Defs.growthExponent
import IntermittentField.Exponents.Joining.Main.Step2
import IntermittentField.Exponents.Joining.Short
import IntermittentField.Exponents.Joining.Chain.Arith

/-! The inviscid binary joining inequality on the compact order window of *The multifractal
structure*, §6.2. The conditional maximal estimate, short growth bound and oscillation bound remain
explicit. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- Binary joining at every order of `[p₁, P₁]`, with a common constant and power
of `N₁ + N₂ + 3`. The inputs are the conditional bound (11.17) of *The intermittent field*, the
short growth estimate with `2 ξ̄ₚ < p`, and the polynomial window oscillation estimate used in Step
1 of the pressure proof in *The multifractal structure*. -/
theorem inviscidStructureFn_joining_of_cond_growth_oscillation
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ) (p₁ P₁ : ℝ) (hp₁ : 1 ≤ p₁) (hP₁ : p₁ ≤ P₁)
    (csg : ℝ) (hcsg : 0 < csg) (jd cd : ℕ) (hcd : 2 ≤ cd) (Cδ₀ : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (Cg Cp Cpg Co q : ℝ), 0 < Cp → 0 < Cpg → 0 < Co → 0 ≤ q →
    (∀ p : ℝ, p₁ ≤ p → p ≤ P₁ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (N₁ N₂ : ℤ) (_ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂),
      let h := (blockLength κ γ).toNat
      let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
      (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
      molecularRatio M.nu γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
        cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
      ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
      let Qs := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd)
      let Us := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)
      let 𝒢 := sigmaGT M (-N₁ + g) ⊔ sigmaLE M (-N₁ + g) Qsᶜ
      w.carrier ⊆ Qs ∧ Us ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) ∧
      ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
        completedLaw M Gᶜ ≤
          ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
        ∀ᵐ ω ∂completedLaw M, ω ∈ G →
          condLExp 𝒢 (completedLaw M)
            (flatObservable (sigmaBar M) Cδ₀ M.nu (-(N₁ + N₂)) e' p 0 w) ω ≤
            ENNReal.ofReal Cpg * structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega)) →
    (∀ p : ℝ, p₁ ≤ p → p ≤ P₁ →
      let ξ := γ * growthExponent d p * (1 + Cg / blockLength κ γ)
      2 * ξ < p ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, vecNorm e' = 1 → ∀ (J : ℤ) (hJ : 2 ≤ J) (t : ℕ),
          inviscidStructureFn M e' p (J + t) (by omega) ≤
            ENNReal.ofReal (Cp * (3 : ℝ) ^ (ξ * t)) * inviscidStructureFn M e' p J hJ) →
    (∀ p : ℝ, p₁ ≤ p → p ≤ P₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 →
      ∀ (J : ℤ) (hJ : 2 ≤ J) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ (9 : ℝ) ^ d * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
          cube (latticePt (-J) m) (((jd + 4 : ℕ) : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) (((jd + 4 : ℕ) : ℤ) - J))
            (((jd + 4 : ℕ) : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal (Co * ((J : ℝ) + 3) ^ q) * inviscidStructureFn M e' p J hJ) →
    ∃ Cγ : ℝ, 0 < Cγ ∧ ∀ p : ℝ, p₁ ≤ p → p ≤ P₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (Cγ * ((N₁ + N₂ : ℝ) + 3) ^ Cγ) *
            inviscidStructureFn M e' p N₁ h₁ * inviscidStructureFn M e' p N₂ h₂ := by
  obtain ⟨γw, hγw, HW⟩ := exjwin_window_of_cond d hd cstar hcstar κ csg hcsg jd cd Cδ₀
  obtain ⟨γb, hγb, HB⟩ := exjmain_step2_of_window_oscillation d hd cstar hcstar κ
  obtain ⟨γa, hγa, HA⟩ := exjchain_arith_of_oscillation_loss d hd cstar hcstar κ
  obtain ⟨γs, hγs, HS⟩ := exjoin_short_of_growth d hd cstar hcstar κ
  refine ⟨min (1 / 4) (min γw (min γb (min γa γs))), lt_min (by norm_num)
    (lt_min hγw (lt_min hγb (lt_min hγa hγs))), ?_⟩
  intro γ hγ hle Cg Cp Cpg Co q hCp hCpg hCo hq Hcond Hg Ho
  simp only [le_min_iff] at hle
  obtain ⟨hγ4, hγw', hγb', hγa', hγs'⟩ := hle
  have hP : 1 ≤ P₁ := hp₁.trans hP₁
  have hh : 0 < (blockLength κ γ : ℝ) := by
    have hglog : Real.logb 3 γ < 0 := Real.logb_neg (by norm_num) hγ (by linarith)
    exact_mod_cast (Int.ceil_pos.mpr (mul_pos (by linarith) (abs_pos.mpr hglog.ne)))
  obtain ⟨Cw, hCw, Hwin⟩ := HW hγ hγw' hP Cpg hCpg
  obtain ⟨C₁, hC₁, Hlarge⟩ := HB hγ hγb' hP hq hh jd cd Cw Co hCw hCo
  obtain ⟨Ca, hCa, Harith⟩ := HA γ hγ hγa' P₁ hP C₁ hC₁
  obtain ⟨Cs, hCs, Hshort⟩ := HS γ hγ hγs' P₁ hP cd Cp hCp
  let A := P₁ * (40 + d + γ) + q
  let Cγ := max (max Ca Cs) A
  refine ⟨Cγ, lt_max_of_lt_left (lt_max_of_lt_left hCa), ?_⟩
  intro p hp hpP M hM hrot e' he N₁ N₂ h₁ h₂
  have hpone := hp₁.trans hp
  have hN₁ : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
  have hN₂ : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
  have hn : (1 : ℝ) ≤ (N₁ + N₂ : ℝ) + 3 := by linarith
  have hA : p * (40 + d + γ) + q ≤ A := by
    exact add_le_add_left (mul_le_mul_of_nonneg_right hpP (by positivity)) q
  by_cases hcase : ((blockLength κ γ).toNat : ℤ) + 2 ≤ N₂ ∧
      ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd ≤ N₁
  · have hJ : 2 ≤ N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) := by omega
    have hlarge := Hlarge hpone hpP (Hwin hpone hpP (Hcond p hp hpP)) (Ho p hp hpP)
      M hM hrot e' he N₁ N₂ h₁ h₂ hJ hcase.1 hcase.2
    refine (Harith p q hpone hpP hq M hM hrot e' he N₁ N₂ h₁ h₂ hJ hlarge).trans ?_
    have hC : Ca ≤ Cγ := (le_max_left _ _).trans (le_max_left _ _)
    have hpow : p * (40 + d + γ) + q ≤ Cγ := hA.trans (le_max_right _ _)
    gcongr
  · have hsmall : N₂ < ((blockLength κ γ).toNat : ℤ) + 2 ∨
        N₁ < ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd := by
      omega
    obtain ⟨hξ, Hgrowth⟩ := Hg p hp hpP
    have Hg' (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
        (e' : Vec d) (he : vecNorm e' = 1) (J : ℤ) (hJ : 2 ≤ J) (t : ℕ) :
        inviscidStructureFn M e' p (J + t) (by omega) ≤
          ENNReal.ofReal (Cp * (3 : ℝ) ^ (p / 2 * t)) * inviscidStructureFn M e' p J hJ := by
      refine (Hgrowth M hM hrot e' he J hJ t).trans ?_
      gcongr
      · norm_num
      · linarith
    refine (Hshort p hpone hpP Hg' M hM hrot e' he N₁ N₂ h₁ h₂ hsmall).trans ?_
    have hC : Cs ≤ Cγ := (le_max_right _ _).trans (le_max_left _ _)
    have hpow : p ≤ Cγ := by
      refine le_trans ?_ (hA.trans (le_max_right _ _))
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      nlinarith
    gcongr

end IntermittentField
