module

public import IntermittentField.Exponents.Maximal.Condition
import AnomalousScaling.Weighted.Shells.Tails
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Ext.Max.Moments

/-!
# The conditional moment of the maximal observable at orders from one on

`sections/08-exponents.tex:156-171`, estimate (11.17), at the orders `1 ≤ p ≤ P₁` used in *The multifractal
structure*, `sections/06-pressure.tex:77`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

/-- ***The intermittent field* (11.17) at the orders `1 ≤ p ≤ P₁`, for every distance `g ≥ h + 4`** and every
window of rotation `1` and scale `ℓ` with `l_* = ℓ + g ≤ 0`, with one constant `Cpg` for all these orders. The
notation is that of `exmax_cond`, with `ℓ` for `-N₁` and `n` for `-(N₁ + N₂)`; the window need not lie in
`A_*`. This is the form used in *The multifractal structure*, `sections/06-pressure.tex:119`. -/
theorem exmax_cond_window_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ csg ∈ Set.Ioc (0 : ℝ) 1, ∃ jd : ℕ, 1 ≤ jd ∧ ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ ≥ Cδ₀, ∀ P₁ : ℝ,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ Cpg > (0 : ℝ), ∀ p : ℝ, 1 ≤ p → p ≤ P₁ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n ℓ g : ℤ) (hn : n + 2 + ((blockLength κ γ).toNat : ℤ) ≤ ℓ),
    ((blockLength κ γ).toNat : ℤ) + 4 ≤ g → ℓ + g ≤ 0 →
    molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d), w.rot = 1 → w.scale = ℓ →
    ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (ℓ + g) * zs i| ≤ (3 : ℝ) ^ (ℓ + g) / 2) →
    let Qs := cube ((3 : ℝ) ^ (ℓ + g) • fun i ↦ (zs i : ℝ)) (ℓ + g + jd)
    let 𝒢 := sigmaGT M (ℓ + g) ⊔ sigmaLE M (ℓ + g) Qsᶜ
    w.carrier ⊆ Qs ∧
    ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
      completedLaw M Gᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp 𝒢 (completedLaw M) (flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w) ω ≤
          ENNReal.ofReal Cpg * structureFn M e' p ℓ n (by omega) := by
  obtain ⟨csg₀, hcsg₀, C, hC, Csl, hCsl, cT, -, Cδ₀, hCδ₀, H⟩ :=
    exmax_moments_of_one_le d hd hcstar hκ
  obtain ⟨cG, hcG, hcG₁, hG⟩ := windowShellSum_gaussian d
  obtain ⟨jd, hjd₁, hjd⟩ := exmax_exists_jd d
  have hcsg : min csg₀ cG ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min hcsg₀ hcG, (min_le_right ..).trans hcG₁⟩
  refine ⟨min csg₀ cG, hcsg, jd, hjd₁, Cδ₀, hCδ₀, fun Cδ hCδ P₁ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H _ ⟨hcsg.1, min_le_left ..⟩ Cδ hCδ P₁
  refine ⟨γ₀, hγ₀, fun γ hγ hγle ↦ ?_⟩
  let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d (blockLength κ γ).toNat)
  have hCΦ : 0 ≤ CΦ := by dsimp [CΦ, chiConstant, badConstant]; positivity
  refine ⟨C ^ P₁ * (7 * (1 + max 1 CΦ ^ P₁)), by positivity, fun p hp hpP ↦ ?_⟩
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hconst : C ^ p * (7 * (1 + CΦ ^ p)) ≤ C ^ P₁ * (7 * (1 + max 1 CΦ ^ P₁)) := by
    have hpow : CΦ ^ p ≤ max 1 CΦ ^ P₁ :=
      (Real.rpow_le_rpow hCΦ (le_max_right ..) hp₀).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left ..) hpP)
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC hpP)
      (mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) (by norm_num)) (by positivity)
      (by positivity)
  have hcond := exmax_cond_window_from_parent d (Cδ := Cδ) (cT := cT) hcsg
    (fun M w α hα hs hsum ↦ (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right csg₀ cG) (sq_nonneg _)))).trans
        ((hG M w).1 α hα hs hsum).2)
    hjd (hγle.trans (hγ₀.2.trans (by norm_num))) hC hCΦ (exmax_phi_le (p := p) hcsg.1.le hCΦ)
    fun M hM hrot n hmol e' he' w hn top htop V hV hchild ↦ by
      obtain ⟨-, Ξ, hΞ, -, hbound, hparent⟩ := H γ hγ hγle p hp hpP M hM hrot n hmol e' he' w
        (by omega) top V (hV.trans_le htop) (Or.inr ⟨hn, hchild⟩)
      obtain ⟨z, hz, hwz⟩ := hchild
      exact ⟨(hparent z hz hwz).1, Ξ, hΞ, hbound, (hparent z hz hwz).2⟩
  intro M hM hrot n ℓ g hn hg hl hmol e' he' w hw hws zs hzs
  obtain ⟨hQ, G, hG', htail, hbound⟩ := hcond M hM hrot n ℓ g hn hg hl hmol e' he' w hw hws zs hzs
  exact ⟨hQ, G, hG', htail, hbound.mono fun ω hω hωG ↦
    (hω hωG).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) le_rfl)⟩

/-- ***The intermittent field* (11.17) at the orders `1 ≤ p ≤ P₁`**, with one constant `Cpg` for all these
orders. The notation is that of `exmax_cond`; the conclusion is the first premise of
`inviscidStructureFn_joining_of_cond_growth_oscillation` with `cd = jd + 6`. -/
theorem exmax_cond_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ csg ∈ Set.Ioc (0 : ℝ) 1, ∃ jd : ℕ, 1 ≤ jd ∧ ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ ≥ Cδ₀, ∀ P₁ : ℝ,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ Cpg > (0 : ℝ), ∀ p : ℝ, 1 ≤ p → p ≤ P₁ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (N₁ N₂ : ℤ) (_ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂),
    let h := (blockLength κ γ).toNat
    let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
    (h : ℤ) + 2 ≤ N₂ → g + (jd + 6 : ℕ) ≤ N₁ →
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
          (flatObservable (sigmaBar M) Cδ M.nu (-(N₁ + N₂)) e' p 0 w) ω ≤
          ENNReal.ofReal Cpg * structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega) := by
  obtain ⟨csg, hcsg, jd, hjd, Cδ₀, hCδ₀, H⟩ := exmax_cond_window_of_one_le d hd hcstar hκ
  refine ⟨csg, hcsg, jd, hjd, Cδ₀, hCδ₀, fun Cδ hCδ P₁ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H Cδ hCδ P₁
  refine ⟨γ₀, hγ₀, fun γ hγ hγle ↦ ?_⟩
  obtain ⟨Cpg, hCpg, H⟩ := H γ hγ hγle
  refine ⟨Cpg, hCpg, ?_⟩
  intro p hp hpP M hM hrot N₁ N₂ hN₁ hN₂ h g hh hg hmol e' he' w hw hws hI zs hzs
  have hceil := exmax_four_le_ceil hN₁ hN₂
  obtain ⟨hQ, hG⟩ := H p hp hpP M hM hrot (-(N₁ + N₂)) (-N₁) g (by omega) (by omega) (by omega) hmol e' he' w hw
    hws zs hzs
  exact ⟨hQ, exmax_starCube_subset_half hg hI hzs, hG⟩

end IntermittentField
