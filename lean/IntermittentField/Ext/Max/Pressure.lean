module

public import IntermittentField.Exponents.Maximal.Condition
import AnomalousScaling.Common.Range.Arithmetic
import IntermittentField.Block.Objects.Scales

/-! # The maximal estimate on the pressure order window

(M3) and (11.17), with the low-order inputs of *The multifractal structure*, Section 6.2.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

/-- *The intermittent field* (M3) and (11.17) uniformly on the compact order window of *The
multifractal structure*. Use the dimensional lattice radius from the window geometry. The low-order
AZ inputs are the bottom moment floor, the normalized residue condition, the root mean, the
shell-weight moment, and the empty-index tree and size bounds. -/
theorem exmax_M3_cond_of_H32 (d : ℕ) [NeZero d] {cstar κ γ : ℝ} (hκ : 2 / 3 < κ)
    (hγ : 0 < γ) (hγmax : γ ≤ 1 / 256)
    {p₁ P₁ : ℝ} (hp₁ : 1 ≤ p₁) (hP₁ : p₁ ≤ P₁)
    {csg : ℝ} (hcsg : csg ∈ Set.Ioc (0 : ℝ) 1)
    (hGauss : ∀ (M : ABKModel d) (w : Window d) (α : {k : ℤ // w.scale < k} → ℝ),
      (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2)
    {jd : ℕ} (hjd : 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd)
    {Cδ Ctr A cT Csl : ℝ} (hCtr : 1 ≤ Ctr) (hA : 0 ≤ A) (hCsl : 1 ≤ Csl) :
    let h := (blockLength κ γ).toNat
    let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
    ∀ (hH32 : ∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
        AlmostMonotone M n e' e' p κ r (3 / 2) b)
    (hfloor : ∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 →
        ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ structureFunction M n e' e' p (n + 2))
    (hrobust : ∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      let h := (blockLength κ γ).toNat
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p) ≤
        2 + 2 * ENNReal.ofReal A *
          (max (structureFunction M n e' e' p (n + 2))
            ((Finset.range b).sup fun a ↦
              structureFunction M n e' e' p (residueScale n (blockLength κ M.gamma) r a))) ^ (1 / p))
    (hshell : ∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → ∀ (w : Window d) (top : ℤ),
      ∫⁻ ω, ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ (blockLength κ γ).toNat)
        CΦ p (windowShellSum γ top w ω)) ^ (4 : ℝ) ∂completedLaw M ≤ 81)
    (htree : ∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (w : Window d),
      w.scale = residueScale n (blockLength κ M.gamma) r b →
      let h := (blockLength κ γ).toNat
      n + 2 + (h : ℤ) ≤ w.scale →
      ∀ (V : Window d), V.scale = w.scale + h →
      (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
      ∀ (top : ℤ), V.scale ≤ top →
      outsideSigma M V ≤ outsideSigma M w ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M V) (completedLaw M)
          (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
        ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M)
          (flatObservable (sigmaBar M) Cδ M.nu n e' p top w) ω ≤
          ENNReal.ofReal Ctr ^ p * robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) *
            Ξ ω * ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h) CΦ p (windowShellSum γ top w ω))),
    ∃ C ≥ (1 : ℝ),
      CΦ ≤ C * 3 ^ ((1 + (d : ℝ) / 2) * h) ∧
      (∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ → ∀ x,
        phiWeight csg (thetaOne cT cstar γ h) CΦ p x ≤ (1 + CΦ ^ p) * Real.exp (csg / 128 * x ^ 2)) ∧
      (∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ →
        ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
        ∀ (e' : Vec d), vecNorm e' = 1 →
        let h := (blockLength κ γ).toNat
        ∀ (w : Window d) (hn : n + 2 + (h : ℤ) ≤ w.scale) (top : ℤ), w.scale + h ≤ top →
        ∀ (V : Window d), V.scale = w.scale + h →
        (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
        let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
        let S := structureFn M e' p w.scale n (by omega)
        outsideSigma M V ≤ outsideSigma M w ∧
        ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
          (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
            ENNReal.ofReal (C ^ p) * S * Ξ ω *
              ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h) CΦ p (windowShellSum γ top w ω))) ∧
          ∀ᵐ ω ∂completedLaw M,
            condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
      ∃ Cpg > (0 : ℝ), ∀ p : ℝ, p₁ ≤ p → p ≤ P₁ →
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
  intro h CΦ hH32 hfloor hrobust hshell htree
  let Cmom := 9 * Ctr * (2 * (8 / 3 + 2 * A))
  let Ccoeff := 4 * (1 + Csl * chiConstant d + 10)
  let C := max Cmom Ccoeff
  have hCmom : 1 ≤ Cmom := by
    have hc : 1 ≤ 2 * (8 / 3 + 2 * A) := by linarith only [hA]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hCtr) hc
  have hC : 1 ≤ C := hCmom.trans (le_max_left ..)
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  have hB : 0 ≤ 1 + Csl * chiConstant d := by positivity
  have hCΦ : 0 ≤ CΦ := by dsimp [CΦ, badConstant]; positivity
  have hscale : CΦ ≤ C * 3 ^ ((1 + (d : ℝ) / 2) * h) := by
    let K := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * h)
    have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
    have hBK := le_mul_of_one_le_right hB hK
    change 4 * (1 + Csl * chiConstant d + 5 * (2 * K)) ≤ C * K
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right Cmom Ccoeff) (zero_le_one.trans hK))
    dsimp only [Ccoeff]
    nlinarith only [hBK]
  have HM3 : ∀ {p : ℝ}, p₁ ≤ p → p ≤ P₁ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      let h := (blockLength κ γ).toNat
      ∀ (w : Window d) (hn : n + 2 + (h : ℤ) ≤ w.scale) (top : ℤ), w.scale + h ≤ top →
      ∀ (V : Window d), V.scale = w.scale + h →
      (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
      let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let S := structureFn M e' p w.scale n (by omega)
      outsideSigma M V ≤ outsideSigma M w ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
          ENNReal.ofReal (C ^ p) * S * Ξ ω *
            ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h) CΦ p (windowShellSum γ top w ω))) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
    intro p hp hpP M hM hrot n hmol e' he' _ w hn top htop V hV hchild
    obtain rfl : γ = M.gamma := hM.1.symm
    have hh : (h : ℤ) = blockLength κ M.gamma :=
      Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _)))
    have hh₄ := AnomalousScaling.Range.four_le_block_length hγ hγmax hκ hh
    have hhpos : 0 < blockLength κ M.gamma := by omega
    obtain ⟨r, b, -, hw, -, -⟩ := bkobj_residue (j₀ := 0) (j₁ := 0) hhpos (n := n) (m := w.scale)
      (by simpa only [Nat.cast_zero, zero_mul, add_zero] using (show n + 2 ≤ w.scale by omega))
    obtain ⟨hUV, Ξ, hΞ, hparent, hraw⟩ :=
      htree hp hpP M hM hrot n e' he' r b w hw hn V hV hchild top (hV ▸ htop)
    have hsize : ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 := by
      rw [← lintegral_condLExp (hUV.trans (outsideSigma_le_completedSigma M w))]
      exact (lintegral_mono_ae hparent).trans_eq (by simp)
    have hnorm := (exmax_moments_of_H32 hrot (hp₁.trans hp) hCtr hA
      (show n + 2 ≤ w.scale by omega) he' r b hw
      (hH32 hp hpP M hM hrot n hmol e' he' r b) (hfloor hp hpP M hM hrot n e' he')
      (hrobust hp hpP M hM hrot n e' he' r b) hΞ hsize (hshell hp hpP M hM w top) hraw).2
    have hCp : Cmom ^ p ≤ C ^ p :=
      Real.rpow_le_rpow (zero_le_one.trans hCmom) (le_max_left ..) (zero_le_one.trans (hp₁.trans hp))
    exact ⟨hUV, Ξ, hΞ, hnorm.mono (fun ω hω ↦ hω.trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hCp) le_rfl) le_rfl) le_rfl)),
      hparent⟩
  refine ⟨C, hC, hscale, fun _ _ ↦ exmax_phi_le hcsg.1.le hCΦ, ?_, ?_⟩
  · exact HM3
  ·
    let Cpg := C ^ P₁ * (7 * (1 + (max 1 CΦ) ^ P₁))
    have hP₁0 : 0 ≤ P₁ := zero_le_one.trans (hp₁.trans hP₁)
    refine ⟨Cpg, mul_pos (zero_lt_one.trans_le (Real.one_le_rpow hC hP₁0)) (by positivity), ?_⟩
    intro p hp hpP
    have hp0 : 0 ≤ p := (zero_le_one.trans (hp₁.trans hp))
    have hCpg : C ^ p * (7 * (1 + CΦ ^ p)) ≤ Cpg := by
      have hpow : CΦ ^ p ≤ (max 1 CΦ) ^ P₁ :=
        (Real.rpow_le_rpow hCΦ (le_max_right ..) hp0).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left ..) hpP)
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC hpP)
        (mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) (by norm_num))
        (by positivity) (Real.rpow_nonneg (zero_le_one.trans hC) _)
    have H := exmax_cond_from_parent d (cstar := cstar) (Cδ := Cδ) (κ := κ) (cT := cT) hcsg hGauss hjd
      (hγmax.trans (by norm_num)) hC hCΦ (exmax_phi_le hcsg.1.le hCΦ (p := p))
    have H' := H (HM3 hp hpP)
    intro M hM hrot N₁ N₂ hN₁ hN₂ h g hh hg hmol e' he' w hw hws hI zs hzs
    obtain ⟨hQ, hU, G, hG, htail, hbound⟩ :=
      H' M hM hrot N₁ N₂ hN₁ hN₂ hh hg hmol e' he' w hw hws hI zs hzs
    exact ⟨hQ, hU, G, hG, htail, hbound.mono fun ω hω hωG ↦
      (hω hωG).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCpg) le_rfl)⟩

end IntermittentField
