module

public import IntermittentField.Exponents.Joining.WindowB.Window
public import QuenchedIntermittency.Ext.UpdB.Extended.WindowMoments
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Maximal.Moment

/-!
# The window bound of the joining, against the running maximum

`sections/12-order.tex:86, 93`: Lemma 11.4 of *The intermittent field* and Step 1 of its joining
hold without the molecular condition, at the orders `2 ≤ p ≤ γ ^ (-1 + δ)`, with the running maximum
`max_{n + 2 ≤ l' ≤ L} 𝒮^ν_p(l'; n)` in place of `𝒮^ν_p(L; n)`.

It is the window bound of *The intermittent field* at one window with an arbitrary majorant,
`IntermittentField.exmax_cond_window_of_majorant` and `IntermittentField.exjwin_window_of_majorant`,
applied to the parent-window moments at the wide orders.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The window bound (e.ex.window) at the orders `2 ≤ p ≤ γ ^ (-1 + δ)`, with the running maximum
of the structure functions. -/
theorem order_window (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ jd cd : ℕ, 2 ≤ cd ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)), ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (N₁ N₂ : ℤ), 2 ≤ N₁ → 2 ≤ N₂ →
      let h := (blockLength (3 / 4) γ).toNat
      let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
      (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
      ∀ (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
      ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ → cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
      ∀ zs : Fin d → ℤ,
        (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
      cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4) ⊆
          Metric.ball (0 : Vec d) (1 / 4) ∧
        ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p w
            (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0))
          ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) *
            (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) * p / 2)) *
            (Finset.Icc (-(N₁ + N₂) + 2) (-N₁)).sup
              (structureFunction M (-(N₁ + N₂)) e' e' p) *
          ∫⁻ ω, ENNReal.ofReal (cubeOscillation
              (cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)) (-N₁ + g + jd + 4)
              (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
                (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p
            ∂M.P.toMeasure + ENNReal.ofReal C := by
  obtain ⟨csgG, hcsgG, hGauss, -⟩ := exmax_cond d hd
  obtain ⟨jd, -, hjd⟩ := exmax_exists_jd d
  obtain ⟨C, Cδ, Csl, csg₀, cT, hC, -, hCsl, hcsg₀, -, HM⟩ := orderWindowMoments_of_rarePower d hd hcstar
  obtain ⟨csg, hcsgdef⟩ : ∃ csg : ℝ, csg = min csg₀ csgG := ⟨_, rfl⟩
  have hcsg : 0 < csg := by rw [hcsgdef]; exact lt_min hcsg₀ hcsgG.1
  have hcsg₁ : csg ≤ csg₀ := by rw [hcsgdef]; exact min_le_left ..
  have hcsg₂ : csg ≤ csgG := by rw [hcsgdef]; exact min_le_right ..
  obtain ⟨γ₁, hγ₁, HM⟩ := HM (3 / 4) (by norm_num) (min (δ / 2) (1 / 4))
    ⟨lt_min (half_pos hδ.1) (by norm_num), min_le_right ..⟩ csg ⟨hcsg, hcsg₁⟩ 8 (by norm_num)
    (by linarith only [hcsg₁, hcsg])
  obtain ⟨γ₂, hγ₂, HW⟩ := exjwin_window_of_majorant d hd cstar hcstar (3 / 4) csg hcsg jd Cδ
  refine ⟨jd, jd + 6, by omega, min γ₁ γ₂, lt_min hγ₁.1 hγ₂, fun γ hγ hle p hp ↦ ?_⟩
  have hle₁ := hle.trans (min_le_left ..)
  have hγ₄ : γ ≤ 1 / 256 := hle₁.trans hγ₁.2
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = (blockLength (3 / 4) γ).toNat := ⟨_, rfl⟩
  obtain ⟨CΦ, hCΦ⟩ : ∃ CΦ : ℝ, CΦ = phiCoefficient Csl (chiConstant d) (badConstant d h) := ⟨_, rfl⟩
  have hCΦ₀ : 0 ≤ CΦ := by
    have hsl : 0 ≤ Csl := zero_le_one.trans hCsl
    rw [hCΦ]
    unfold phiCoefficient chiConstant badConstant
    positivity
  have hhb : (h : ℤ) = blockLength (3 / 4) γ := by
    rw [hh]
    exact Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)))
  obtain ⟨Cw, hCw, HW⟩ := HW (P := p) hγ (hle.trans (min_le_right ..)) hp₁
    (C ^ p * (7 * (1 + CΦ ^ p))) (by positivity)
  refine ⟨Cw, hCw, ?_⟩
  intro M hM hrot N₁ N₂ h₁ h₂ h' g hN₂ hN₁ e' ξ he' hξ w hw hws hI zs hzs
  have hh' : h' = h := hh.symm
  have hceil := exmax_four_le_ceil h₁ h₂
  refine HW hp₁ le_rfl M hM hrot N₁ N₂ h₁ h₂ e' ξ he' hξ w hw hws zs _ ?_
  have hparent := (HM γ ⟨hγ, hle₁⟩ p hp₁ (order_sqrt_mul_le_rpow hγ (hγ₄.trans (by norm_num)) hp.2
    (min_le_left ..)) M hM hrot h hhb (-(N₁ + N₂)) e' he' w (by omega) 0 (by omega)).2.2.2
  have hGauss' : ∀ (M : ABKModel d) (w : Window d) (α : {k : ℤ // w.scale < k} → ℝ),
      (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2 :=
    fun M w α hα hs hα₁ ↦ (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hcsg₂ (sq_nonneg _)))).trans (hGauss M w α hα hs hα₁)
  have hkey := exmax_cond_window_of_majorant d (κ := 3 / 4) (p := p) (Cδ := Cδ) (C := C) (CΦ := CΦ) (cT := cT)
    ⟨hcsg, hcsg₂.trans hcsgG.2⟩ hGauss' hjd (hγ₄.trans (by norm_num)) hC hCΦ₀
    (exmax_phi_le hcsg.le hCΦ₀) M hM (-(N₁ + N₂)) (-N₁) g (by omega) (by omega) e' w hw hws ((Finset.Icc (-(N₁ + N₂) + 2) w.scale).sup
      (structureFunction M (-(N₁ + N₂)) e' e' p))
    (fun V _ hV ↦ by
      rw [← hh, hCΦ]
      exact hparent V (by simpa only [← hh] using hV)) zs hzs
  rw [hws] at hkey
  exact ⟨hkey.1, exmax_starCube_subset_half hN₁ hI hzs, hkey.2⟩

end QuenchedIntermittency
