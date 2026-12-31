module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Prelim.Defs.Seminorms
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Dimension.Local.Dirichlet
import ScalarMultifractal.Dimension.Local.Energy.Remainder
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Slope

/-! # The comparison for one solution (Lemma 5.3, (e.dm.cmp.w))

Source: `sections/05-dimension.tex:118-125`, proved by Steps 1 to 3 (lines 129-168). The four
bounds hold for every solution `w` on `V_I = x + □_{l+2+b}`; Step 4 applies them to the solutions
with the affine data `e_a`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- The constants of the last bound: `N = M(V; w)`, `m = M(W; w - F)`, `E = E(w, W)`,
`t = 3^{-b/4}`, `Dv` and `Dw` the energies on `V` and `W`. -/
private theorem remainder_arith {C₁ C₂ C₃ C₄ Cs S N m E t e ζ Dv Dw σ R : ℝ}
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hCs : 0 ≤ Cs)
    (hN : 0 ≤ N) (hm : 0 ≤ m) (ht : 0 ≤ t) (he : 0 ≤ e) (hσ : 0 ≤ σ) (hDw : 0 ≤ Dw)
    (hosc : σ * N ^ 2 ≤ C₁ * Dv) (hE : E ≤ C₂ * (t + e) * N) (hζ : ζ ≤ Cs * N)
    (hmE : m ≤ E + C₃ * e * ζ) (hR : R ^ 2 ≤ S) :
    C₄ * (σ * m ^ 2 + R ^ 2 * Dw) ≤
      2 * C₄ * (C₂ + C₃ * Cs) ^ 2 * C₁ * (t ^ 2 + e ^ 2) * Dv + C₄ * S * Dw := by
  have h₁ : m ≤ (C₂ + C₃ * Cs) * (t + e) * N := by
    have a := mul_le_mul_of_nonneg_left hζ (mul_nonneg hC₃ he)
    have b : 0 ≤ C₃ * Cs * t * N := by positivity
    linarith only [hE, hmE, a, b]
  have h₂ : m ^ 2 ≤ 2 * (C₂ + C₃ * Cs) ^ 2 * (t ^ 2 + e ^ 2) * N ^ 2 := by
    refine (pow_le_pow_left₀ hm h₁ 2).trans ?_
    have a : (t + e) ^ 2 ≤ 2 * (t ^ 2 + e ^ 2) := by linarith only [sq_nonneg (t - e)]
    have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (C₂ + C₃ * Cs) ^ 2 * N ^ 2)
    linarith only [b]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hσ
  have h₄ := mul_le_mul_of_nonneg_left hosc
    (by positivity : 0 ≤ 2 * (C₂ + C₃ * Cs) ^ 2 * (t ^ 2 + e ^ 2))
  have h₅ := mul_le_mul_of_nonneg_right hR hDw
  have h₆ : σ * m ^ 2 + R ^ 2 * Dw ≤
      2 * (C₂ + C₃ * Cs) ^ 2 * C₁ * (t ^ 2 + e ^ 2) * Dv + S * Dw := by
    linarith only [h₃, h₄, h₅]
  have := mul_le_mul_of_nonneg_left h₆ hC₄
  linarith only [this]

/-- **(e.dm.cmp.w).** The bounds of Lemma 5.3 for a solution `w` on `V = x + □_{l+2+b}`, with the
constants and the hypotheses of the lemma: `k_*`, `ε_*`, `C'`, `C_ch` depend on `d`, and `C_cmp`, `γ₀`
on `d` and `c_*`. -/
theorem exists_localComparison_solution (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (k : ℕ) (εs C' Cch : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ C' ∧ 1 ≤ Cch ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∃ Ccmp γ₀ : ℝ, 1 ≤ Ccmp ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (l : ℤ), l ≤ -2 - b → ∀ x : Vec d,
    let W := cube x (l + 2); let V := cube x (l + 2 + b)
    ∀ ε₂ : ℝ, ε₂ ∈ Set.Ioc 0 εs → 2 * C' * Cch * b * ε₂ ≤ 1 → ∀ ω : ℤ → ShellField d,
    (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), cubeError M 0 x r (1 / 32) ω ≤ ε₂) →
    cubeError M (l + 2) x (l + 2) (1 / 32) ω ≤ ε₂ →
    ∀ w : H1Function V, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun V w 0 →
    ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer W w.toFun c ζ →
    let GF := solutionGrad W (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0
    sigmaBar M (l + 2) * cubeOscillation V (l + 2 + b) w.toFun ^ 2 ≤
      Ccmp * volumeAverage V (fun y ↦ M.nu * vecNormSq (w.grad y)) ∧
    (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), vecNorm ζ + cubeOscillation (cube x r) r w.toFun ≤
      Ccmp * cubeOscillation V (l + 2 + b) w.toFun) ∧
    affineExcessScaled (l + 2) W w.toFun ≤
      Ccmp * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * cubeOscillation V (l + 2 + b) w.toFun ∧
    volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (w.grad y - GF y)) ≤
      Ccmp * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2) *
          volumeAverage V (fun y ↦ M.nu * vecNormSq (w.grad y)) +
        Ccmp * γ * upperShellSize γ x l ω ^ 2 *
          volumeAverage W (fun y ↦ M.nu * vecNormSq (w.grad y)) := by
  obtain ⟨k, εs, C', Cch, hk, hεs, hC', hCch, H₁⟩ := exists_solution_slope_excess d
  obtain ⟨C₁, hC₁, H₂⟩ := exists_oscillation_besov_le_energy d
  obtain ⟨C₃, hC₃, H₃⟩ := exists_affine_dirichlet d hd
  obtain ⟨C₄, hC₄, H₄⟩ := exists_remainder_energy_le d
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  refine ⟨k, εs, C', Cch, hk, hεs, hC', hCch, fun cstar hc ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hdiff⟩ := hdiff cstar hc.1
  let P : ℝ := (3 / 2 * cstar ^ (-(1 / 2 : ℝ))) ^ 2
  let Q : ℝ := 2 * C₄ * (Cch * C' + C₃ * (2 * Cch)) ^ 2 * (2 * C₁)
  have hP : 0 ≤ P := sq_nonneg _
  have hQ : 0 ≤ Q := by positivity
  have hCC : 0 ≤ Cch * C' := by positivity
  refine ⟨1 + 2 * C₁ + 2 * Cch + Cch * C' + Q + C₄ * P, min γ₁ (1 / 256),
    by linarith only [hC₁, hCch, hCC, hQ, mul_nonneg hC₄.le hP],
    ⟨lt_min hγ₁.1 (by norm_num), min_le_right _ _⟩, ?_⟩
  set Ccmp := 1 + 2 * C₁ + 2 * Cch + Cch * C' + Q + C₄ * P with hCcmp
  have hCP := mul_nonneg hC₄.le hP
  intro γ M hM hγ b l hl x W V ε₂ hε hsmall ω he he' w hw c ζ hζ GF
  have hγ₀ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hσcmp := (hdiff γ M hM).2 (hγ.trans (min_le_left _ _))
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hε1 : ε₂ ≤ 1 := hε.2.trans hεs.2
  have hWV : W ⊆ V := TwoLevel.chainA_cube_subset x (by lia)
  have hN : 0 ≤ cubeOscillation V (l + 2 + b) w.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  set N := cubeOscillation V (l + 2 + b) w.toFun with hNdef
  have hDV := volumeAverage_energy_nonneg M.nu_pos.le V w.grad
  have hDW := volumeAverage_energy_nonneg M.nu_pos.le W w.grad
  -- Step 1
  have hosc : sigmaBar M (l + 2) * N ^ 2 ≤
      2 * C₁ * volumeAverage V (fun y ↦ M.nu * vecNormSq (w.grad y)) := by
    have h := (H₂ M ω x (l + 2 + b) 0
      ((he _ (Finset.mem_Icc.2 ⟨by lia, le_rfl⟩)).trans hε1) w hw).1
    have hr : 1 / 2 * sigmaBar M (l + 2) ≤ sigmaBar M (l + 2 + b) :=
      (hσcmp (l + 2) (l + 2 + b) (by lia)).1
    have h' := mul_le_mul_of_nonneg_right hr (sq_nonneg N)
    change sigmaBar M (l + 2 + b) * N ^ 2 ≤ C₁ * _ at h
    linarith only [h, h']
  obtain ⟨hslope, hexc⟩ := H₁ M ω x (l + 2) b (by lia) ε₂ hε hsmall he w hw c ζ hζ
  -- Step 2
  let u : H1Function W := w.restrict (cube_isDomain x (l + 2)).1 hWV
  have hu : IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun W u 0 :=
    Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
      (cube_isDomain x (l + 2)).1 hWV hw
  obtain ⟨F, hF, hFg, hosF⟩ := H₃ M ω x (l + 2) (he'.trans hε1) ζ
  have hosF := hosF w.toFun u.memL2 c hζ
  have hmE : cubeOscillation W (l + 2) (fun y ↦ w.toFun y - F.toFun y) ≤
      affineExcessScaled (l + 2) W w.toFun + C₃ * ε₂ * vecNorm ζ :=
    hosF.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he' hC₃.le) (vecNorm_nonneg _)))
  have hζN : vecNorm ζ ≤ 2 * Cch * N := by
    have h := hslope (l + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)
    have h' : 0 ≤ cubeOscillation (cube x (l + 2)) (l + 2) w.toFun :=
      mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    linarith only [h, h']
  -- Step 3
  have hen := H₄ M ω γ x l (by lia)
    ((he _ (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)).trans hε1) (he'.trans hε1) u F hu hF
  have hgrad : volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (w.grad y - GF y)) =
      volumeAverage (cube x l) fun y ↦ M.nu * vecNormSq (u.grad y - F.grad y) := by
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (TwoLevel.chainA_cube_subset x (by lia : l ≤ l + 2)) hFg] with y hy
    rw [hy]
    rfl
  have hR : ((sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
      upperShellSize γ x l ω) ^ 2 ≤ P * γ * upperShellSize γ x l ω ^ 2 := by
    have h := (hσcmp (l + 2) (l + 2) le_rfl).2.2
    have h' := pow_le_pow_left₀ (by have := hσ (l + 2); positivity) h 2
    rw [mul_pow _ (Real.sqrt γ), Real.sq_sqrt hγ₀.le] at h'
    rw [mul_pow _ (upperShellSize γ x l ω)]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  have hpow : ((3 : ℝ) ^ (-((b : ℝ) / 4))) ^ 2 = (3 : ℝ) ^ (-((b : ℝ) / 2)) := by
    rw [← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  have hlast := remainder_arith (Dw := volumeAverage W fun y ↦ M.nu * vecNormSq (w.grad y))
    hC₃.le hC₄.le (by positivity : 0 ≤ 2 * Cch) hN
    (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)) (by positivity) hε.1.le (hσ (l + 2)).le
    hDW hosc hexc hζN hmE hR
  rw [hpow] at hlast
  refine ⟨hosc.trans (mul_le_mul_of_nonneg_right (by linarith only [hCcmp, hCch, hCC, hQ, hCP]) hDV),
    fun r hr ↦ (hslope r hr).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hCcmp, hC₁, hCC, hQ, hCP]) hN),
    hexc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hCcmp, hC₁, hCch, hQ, hCP]) (by have := hε.1; positivity)) hN), ?_⟩
  rw [hgrad]
  refine (hen.trans hlast).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show Q ≤ Ccmp by linarith only [hCcmp, hC₁, hCch, hCC, hCP]) (by positivity)) hDV
  · refine mul_le_mul_of_nonneg_right ?_ hDW
    have h : C₄ * P * (γ * upperShellSize γ x l ω ^ 2) ≤ Ccmp * (γ * upperShellSize γ x l ω ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hCcmp, hC₁, hCch, hCC, hQ]) (by positivity)
    linarith only [h]

end ScalarMultifractal.Dimension.Local
