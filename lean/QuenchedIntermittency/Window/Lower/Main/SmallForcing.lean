module

public import QuenchedIntermittency.Window.Lower.Main.Events
public import QuenchedIntermittency.Window.Lower.Main.Forcing

/-! # Smallness of the local forcing on the good event -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Window

/-- If the shell sum and the regularity count of the window are small, the centered band forcing has size
at most `ε/Cδ`, once the intensity is small uniformly in the window, provided the oscillation on the
parent cube has a fixed bound. This is the forcing estimate of `04-window.tex:79`. -/
theorem qiwinlowB_small_forcing_of_count {d : ℕ} [NeZero d] {cstar ε₀ δcnt CX ε Cδ A : ℝ}
    (hcstar : 0 < cstar) (hCX : 1 ≤ CX) (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX)
    (hε : 0 < ε) (hCδ : 0 < Cδ) (hA : 0 < A) :
    ∃ γ₀ H : ℝ, 0 < γ₀ ∧ 8 ≤ H ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
    ∀ {h : ℕ}, H ≤ (h : ℝ) →
    ∀ (V : Window d) (l : ℤ), V.scale ≤ l → ∀ (ω : ℤ → ShellField d),
    windowShellSum γ l V ω ≤ γ ^ (-3 / 8 : ℝ) →
    windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ V l ω ≤ ENNReal.ofReal (|Real.log γ| / (16 * CX)) →
    let U := rotCube (V.rot : Mat d) V.centre (V.scale + 1)
    ∀ u : H1Function U, IsDivFormWeakSolutionOn (coeffField M.nu l ω) U u 0 →
    cubeOscillation U (V.scale + 1) u.toFun ≤ A →
    sizeDelta (sigmaBar M) V.scale V.carrier
      (fun y ↦ (u y - volumeAverage V.carrier u) • bandForcing ω l V.scale y) ≤
      ENNReal.ofReal (ε / Cδ) := by
  obtain ⟨δ, hδ, H, C, hH, hC, hforce⟩ := qiwinlowB_comparison_forcing hcstar hCX hTriple
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let a := (ε / Cδ) / (2 * C * A)
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨min δ (a ^ (16 : ℕ)), H, lt_min hδ.1 (pow_pos ha _), hH, ?_⟩
  intro γ M hM hγ hsmall h hh V l hl ω hshell hX U u hu hosc
  have hγ1 : γ ≤ 1 := (hsmall.trans (min_le_left _ _)).trans (hδ.2.trans (by norm_num))
  let X := windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ V l ω
  change X ≤ _ at hX
  have hXfin : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX
  have hXlog := ENNReal.toReal_le_of_le_ofReal (by positivity) hX
  have hCXpos : 0 < CX := zero_lt_one.trans_le hCX
  have hexp : Real.exp (CX * X.toReal) ≤ γ ^ (-1 / 16 : ℝ) := by
    rw [Real.rpow_def_of_pos hγ, Real.exp_le_exp]
    rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ1)] at hXlog
    calc
      _ ≤ CX * (-Real.log γ / (16 * CX)) := mul_le_mul_of_nonneg_left hXlog hCXpos.le
      _ = Real.log γ * (-1 / 16) := by field_simp
  have hcount : rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h ∅ V l ω ≤
      ENNReal.ofReal (γ ^ (-1 / 16 : ℝ)) := by
    change countExponential CX X ≤ _
    rw [countExponential, ite_eq_right hXfin]
    exact ENNReal.ofReal_le_ofReal hexp
  have hsum : windowShellSum γ l V ω + 1 ≤ 2 * γ ^ (-3 / 8 : ℝ) := by
    have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (by norm_num : (-3 / 8 : ℝ) ≤ 0)
    linarith only [hpow, hshell]
  refine (hforce M hM (hsmall.trans (min_le_left _ _)) hh V l hl ω u hu).trans ?_
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by positivity)))
    (mul_le_mul' hcount (ENNReal.ofReal_le_ofReal hosc))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp : γ ^ (1 / 16 : ℝ) ≤ a := by
    refine (Real.rpow_le_rpow hγ.le (hsmall.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  calc
    _ = 2 * C * A * γ ^ (1 / 16 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have he : γ ^ (1 / 2 : ℝ) * γ ^ (-3 / 8 : ℝ) * γ ^ (-1 / 16 : ℝ) =
          γ ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_add hγ, ← Real.rpow_add hγ]
        norm_num
      rw [← he]
      ring
    _ ≤ 2 * C * A * a := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by dsimp only [a]; field_simp

/-- On the good event, the centered band forcing has size at most `ε/Cδ`, once
the intensity is small uniformly in the window, provided the oscillation on the
parent cube has a fixed bound. This is the forcing estimate of `04-window.tex:79`. -/
theorem qiwinlowB_small_forcing {d : ℕ} [NeZero d] {cstar ε₀ δcnt CX ε Cδ A : ℝ}
    (hcstar : 0 < cstar) (hCX : 1 ≤ CX) (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX)
    (hε : 0 < ε) (hCδ : 0 < Cδ) (hA : 0 < A) :
    ∃ γ₀ H : ℝ, 0 < γ₀ ∧ 8 ≤ H ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
    ∀ {h : ℕ}, H ≤ (h : ℝ) →
    ∀ (V : Window d) (l : ℤ), V.scale ≤ l → ∀ (ω : ℤ → ShellField d),
    ω ∈ qiwinlowB_localGood M γ ε ε₀ δcnt CX h l V →
    let U := rotCube (V.rot : Mat d) V.centre (V.scale + 1)
    ∀ u : H1Function U, IsDivFormWeakSolutionOn (coeffField M.nu l ω) U u 0 →
    cubeOscillation U (V.scale + 1) u.toFun ≤ A →
    sizeDelta (sigmaBar M) V.scale V.carrier
      (fun y ↦ (u y - volumeAverage V.carrier u) • bandForcing ω l V.scale y) ≤
      ENNReal.ofReal (ε / Cδ) := by
  obtain ⟨γ₀, H, hγ₀, hH, hforce⟩ := qiwinlowB_small_forcing_of_count hcstar hCX hTriple hε hCδ hA
  exact ⟨γ₀, H, hγ₀, hH, fun M hM hγ hsmall _ hh V l hl ω hgood ↦
    hforce M hM hγ hsmall hh V l hl ω hgood.2.2.1 hgood.2.2.2⟩

end QuenchedIntermittency.Window
