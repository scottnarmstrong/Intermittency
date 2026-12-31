module

public import IntermittentField.Genealogy.Descent.OneBlock
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Genealogy.Descent.Stat

/-! # Lemma 9.1(2): several blocks (`06:29`)

For `s = s' + N h` and `s' ≥ n + 2 + (j₁ - 1) h`: `E ⨍_Q |𝔹_{□_s,Q} - 𝔹_{W_{s'}(Q),Q}|² ≤ C N² γ h`. The difference telescopes
over `s_j = s' + j h`; each step is the one-block bound (stationarity moves it to the cell `□_{s_j - 2}`), and
`|Σ_{j ≤ N} x_j|² ≤ N Σ |x_j|²`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `|f N - f 0|_F² ≤ N Σ_{j<N} |f (j+1) - f j|_F²`. -/
theorem gndesc_matInner_telescope (f : ℕ → Mat d) (N : ℕ) :
    matInner (f N - f 0) (f N - f 0) ≤
      N * ∑ j ∈ Finset.range N, matInner (f (j + 1) - f j) (f (j + 1) - f j) := by
  have key : ∀ a b : Fin d, (f N - f 0) a b * (f N - f 0) a b ≤
      N * ∑ j ∈ Finset.range N, (f (j + 1) - f j) a b * (f (j + 1) - f j) a b := fun a b ↦ by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun j ↦ f (j + 1) a b - f j a b)
    rw [Finset.sum_range_sub (fun j ↦ f j a b) N] at this
    simpa [sq, Matrix.sub_apply] using this
  simp only [FirstOrder.dec_matInner_eq]
  calc _ ≤ ∑ a, ∑ b, (N : ℝ) * ∑ j ∈ Finset.range N, (f (j + 1) - f j) a b * (f (j + 1) - f j) a b :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ key a b
    _ = _ := by
        simp only [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- **Lemma 9.1(2)** (`e.gen.descent`): `s = s' + N h`, `s' ≥ n + 2 + (j₁ - 1) h`. -/
theorem gndesc_descent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Hstar * (1 + R) ≤ blockLength κ γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (n s s' : ℤ) (N : ℕ), molecularRatio M.nu γ cstar (n + 2) ≤ R →
    s = s' + N * blockLength κ γ → n + 2 + ((j₁ : ℤ) - 1) * blockLength κ γ ≤ s' →
    height M.nu γ cstar s n ≤ T →
      haveI := neZero_of_model M
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)
          (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * N ^ 2 * (γ * blockLength κ γ)) := by
  obtain ⟨Hs, hHs, J₁, H1⟩ := gndesc_oneBlock d hd cstar hcstar κ hκ T
  refine ⟨Hs, hHs, J₁, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H2⟩ := H1 J j₀ j₁ hJ₁ hJ hj₀ hj₁
  refine ⟨C, γ₀, hγ₀, fun R hR γ hγ hγ0 hh M hM hRot n s s' N hϱ hs hs' hT ↦ ?_⟩
  have := neZero_of_model M
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by nlinarith
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast hh1
  have hj1 : (1 : ℤ) ≤ j₁ := by omega
  subst hs
  set h := blockLength κ γ with hhd
  have hS : (cellIndex d n (s' + N * h - 2)).Finite := finite_cellIndex d n _
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d, ∀ j y ω, Y j y ω =
      cubeMatrix M.nu_pos (s' + j * h) (descentCentre n (s' + j * h) y) (cube (latticePt n y) n) ω :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hh0 : (0 : ℤ) ≤ h := by omega
  have hNh : 0 ≤ (N : ℤ) * h := mul_nonneg (Nat.cast_nonneg N) hh0
  have hn2 : n + 2 ≤ s' := by
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (j₁ : ℤ) - 1) hh0]
  have hmeasY : ∀ j, j ≤ N → ∀ y : cellIndex d n (s' + N * h - 2),
      AEMeasurable (Y j y) M.P.toMeasure := fun j hj y ↦ by
    have h1 : (j : ℤ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh0
    have h2 : 0 ≤ (j : ℤ) * h := mul_nonneg (Nat.cast_nonneg j) hh0
    have e : Y j y = cubeMatrix M.nu_pos (s' + j * h) (descentCentre n (s' + j * h) y)
        (cube (latticePt n y) n) := funext (hY j y)
    rw [e]
    exact gndesc_aemeasurable_cubeMatrix M _ _ (cube_isDomain _ _).1.measurableSet
      (gndesc_cube_subset_descentCentre (by omega) (by omega) y.2)
  have hG : Measurable fun p : Mat d × Mat d ↦ matInner (p.1 - p.2) (p.1 - p.2) :=
    by simp only [FirstOrder.dec_matInner_eq, Matrix.sub_apply]; fun_prop
  -- the `j`-th step, moved to the cell `□_{s_{j+1}-2}` by stationarity and bounded by the one-block estimate
  have hstep : ∀ j, j < N → ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s' + N * h - 2)) fun y ↦
      matInner (Y (j + 1) y ω - Y j y ω) (Y (j + 1) y ω - Y j y ω)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * γ * h) := fun j hj ↦ by
    have h1 : ((j + 1 : ℕ) : ℤ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh0
    have h2 : 0 ≤ (j : ℤ) * h := mul_nonneg (Nat.cast_nonneg j) hh0
    have e2 : ((j + 1 : ℕ) : ℤ) * h = j * h + h := by push_cast; ring
    have e1 : s' + ((j + 1 : ℕ) : ℤ) * h - h = s' + j * h := by omega
    have hb := H2 R hR γ hγ hγ0 hh M hM hRot n (s' + ((j + 1 : ℕ) : ℤ) * h) hϱ (by
        rw [← hhd]
        have : 0 ≤ ((j₁ : ℤ) - 1) * h := mul_nonneg (by omega) hh0
        have : ((j₁ : ℤ) - 1) * h = j₁ * h - h := by ring
        omega)
      ((gndesc_height_mono hγ hcstar.1 (by omega) (by omega)).trans hT)
    rw [e1] at hb
    refine le_trans (le_of_eq ?_) hb
    have := gndesc_lintegral_cellAvg_descent d hd cstar γ hcstar M hM hRot (n := n)
      (a := s' + ((j + 1 : ℕ) : ℤ) * h) (b := s' + j * h) (l := s' + N * h - 2) (by omega)
      (by omega) (by omega) (by omega) hG fun _ ↦ gndesc_matInner_self_nonneg _
    refine (lintegral_congr fun ω ↦ ?_).trans (this.trans (lintegral_congr fun ω ↦ ?_))
    · simp only [hY]
    · congr 2
      funext y
      rw [gndesc_descentCentre_zero (by omega) y.2]
  have hnn : ∀ (j : ℕ) ω, 0 ≤ cellAvg (cellIndex d n (s' + N * h - 2)) fun y ↦
      matInner (Y (j + 1) y ω - Y j y ω) (Y (j + 1) y ω - Y j y ω) := fun j ω ↦
    div_nonneg (finsum_nonneg fun y ↦ gndesc_matInner_self_nonneg _) (Nat.cast_nonneg _)
  have haem : ∀ j, j < N → AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg
      (cellIndex d n (s' + N * h - 2)) fun y ↦ matInner (Y (j + 1) y ω - Y j y ω)
        (Y (j + 1) y ω - Y j y ω))) M.P.toMeasure := fun j hj ↦
    (gndesc_aemeasurable_cellAvg hS fun y ↦ gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_add_sub (hmeasY (j + 1) hj y) (hmeasY j hj.le y)).2).ennreal_ofReal
  have hF : ∀ ω, cellAvg (cellIndex d n (s' + N * h - 2)) (fun y ↦
      matInner (cubeMatrix M.nu_pos (s' + N * h) 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos (s' + N * h) 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)) ≤
      N * ∑ j ∈ Finset.range N, cellAvg (cellIndex d n (s' + N * h - 2)) fun y ↦
        matInner (Y (j + 1) y ω - Y j y ω) (Y (j + 1) y ω - Y j y ω) := fun ω ↦ by
    rw [← gndesc_cellAvg_sum hS, ← gndesc_cellAvg_const_mul hS]
    refine gndesc_cellAvg_mono hS fun y ↦ ?_
    have e0 : Y 0 y ω = cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω := by
      rw [hY]; simp
    have eN : Y N y ω = cubeMatrix M.nu_pos (s' + N * h) 0 (cube (latticePt n y) n) ω := by
      rw [hY, gndesc_descentCentre_zero (by omega) y.2]
    rw [← e0, ← eN]
    exact gndesc_matInner_telescope (fun j ↦ Y j y ω) N
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (N * ∑ j ∈ Finset.range N, cellAvg (cellIndex d n (s' + N * h - 2))
          fun y ↦ matInner (Y (j + 1) y ω - Y j y ω) (Y (j + 1) y ω - Y j y ω)) ∂M.P.toMeasure :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hF ω)
    _ = ∫⁻ ω, ENNReal.ofReal N * ∑ j ∈ Finset.range N, ENNReal.ofReal (cellAvg
          (cellIndex d n (s' + N * h - 2)) fun y ↦ matInner (Y (j + 1) y ω - Y j y ω)
            (Y (j + 1) y ω - Y j y ω)) ∂M.P.toMeasure :=
        lintegral_congr fun ω ↦ by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j ω]
    _ = ENNReal.ofReal N * ∑ j ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (cellAvg
          (cellIndex d n (s' + N * h - 2)) fun y ↦ matInner (Y (j + 1) y ω - Y j y ω)
            (Y (j + 1) y ω - Y j y ω)) ∂M.P.toMeasure := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun j hj ↦ haem j (Finset.mem_range.1 hj)]
    _ ≤ ENNReal.ofReal N * ∑ j ∈ Finset.range N, ENNReal.ofReal (C * γ * h) := by
        gcongr with j hj
        exact hstep j (Finset.mem_range.1 hj)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring

end IntermittentField
