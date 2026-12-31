module

public import IntermittentField.Genealogy.Split.Basic
public import IntermittentField.Genealogy.Descent.Startup
public import IntermittentField.Genealogy.Descent.Descent
public import IntermittentField.Genealogy.Split.Start.Point
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Split.Start.Dens

/-! # Step 4 of Lemma 9.2: the marks at the starting scale (`06:84`)

With `x_i = U₀ + r_i` and `Q_i` the cell of scale `n_i` containing `x_i`: ending marks,
`E |𝔹_{□_{m₀},Q_i} - Id|_F² ≤ C K′ γ h (1 + (m₀ - n_i)/h)²` (Lemma 9.1(3) = `gndesc_start`), and continuing marks,
`E |𝔹_{□_{m₀},Q_i} - 𝔹̃_i|_F² ≤ C K′ N² γ h` for `𝔹̃_i = 𝔹_{W_{s_*}(Q_i),Q_i}` and `m₀ = s_* + N h`
(Lemma 9.1(2) = `gndesc_descent`), transferred from the cell averages to the random cell by the remark at `06:34`
(`gnsplit_lintegral_cell`). The statements carry the quantifiers of `gndesc_start`, `gndesc_descent`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `𝔹̃_i = 𝔹_{W_{s'}(Q_i),Q_i}`, `Q_i` the cell of scale `n i` containing `u + r i`: the cube `W_{s'}(Q_i)` is
`z + □_{s'}` with `z + □_{s'-2}` the cell of scale `s' - 2` containing `Q_i` (`descentCentre`). -/
@[expose] noncomputable def gnsplitBt [NeZero d] (M : ABKModel d) (s' : ℤ) {k : ℕ} (n : Fin k → ℤ)
    (r : Fin k → Vec d) (u : Vec d) (ω : ℤ → ShellField d) : Fin k → Mat d := fun i ↦
  cubeMatrix M.nu_pos s' (descentCentre (n i) s' (cellOf (n i) (u + r i)))
    (cube (latticePt (n i) (cellOf (n i) (u + r i))) (n i)) ω

/-- **Lemma 9.1(3) at the random cell** (`06:84`, ending marks): for the starting point `U₀ ∼ μ` with density at most
`K |□_{s-2}|⁻¹`, `U₀ + r ∈ □_{s-2}` a.s., independent of the shells,
`E |𝔹_{□_s,Q} - Id|_F² ≤ K C (1 + (s - n)/h)² γ h`. -/
theorem gnsplit_ending (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Hstar * (1 + R) ≤ blockLength κ γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (n s : ℤ), n ≤ s - 2 → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    height M.nu γ cstar s n ≤ T → ∀ (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (K : ℝ), 0 ≤ K →
    μ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) • volume.restrict (cube (0 : Vec d) (s - 2)) →
    ∀ r : Vec d, (∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (s - 2)) →
      haveI := neZero_of_model M
      ∫⁻ p, ENNReal.ofReal (matInner
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n (cellOf n (p.1 + r))) n) p.2 - 1)
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n (cellOf n (p.1 + r))) n) p.2 - 1)) ∂μ.prod M.P.toMeasure ≤
        ENNReal.ofReal (K * (C * (1 + ((s - n : ℤ) : ℝ) / blockLength κ γ) ^ 2 * (γ * blockLength κ γ))) := by
  obtain ⟨Hs, hHs, J₁, H⟩ := gndesc_start d hd cstar hcstar κ hκ T
  refine ⟨Hs, hHs, J₁, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := H J j₀ j₁ hJ₁ hJ hj₀ hj₁
  refine ⟨C, γ₀, hγ₀, fun R hR γ hγ hγ0 hh M hM hRot n s hn hϱ hT μ _ K hK hdens r hr ↦ ?_⟩
  have := neZero_of_model M
  have hb := H R hR γ hγ hγ0 hh M hM hRot n s hn hϱ hT
  refine (gnsplit_lintegral_cell hK hn (gnsplit_dens_of_frozen hdens) r hr
    (fun y ω ↦ matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)
      (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω - 1)) (fun y hy ↦ ?_)
    (fun y w ↦ gndesc_matInner_self_nonneg _)).trans ?_
  · have hs : n ≤ s - 2 := hn
    have hy' : cube (latticePt n y) n ⊆ cube 0 s := by
      rw [← gndesc_cellIndex_eq hn] at hy
      exact hy.trans (gndesc_cube_mono (by omega))
    exact gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      ((gndesc_aemeasurable_cubeMatrix M s 0 (cube_isDomain _ _).1.measurableSet hy').sub_const 1)
  · rw [ENNReal.ofReal_mul hK]
    exact mul_le_mul' le_rfl hb

/-- **Lemma 9.1(2) at the random cell** (`06:84`, continuing marks): with `s = s' + N h` and
`s' ≥ n + 2 + (j₁ - 1) h`, `E |𝔹_{□_s,Q} - 𝔹_{W_{s'}(Q),Q}|_F² ≤ K C N² γ h`. -/
theorem gnsplit_continuing (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Hstar * (1 + R) ≤ blockLength κ γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (n s s' : ℤ) (N : ℕ), molecularRatio M.nu γ cstar (n + 2) ≤ R →
    s = s' + N * blockLength κ γ → n + 2 + ((j₁ : ℤ) - 1) * blockLength κ γ ≤ s' →
    height M.nu γ cstar s n ≤ T → ∀ (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (K : ℝ), 0 ≤ K →
    μ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) • volume.restrict (cube (0 : Vec d) (s - 2)) →
    ∀ r : Vec d, (∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (s - 2)) →
      haveI := neZero_of_model M
      ∫⁻ p, ENNReal.ofReal (matInner
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n (cellOf n (p.1 + r))) n) p.2 -
          cubeMatrix M.nu_pos s' (descentCentre n s' (cellOf n (p.1 + r)))
            (cube (latticePt n (cellOf n (p.1 + r))) n) p.2)
        (cubeMatrix M.nu_pos s 0 (cube (latticePt n (cellOf n (p.1 + r))) n) p.2 -
          cubeMatrix M.nu_pos s' (descentCentre n s' (cellOf n (p.1 + r)))
            (cube (latticePt n (cellOf n (p.1 + r))) n) p.2)) ∂μ.prod M.P.toMeasure ≤
        ENNReal.ofReal (K * (C * N ^ 2 * (γ * blockLength κ γ))) := by
  obtain ⟨Hs, hHs, J₁, H⟩ := gndesc_descent d hd cstar hcstar κ hκ T
  refine ⟨Hs, hHs, J₁, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := H J j₀ j₁ hJ₁ hJ hj₀ hj₁
  refine ⟨C, γ₀, hγ₀, fun R hR γ hγ hγ0 hh M hM hRot n s s' N hϱ hs hs' hT μ _ K hK hdens r hr ↦ ?_⟩
  have := neZero_of_model M
  have hb := H R hR γ hγ hγ0 hh M hM hRot n s s' N hϱ hs hs' hT
  have hh1 : (1 : ℤ) ≤ blockLength κ γ := by
    have : (1 : ℝ) ≤ blockLength κ γ := by nlinarith
    exact_mod_cast this
  have hj1 : (1 : ℤ) ≤ j₁ := by omega
  have hNh : 0 ≤ (N : ℤ) * blockLength κ γ := mul_nonneg (Nat.cast_nonneg N) (by omega)
  have hs2 : n + 2 ≤ s' := by
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (j₁ : ℤ) - 1) (by omega : (0 : ℤ) ≤ blockLength κ γ)]
  have hn : n ≤ s - 2 := by omega
  refine (gnsplit_lintegral_cell hK hn (gnsplit_dens_of_frozen hdens) r hr
    (fun y ω ↦ matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)
      (cubeMatrix M.nu_pos s 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos s' (descentCentre n s' y) (cube (latticePt n y) n) ω)) (fun y hy ↦ ?_)
    (fun y w ↦ gndesc_matInner_self_nonneg _)).trans ?_
  · have hy' : cube (latticePt n y) n ⊆ cube 0 s := by
      rw [← gndesc_cellIndex_eq hn] at hy
      exact hy.trans (gndesc_cube_mono (by omega))
    exact gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_add_sub (gndesc_aemeasurable_cubeMatrix M s 0 (cube_isDomain _ _).1.measurableSet hy')
        (gndesc_aemeasurable_cubeMatrix M s' _ (cube_isDomain _ _).1.measurableSet
          (gndesc_cube_subset_descentCentre (by omega) (by omega) hy))).2
  · rw [ENNReal.ofReal_mul hK]
    exact mul_le_mul' le_rfl hb

end IntermittentField
