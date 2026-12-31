module

public import QuenchedIntermittency.Zero.Limits.Open
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import QuenchedIntermittency.Common.Rates.BorelCantelli
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects

/-!
# Steps 2 and 3 for a fixed viscosity bound (`06-zero.tex:22-26`)

`qizero_core₂`, `qizero_core₃`: a bound `P[Θ_ν ∈ O_N] ≤ C (N+3)^{-3}` (resp. `C e^{-N}`) for small `ν`, i.e. the
events of Corollary 3.2 (resp. Lemma 8.1) at positive viscosity, gives by Step 1 (`qizero_open_transfer`) and the
Borel–Cantelli lemma the lower bounds at `ν = 0`, almost surely for all large `N`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
  Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency.Common

namespace QuenchedIntermittency.Zero

noncomputable section

variable {d : ℕ}

/-- `qizero_core₂` for averages over finite sets `T N` of cells of `□_0`, with the energy of a triadic cube
`V = 3^l z + □_l ⊆ □_0`. -/
theorem qizero_core₂_at (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (T : ℕ → Set (Fin d → ℤ)) (l : ℤ) (z : Fin d → ℤ), cube (latticePt l z) l ⊆ cube 0 0 →
      ∀ (p η C₁ : ℝ) (c : ℕ → ℝ) (N₀ : ℕ), 0 ≤ p →
      (∀ N : ℕ, N₀ ≤ N → (T N).Finite ∧ ∀ y ∈ T N, qizeroCell N y ⊆ cube 0 0) →
      (∀ N : ℕ, N₀ ≤ N →
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
              η < vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (latticePt l z) l) ω) ξ) →
              c N ≤ cellAvg (T N) fun y ↦
                vecNorm (matVecMul (cubeMatrix ν.2 0 0 (qizeroCell N y) ω) ξ) ^ p) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ ξ : Vec d, vecNorm ξ = 1 →
        η < vecDot ξ (matVecMul ((volume (cube (latticePt l z) l)).toReal⁻¹ •
          μ ω (cube (latticePt l z) l)) ξ) →
        c N ≤ cellAvg (T N) fun y ↦
          vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^ p := by
  obtain ⟨γ₁, hγ₁, Htr⟩ := qizero_open_transfer_at d hd cstar hcstar
  refine ⟨γ₁, hγ₁, fun γ hγ hle M hM hrot μ hμ T l z hV p η C₁ c N₀ hp hT hG ↦ ?_⟩
  let S (N : ℕ) := qizeroLimAt μ N (T N) (cube (latticePt l z) l) ⁻¹' qizeroO₂At (T N) p η (c N)
  have hbd : ∀ N : ℕ, N₀ ≤ N →
      M.P.toMeasure (S N) ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) := by
    intro N hN
    refine Htr γ hγ hle M hM hrot μ hμ N _ (hT N hN).1 (hT N hN).2 l z hV _
      (qizero_isOpen_O₂_at (hT N hN).1 hp η (c N)) _ ?_
    filter_upwards [hG N hN] with ν ⟨G, hG1, hG2⟩
    refine le_trans (measure_mono ?_) hG1
    intro ω hω
    by_contra hωG
    obtain ⟨ξ, hξ, h1, h2⟩ := hω
    exact absurd h2 (not_lt.2 (hG2 ω (not_not.1 hωG) ξ hξ h1))
  filter_upwards [qicommon_ae_eventually_notMem_poly M.P.toMeasure (S := S) (α := 3) (by norm_num) C₁
    (eventually_atTop.2 ⟨N₀, hbd⟩)] with ω hω
  filter_upwards [hω] with N hN ξ hξ h1
  by_contra hlt
  exact hN ⟨ξ, hξ, h1, not_le.1 hlt⟩

/-- **Step 2**, one order `p` and one level `η`: if `c_N ≤ X^ν_{0,-N}(p;ξ)` on events `G^ν` of probability
`≥ 1 - C₁ (N+3)^{-3}` whenever `ξ·𝕐^ν_{A_*}ξ > η`, then almost surely, for all large `N`,
`c_N ≤ X^0_{0,-N}(p;ξ)` whenever `ξ·𝕐_{A_*}ξ > η`. -/
theorem qizero_core₂ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (p η C₁ : ℝ) (c : ℕ → ℝ) (N₀ : ℕ), 0 ≤ p →
      (∀ N : ℕ, N₀ ≤ N → ∀ hl : -(N : ℤ) + 2 ≤ 0,
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
              η < vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (0 : Vec d) (-2)) ω) ξ) →
              c N ≤ spatialAvg { M with nu := ν.1, nu_pos := ν.2 } p 0 (-(N : ℤ)) hl ξ ω) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ hl : -(N : ℤ) + 2 ≤ 0, ∀ ξ : Vec d, vecNorm ξ = 1 →
        η < vecDot ξ (matVecMul ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ •
          μ ω (cube (0 : Vec d) (-2))) ξ) →
        c N ≤ inviscidSpatialAvg p 0 (-(N : ℤ)) hl ξ ω := by
  obtain ⟨γ₁, hγ₁, H⟩ := qizero_core₂_at d hd cstar hcstar
  refine ⟨γ₁, hγ₁, fun γ hγ hle M hM hrot μ hμ p η C₁ c N₀ hp hG ↦ ?_⟩
  have h := H γ hγ hle M hM hrot μ hμ (fun N ↦ cellIndex d (-(N : ℤ)) (-2)) (-2) 0
  rw [TwoLevel.latticePt_zero] at h
  filter_upwards [h (qizero_ninth_sub d) p η C₁ c (max N₀ 2) hp
    (fun N hN ↦ ⟨finite_cellIndex d _ _, fun y hy ↦ qizero_cell_sub (le_of_max_le_right hN) hy⟩)
    (fun N hN ↦ hG N (le_of_max_le_left hN) (by have := le_of_max_le_right hN; omega))] with ω hω
  filter_upwards [hω] with N hN _ ξ hξ hη using hN ξ hξ hη

/-- **Step 3**: if `c_N |𝔹_Q ξ|² ≤ ξ·𝕐_Q ξ` on events `G^ν` of probability `≥ 1 - C e^{-N}` for all cells `Q` and
unit `ξ`, then almost surely for all large `N` the same holds at `ν = 0`. -/
theorem qizero_core₃ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (C : ℝ) (c : ℕ → ℝ) (N₀ : ℕ),
      (∀ N : ℕ, N₀ ≤ N → ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) ∧
            ∀ ω ∈ G, ∀ y ∈ cellIndex d (-(N : ℤ)) (-2), ∀ ξ : Vec d, vecNorm ξ = 1 →
              c N * vecNorm (matVecMul (cubeMatrix ν.2 0 0
                (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) ξ) ^ 2 ≤
              vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) ξ)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ y ∈ cellIndex d (-(N : ℤ)) (-2),
        ∀ ξ : Vec d, vecNorm ξ = 1 →
          c N * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^ 2 ≤
          vecDot ξ (matVecMul ((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ξ) := by
  obtain ⟨γ₁, hγ₁, Htr⟩ := qizero_open_transfer d hd cstar hcstar
  refine ⟨γ₁, hγ₁, fun γ hγ hle M hM hrot μ hμ C c N₀ hG ↦ ?_⟩
  have hbd : ∀ N : ℕ, max N₀ 2 ≤ N → M.P.toMeasure (qizeroLim μ N ⁻¹' qizeroO₃ d (c N) N) ≤
      ENNReal.ofReal (C * Real.exp (-1 * (N : ℝ))) := by
    intro N hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
    rw [neg_one_mul]
    refine Htr γ hγ hle M hM hrot μ hμ N hN2 _ (qizero_isOpen_O₃ (c N) N) _ ?_
    filter_upwards [hG N ((le_max_left _ _).trans hN)] with ν ⟨G, hG1, hG2⟩
    refine le_trans (measure_mono ?_) hG1
    intro ω hω
    by_contra hωG
    obtain ⟨y, ξ, hξ, h2⟩ := hω
    exact absurd h2 (not_lt.2 (hG2 ω (not_not.1 hωG) y y.2 ξ hξ))
  filter_upwards [qicommon_ae_eventually_notMem_exp M.P.toMeasure
    (S := fun N ↦ qizeroLim μ N ⁻¹' qizeroO₃ d (c N) N) (c := 1) one_pos C
    (eventually_atTop.2 ⟨max N₀ 2, hbd⟩)] with ω hω
  filter_upwards [hω] with N hN y hy ξ hξ
  by_contra hlt
  exact hN ⟨⟨y, hy⟩, ξ, hξ, not_le.1 hlt⟩

end

end QuenchedIntermittency.Zero
