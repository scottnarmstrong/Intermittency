module

public import QuenchedIntermittency.Zero.Limits.Core
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Corollaries.Wedge.CellAvg
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Exponents.Existence.Seq
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects

/-!
# Step 2: the lower bound at one order `p` and one level `η` (`06-zero.tex:22-24`)

`qizero_lower_pt`: from the events of Corollary 3.2 at positive viscosity (in the form `hraw`: constants
`c_n^p (η/2)^{p/2} (N+3)^{-C_n γ A_d(p)}` abbreviated by `a N`, level `η/2`), and the convergence
`𝒮_p(0;-N) → 𝒮⁰_p(N)` as `ν ↓ 0` (so `𝒮_p(0;-N) ≥ 2^{-p} 𝒮⁰_p(N)` for small `ν`), `qizero_core₂` gives, almost
surely and for all large `N`, `a_N 2^{-p} 𝒮⁰_p(N) ≤ X⁰_{0,-N}(p;ξ)` whenever `ξ·𝕐_{A_*}ξ > η`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
  Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Zero

noncomputable section

variable {d : ℕ}

/-- `qizero_lower_pt` for averages over finite sets `T N` of cells of `□_0`, with the energy of a triadic
cube `V = 3^l z + □_l ⊆ □_0`. -/
theorem qizero_lower_pt_at (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (T : ℕ → Set (Fin d → ℤ)) (l : ℤ) (z : Fin d → ℤ), cube (latticePt l z) l ⊆ cube 0 0 →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (p η C₁ : ℝ) (a : ℕ → ℝ) (N₀ : ℕ), 2 ≤ p → 0 < η →
      (∀ N, 0 < a N) →
      (∀ N : ℕ, N₀ ≤ N → (T N).Finite ∧ ∀ y ∈ T N, qizeroCell N y ⊆ cube 0 0) →
      (∀ N : ℕ, N₀ ≤ N → ∀ hl : -(N : ℤ) + 2 ≤ 0,
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
              η / 2 ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (latticePt l z) l) ω) ξ) →
              ENNReal.ofReal (a N) * structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0
                (-(N : ℤ)) hl ≤
              ENNReal.ofReal (cellAvg (T N) fun y ↦
                vecNorm (matVecMul (cubeMatrix ν.2 0 0 (qizeroCell N y) ω) ξ) ^ p)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ (h2 : 2 ≤ (N : ℤ)),
        ∀ ξ : Vec d, vecNorm ξ = 1 →
        η < vecDot ξ (matVecMul ((volume (cube (latticePt l z) l)).toReal⁻¹ •
          μ ω (cube (latticePt l z) l)) ξ) →
        ENNReal.ofReal (a N * (2 : ℝ) ^ (-p)) * inviscidStructureFn M e' p (N : ℤ) h2 ≤
          ENNReal.ofReal (cellAvg (T N) fun y ↦
            vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^ p) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := qizero_core₂_at d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := inviscidStructureFn_eq d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    fun γ hγ hle M hM hrot μ hμ T l z hV e' he p η C₁ a N₀ hp hη0 ha hT hraw ↦ ?_⟩
  have hle₁ : γ ≤ γ₁ := hle.trans (min_le_left _ _)
  have hle₂ : γ ≤ γ₂ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp0 : 0 < p := by linarith
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (-p) := Real.rpow_pos_of_pos two_pos _
  -- the threshold
  let c : ℕ → ℝ := fun N ↦ if h : 2 ≤ N then a N * (2 : ℝ) ^ (-p) *
    (inviscidStructureFn M e' p (N : ℤ) (by exact_mod_cast h)).toReal else 0
  have hfin : ∀ (N : ℕ) (h : 2 ≤ (N : ℤ)), inviscidStructureFn M e' p (N : ℤ) h < ⊤ := fun N h ↦ by
    have := (H₃ γ hγ hle₃ M hM hrot e' he p hp 0 (-(N : ℤ)) (by omega)).2
    rwa [exexist_inv_congr M e' p (by omega) (by omega) h] at this
  have hcore := H₁ γ hγ hle₁ M hM hrot μ hμ T l z hV p η C₁ c (max N₀ 2) hp0.le
    (fun N hN ↦ hT N (le_of_max_le_left hN)) ?_
  · filter_upwards [hcore] with ω hω
    filter_upwards [hω] with N hN h2 ξ hξ hη
    have := hN ξ hξ hη
    have hN2' : 2 ≤ N := by exact_mod_cast h2
    simp only [c, hN2', ↓reduceDIte] at this
    rw [← ENNReal.ofReal_toReal (hfin N h2).ne, ← ENNReal.ofReal_mul (mul_pos (ha N) h2p).le]
    exact ENNReal.ofReal_le_ofReal this
  · intro N hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
    have hl : -(N : ℤ) + 2 ≤ 0 := by omega
    have h2 : 2 ≤ (N : ℤ) := by exact_mod_cast hN2
    have hS := H₂ γ hγ hle₂ M hM hrot e' he p hp 0 (-(N : ℤ)) hl
    rw [exexist_inv_congr M e' p (by omega) (by omega) h2] at hS
    set S0 := inviscidStructureFn M e' p (N : ℤ) h2 with hS0
    have hev : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        ENNReal.ofReal ((2 : ℝ) ^ (-p)) * S0 ≤
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N : ℤ)) hl := by
      by_cases h0 : S0 = 0
      · exact Eventually.of_forall fun ν ↦ by simp [h0]
      · refine (hS.eventually_const_lt ?_).mono fun ν hν ↦ hν.le
        calc ENNReal.ofReal ((2 : ℝ) ^ (-p)) * S0 < 1 * S0 :=
              ENNReal.mul_lt_mul_left h0 (hfin N h2).ne (ENNReal.ofReal_lt_one.2
                (Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (z := -p) (by norm_num) (by linarith)))
          _ = S0 := one_mul _
    filter_upwards [hev, hraw N ((le_max_left _ _).trans hN) hl] with ν hν ⟨G, hG1, hG2⟩
    refine ⟨G, hG1, fun ω hω ξ hξ hη ↦ ?_⟩
    have h1 := hG2 ω hω ξ hξ (by linarith)
    have hX : 0 ≤ cellAvg (T N) fun y ↦
        vecNorm (matVecMul (cubeMatrix ν.2 0 0 (qizeroCell N y) ω) ξ) ^ p :=
      IntermittentField.Corollaries.Wedge.wedge_cellAvg_nonneg fun y ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
    simp only [c, hN2, ↓reduceDIte]
    have h3 : ENNReal.ofReal (a N) * (ENNReal.ofReal ((2 : ℝ) ^ (-p)) * S0) ≤
        ENNReal.ofReal (cellAvg (T N) fun y ↦
          vecNorm (matVecMul (cubeMatrix ν.2 0 0 (qizeroCell N y) ω) ξ) ^ p) :=
      le_trans (by gcongr) h1
    rw [← mul_assoc, ← ENNReal.ofReal_mul (ha N).le, hS0, ← ENNReal.ofReal_toReal (hfin N h2).ne,
      ← ENNReal.ofReal_mul (mul_pos (ha N) h2p).le, ENNReal.ofReal_le_ofReal_iff hX] at h3
    exact h3

theorem qizero_lower_pt (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (p η C₁ : ℝ) (a : ℕ → ℝ) (N₀ : ℕ), 2 ≤ p → 0 < η →
      (∀ N, 0 < a N) →
      (∀ N : ℕ, N₀ ≤ N → ∀ hl : -(N : ℤ) + 2 ≤ 0,
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
              η / 2 ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (0 : Vec d) (-2)) ω) ξ) →
              ENNReal.ofReal (a N) * structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0
                (-(N : ℤ)) hl ≤
              ENNReal.ofReal (spatialAvg { M with nu := ν.1, nu_pos := ν.2 } p 0 (-(N : ℤ)) hl ξ ω)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ (h2 : 2 ≤ (N : ℤ)) (hl : -(N : ℤ) + 2 ≤ 0),
        ∀ ξ : Vec d, vecNorm ξ = 1 →
        η < vecDot ξ (matVecMul ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ •
          μ ω (cube (0 : Vec d) (-2))) ξ) →
        ENNReal.ofReal (a N * (2 : ℝ) ^ (-p)) * inviscidStructureFn M e' p (N : ℤ) h2 ≤
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-(N : ℤ)) hl ξ ω) := by
  obtain ⟨γA, hγA, H⟩ := qizero_lower_pt_at d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ e' he p η C₁ a N₀ hp hη0 ha hraw ↦ ?_⟩
  have h := H γ hγ hle M hM hrot μ hμ (fun N ↦ cellIndex d (-(N : ℤ)) (-2)) (-2) 0
  rw [TwoLevel.latticePt_zero] at h
  filter_upwards [h (qizero_ninth_sub d) e' he p η C₁ a (max N₀ 2) hp hη0 ha
    (fun N hN ↦ ⟨finite_cellIndex d _ _, fun y hy ↦ qizero_cell_sub (le_of_max_le_right hN) hy⟩)
    (fun N hN hl ↦ hraw N (le_of_max_le_left hN) hl)] with ω hω
  filter_upwards [hω] with N hN h2 _ ξ hξ hη using hN h2 ξ hξ hη

end

end QuenchedIntermittency.Zero
