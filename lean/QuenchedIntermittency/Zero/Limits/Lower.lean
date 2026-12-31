module

public import QuenchedIntermittency.Zero.Limits.Ninth
public import QuenchedIntermittency.Zero.Limits.Rates
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Model.Core.Facts

/-!
# Step 2 at rational orders (`06-zero.tex:22-24`)

`qizero_ae_liminf_rat`: from Corollary 3.2 for the laws `M_ν` (the viscosity `ν` is the only thing that changes, and
`ϱ_{2-N} = ν² γ / (c_* 3^{2γ(2-N)}) → 0` as `ν ↓ 0`), almost surely, for every rational order `r ∈ [2, p_♭]` and
every unit `ξ` with `ξ·M_γ(A_*)ξ > 0`, the lower logarithmic rate of `X⁰_{0,-N}(r;ξ)` is at least `ξ_r`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
  Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency

namespace QuenchedIntermittency.Zero

noncomputable section

variable {d : ℕ}

/-- `ϱ_m → 0` as `ν ↓ 0`. -/
theorem qizero_tendsto_molecularRatio (γ cstar : ℝ) (m : ℤ) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ molecularRatio ν.1 γ cstar m)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have h : Tendsto (fun v : ℝ ↦ molecularRatio v γ cstar m) (𝓝 0) (𝓝 0) := by
    have := (((continuous_pow 2).mul_const γ).div_const (cstar * (3 : ℝ) ^ (2 * γ * m))).tendsto 0
    simpa [molecularRatio] using this
  exact (h.mono_left nhdsWithin_le_nhds).comp tendsto_comap

theorem qizero_volume_inv_pos (x : Vec d) (l : ℤ) : 0 < (volume (cube x l)).toReal⁻¹ :=
  inv_pos.2 (ENNReal.toReal_pos (volume_cube_pos x l).ne' (volume_cube_lt_top x l).ne)

theorem qizero_ae_liminf_rat (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (cn Cn C₁ hb pf : ℝ) (ξf : ℝ → ℝ), 0 < cn → 0 < hb →
      (∀ p : ℝ, 2 ≤ p → p ≤ pf → IsInviscidExponent M p (ξf p)) →
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ N₀ : ℕ,
        ∀ M' : ABKModel d, IsShellModel M' γ cstar → IsRotationInvariant M' →
        ∀ p : ℝ, 2 ≤ p → p ≤ pf →
        ∀ n : ℤ, molecularRatio M'.nu γ cstar (n + 2) ≤ hb →
        ∀ N : ℕ, N₀ ≤ N → ∀ hl : n + 2 ≤ n + N,
        ∃ G : Set (ℤ → ShellField d),
          M'.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
          ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M' (n + N) (cube 0 (n + N - 2)) ω) ξ) →
            ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
              structureFn M' e' p (n + N) n hl ≤
              ENNReal.ofReal (spatialAvg M' p (n + N) n hl ξ ω)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ r : ℚ, 2 ≤ (r : ℝ) → (r : ℝ) ≤ pf → ∀ ξ : Vec d, vecNorm ξ = 1 →
        0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
        (ξf r : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
          (inviscidSpatialAvg (r : ℝ) 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
          ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := qizero_lower_pt d hd cstar hcstar
  refine ⟨γ₁, hγ₁, fun γ hγ hle M hM hrot μ hμ e' he cn Cn C₁ hb pf ξf hcn hhb hξ hN1 ↦ ?_⟩
  have hev : ∀ (r η : ℚ), ∀ᵐ ω ∂M.P.toMeasure, 2 ≤ (r : ℝ) → (r : ℝ) ≤ pf → 0 < (η : ℝ) → (η : ℝ) ≤ 1 →
      ∀ᶠ N : ℕ in atTop, ∀ (h2 : 2 ≤ (N : ℤ)) (hl : -(N : ℤ) + 2 ≤ 0), ∀ ξ : Vec d, vecNorm ξ = 1 →
        (η : ℝ) < vecDot ξ (matVecMul ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ •
          μ ω (cube (0 : Vec d) (-2))) ξ) →
        ENNReal.ofReal (cn ^ (r : ℝ) * ((η : ℝ) / 2) ^ ((r : ℝ) / 2) *
            ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d r)) * (2 : ℝ) ^ (-(r : ℝ))) *
          inviscidStructureFn M e' r (N : ℤ) h2 ≤
          ENNReal.ofReal (inviscidSpatialAvg (r : ℝ) 0 (-(N : ℤ)) hl ξ ω) := by
    intro r η
    by_cases hh : 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ pf ∧ 0 < (η : ℝ) ∧ (η : ℝ) ≤ 1
    · obtain ⟨hr2, hrp, hη0, hη1⟩ := hh
      obtain ⟨N₀, HN⟩ := hN1 ((η : ℝ) / 2) (by positivity) (by linarith)
      have hpos : ∀ N : ℕ, 0 < cn ^ (r : ℝ) * ((η : ℝ) / 2) ^ ((r : ℝ) / 2) *
          ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d r)) := fun N ↦ by positivity
      have key := H₁ γ hγ hle M hM hrot μ hμ e' he (r : ℝ) (η : ℝ) C₁ _ N₀ hr2 hη0 hpos
        (fun N hN hl ↦ ?_)
      · filter_upwards [key] with ω hω _ _ _ _
        exact hω
      · have hmol := (qizero_tendsto_molecularRatio γ cstar (-(N : ℤ) + 2)).eventually
          (gt_mem_nhds hhb)
        filter_upwards [hmol] with ν hν
        obtain ⟨G, hG1, hG2⟩ := HN { M with nu := ν.1, nu_pos := ν.2 } hM hrot (r : ℝ) hr2 hrp
          (-(N : ℤ)) hν.le N hN (by omega)
        refine ⟨G, hG1, fun ω hω ξ hξ hY ↦ ?_⟩
        have := hG2 ω hω ξ hξ (by simpa using hY)
        simpa using this
    · exact Eventually.of_forall fun ω h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ hh
  filter_upwards [ae_all_iff.2 fun r : ℚ ↦ ae_all_iff.2 fun η : ℚ ↦ hev r η] with ω hω r hr2 hrp ξ hξu hpos
  have hY : 0 < vecDot ξ (matVecMul ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ •
      μ ω (cube (0 : Vec d) (-2))) ξ) := by
    have : vecDot ξ (matVecMul ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ •
        μ ω (cube (0 : Vec d) (-2))) ξ) = (volume (cube (0 : Vec d) (-2))).toReal⁻¹ *
          vecDot ξ (matVecMul (μ ω (cube (0 : Vec d) (-2))) ξ) := by
      simp [matVecMul, vecDot, Matrix.smul_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [this]
    exact mul_pos (qizero_volume_inv_pos _ _) hpos
  obtain ⟨η, hη1, hη2⟩ := exists_rat_btwn (lt_min zero_lt_one hY)
  have hη0 : 0 < (η : ℝ) := hη1
  have hηle : (η : ℝ) ≤ 1 := ((hη2.trans_le (min_le_left _ _)).le)
  have hηY := hη2.trans_le (min_le_right _ _)
  have hlim := qizero_liminf_of_mul (c := cn ^ (r : ℝ) * ((η : ℝ) / 2) ^ ((r : ℝ) / 2) * (2 : ℝ) ^ (-(r : ℝ)))
    (E := Cn * γ * growthExponent d r) (s := 0)
    (x := fun k : ℕ ↦ ENNReal.ofReal (inviscidSpatialAvg (r : ℝ) 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
    (y := fun k : ℕ ↦ inviscidStructureFn M e' (r : ℝ) ((k : ℤ) + 2) (by omega))
    (by positivity) ?_ (hξ r hr2 hrp e' he).liminf_eq.ge
  · simpa using hlim
  · filter_upwards [(tendsto_add_atTop_nat 2).eventually (hω r η hr2 hrp hη0 hηle)] with k hk
    have := hk (by omega) (by omega) ξ hξu hηY
    simp only [Nat.cast_add, Nat.cast_ofNat] at this
    simpa [mul_assoc, mul_left_comm, mul_comm] using this

end

end QuenchedIntermittency.Zero
