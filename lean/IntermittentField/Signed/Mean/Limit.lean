module

public import IntermittentField.Signed.Mean.Pairing
public import IntermittentField.Signed.Conv.Main
public import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
public import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Signed.Pairing.Limit
import IntermittentField.Signed.Pairing.Dense
import AnomalousScaling.Model.Core.Facts

/-!
# The pairing of `𝟙_D J⁰₀` with `𝟙_{A_*} E_{ik}` is `|A_*| 𝔹^{(0,0)}_{A_*}`

`sections/07-inviscid.tex:183-184` (Step 4). For `γ/2 < s < 1/2` and almost every `ω`, the `H^{-s}`–`H^s`
pairing exists (`sgpair_exists`, the dual norm being finite by `sgconv_ae`), and by the continuity of the
pairing in the functional (`sgpair_tendsto`) along `ν_n = 2^{-n} σ₀` it is the limit of
`|A_*| 𝔹^{(0,ν_n)}_{A_*}` (`sgmean_isSobolevPairing_visc`), which is `|A_*| 𝔹^{(0,0)}_{A_*}`
(`tendsto_cubeMatrix_inviscidCellMatrix`, a cell of `□_0`).
-/

public section

open MeasureTheory Homogenization Filter Topology MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

/-- `ν_n = 2^{-n} σ₀ → 0⁺`. -/
private theorem sgmean_tendsto_nu (σ₀ : {v : ℝ // 0 < v}) :
    Tendsto (ivbalNu σ₀) atTop (comap Subtype.val (𝓝[>] 0)) := by
  rw [tendsto_comap_iff]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (ivbalNu σ₀ n).2⟩
  have : Tendsto (fun n : ℕ ↦ σ₀.1 * (1 / 2 : ℝ) ^ n) atTop (𝓝 (σ₀.1 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at this
  refine this.congr fun n ↦ ?_
  simp [Function.comp, ivbalNu, div_eq_mul_inv]

/-- **The pairing with `𝟙_{A_*} E_{ik}`** (07:183-184): almost surely, for `γ/2 < s < 1/2` and all `i, k`,
`⟨𝟙_D J⁰₀, 𝟙_{A_*} E_{ik}⟩_{H^{-s},H^s} = |A_*| (𝔹^{(0,0)}_{A_*})_{ik}`. -/
theorem sgmean_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, γ / 2 < s → s < 1 / 2 →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ i k, IsSobolevPairing s
          (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ))
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
          ((volume (cube (0 : Vec d) (-2))).toReal * inviscidCellMatrix 0 0 (-2) ω i k) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, hconv⟩ := sgconv_ae d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hcell⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ hle M hM hrot s hs hs' ↦ ?_⟩
  obtain ⟨σ, ⟨hσ0, hσ⟩, -⟩ := hsig γ hγ (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM
    hrot 0
  have hlat : latticePt (-2 : ℤ) (0 : Fin d → ℤ) = 0 := funext fun i ↦ by simp [latticePt]
  have hsub : cube (latticePt (-2 : ℤ) (0 : Fin d → ℤ)) (-2) ⊆ cube 0 0 := by
    rw [hlat]; simpa using cube_sub_two_subset (0 : Vec d) 0
  filter_upwards [hconv γ hγ (hle.trans (min_le_left _ _)) M hM hrot ⟨σ, hσ0⟩ hσ,
    (hcell γ hγ (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hrot 0 (-2) 0 hsub).1]
    with ω hω hω'
  intro i k
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨hfin, hlim⟩ := hω s hs
  obtain ⟨c₀, hc₀⟩ := sgpair_exists hs0 (sgrep_isLinearMap ω) hfin (sgmean_entries hs' i k).1
    (sgmean_entries hs' i k).2
  have h1 := sgpair_tendsto hs0 (fun n ↦ sgrep_isLinearMap_visc (ivbalNu ⟨σ, hσ0⟩ n).2 ω)
    (sgrep_isLinearMap ω) hlim (fun n ↦ sgmean_isSobolevPairing_visc hs0 hs' (ivbalNu ⟨σ, hσ0⟩ n).2 ω i k) hc₀
  have h2 : Tendsto (fun n ↦ (volume (cube (0 : Vec d) (-2))).toReal *
      cubeMatrix (ivbalNu ⟨σ, hσ0⟩ n).2 0 0 (cube (0 : Vec d) (-2)) ω i k) atTop
      (𝓝 ((volume (cube (0 : Vec d) (-2))).toReal * inviscidCellMatrix 0 0 (-2) ω i k)) := by
    rw [hlat] at hω'
    exact (((continuous_apply k).tendsto _).comp (((continuous_apply i).tendsto _).comp
      (hω'.comp (sgmean_tendsto_nu ⟨σ, hσ0⟩)))).const_mul _
  rwa [tendsto_nhds_unique h1 h2] at hc₀

end IntermittentField
