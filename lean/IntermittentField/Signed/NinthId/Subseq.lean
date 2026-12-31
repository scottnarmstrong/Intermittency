module

public import IntermittentField.Signed.Ninth.Cont
public import IntermittentField.Signed.Ninth.Defs
import MatrixChaos.Common.Sobolev.Basic.Test
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Identification of `T_{A_*} e`: almost sure convergence along a subsequence

`sections/07-inviscid.tex:297-299`. If `E ‖Lν - T‖^p_{H^{-s}} → 0` (`cnlim_IsLimit`), there are viscosities
`ν_k ↓ 0` with `‖Lν_k - T‖_{H^{-s}} → 0` almost surely (the series `∑ E ‖Lν_k - T‖^p` converges), and then
`⟨Lν_k, Φ⟩ → ⟨T, Φ⟩` for every test `Φ` simultaneously (`‖L Φ‖ ≤ ‖Φ‖_{H^s} ‖L‖_{H^{-s}}`).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- **`T = lim Lν_k` almost surely** (07:297-299): for a limit `T` of `cnlim_IsLimit` (any `s`, any `p > 0`),
there are viscosities `ν_k ↓ 0` such that almost surely, `⟨Lν_k, Φ⟩ → T Φ` for every test `Φ`. -/
theorem cnid_ae_eq [NeZero d] (M : ABKModel d) (e : Vec d) {T : (ℤ → ShellField d) → CnTest d → ℝ}
    {s p : ℝ} (hp : 0 < p) (hT : cnlim_IsLimit M e T s p) :
    ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto (fun k ↦ (ν k).1) atTop (𝓝[>] 0) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ Φ : CnTest d,
        Tendsto (fun k ↦ cnlim_L e (ν k) ω Φ) atTop (𝓝 (T ω Φ)) := by
  obtain ⟨hlin, hmeas, htend⟩ := hT
  set N : {v : ℝ // 0 < v} → (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ν ω ↦ MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - T ω Φ) with hN
  have hNeBot : NeBot (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}) :=
    comap_coe_neBot_of_le_principal (s := Set.Ioi (0 : ℝ)) inf_le_right
  have hex : ∀ k : ℕ, ∃ ν : {v : ℝ // 0 < v}, ∫⁻ ω, N ν ω ^ p ∂M.P.toMeasure < (2⁻¹ : ℝ≥0∞) ^ k ∧
      ν.1 < 1 / ((k : ℝ) + 1) := fun k ↦
    ((htend.eventually (gt_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k))).and
      (tendsto_comap.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))))).exists
  choose ν hν1 hν2 using hex
  refine ⟨ν, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k ↦ (ν k).2.le) (fun k ↦ (hν2 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k ↦ (ν k).2⟩
  · have hmN : ∀ k, AEMeasurable (fun ω ↦ N (ν k) ω ^ p) M.P.toMeasure := fun k ↦
      (hmeas (ν k)).pow_const p
    have hsum : ∫⁻ ω, ∑' k, N (ν k) ω ^ p ∂M.P.toMeasure ≠ ⊤ := by
      rw [lintegral_tsum hmN]
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ?_
        (ENNReal.tsum_le_tsum fun k ↦ (hν1 k).le)
      rw [ENNReal.tsum_geometric]
      simp
    have hae := ae_lt_top' (AEMeasurable.tsum hmN) hsum
    filter_upwards [hae] with ω hω Φ
    have h0 : Tendsto (fun k ↦ N (ν k) ω ^ p) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h1 : Tendsto (fun k ↦ N (ν k) ω) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp h0
      rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p)] at this
      refine this.congr fun k ↦ ?_
      simp only [Function.comp_apply]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have h2 : Tendsto (fun k ↦ ‖cnlim_L e (ν k) ω Φ - T ω Φ‖ₑ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.rpow_ne_top_of_nonneg
          (by norm_num) (MatrixChaos.sobolevNormSq_lt_top s Φ).ne) : _ ∨ _)
          : Tendsto (fun k ↦ (MatrixChaos.sobolevNormSq s Φ) ^ (1 / 2 : ℝ) * N (ν k) ω) atTop (𝓝 0))
        (fun k ↦ zero_le) (fun k ↦ ?_)
      refine MatrixChaos.enorm_le_sobolevNegNorm (L := fun Φ ↦ cnlim_L e (ν k) ω Φ - T ω Φ)
        (fun c Ψ ↦ ?_) Φ
      simp only [(cnlim_isLinearMap_L e (ν k) ω).map_smul, (hlin ω).map_smul, smul_eq_mul]
      ring
    exact tendsto_iff_enorm_sub_tendsto_zero.2 h2

end IntermittentField
