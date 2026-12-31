module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import MatrixChaos.Frozen.det_brownianSL
import MatrixChaos.Frozen.wedge_brownianSL_eq_add_martingale
import MatrixChaos.Lengths.Lyap.FrameLimits
import MatrixChaos.Lengths.Lyap.MartingaleLimit

/-! Proof of `MatrixChaos.tendsto_log_singularValues_brownianSL`: Proposition 2.6(iii), (e.bm.lyap): almost surely
`t⁻¹ log s_k(𝐅_t) → a_k - a_{k-1}` for every `k`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

open MatrixChaos.Lengths

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.6(iii), (e.bm.lyap): almost surely, the singular values
`s_1(𝐅_t) ≥ ⋯ ≥ s_d(𝐅_t)` satisfy `t⁻¹ log s_k(𝐅_t) → a_k - a_{k-1}` as `t → ∞`, for every
`1 ≤ k ≤ d` (for every continuous version `Y` of `𝐅`). Mathlib's `singularValues` is
zero-indexed: `s_{k+1} = singularValues k`. -/
theorem tendsto_log_singularValues_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (brownianSL hG)) :
    ∀ᵐ ω ∂P, ∀ k < d,
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (Y t ω)).singularValues k))
        atTop (𝓝 (aK d (k + 1) - aK d k)) :=
  by
    have hw (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (s : Finset (Fin d)) (hs : s.card = k) :
        ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
          Real.log (wedgeNorm fun i => (Y t ω)ᵀ *ᵥ lyapCoordinateFrame s hs i))
          atTop (𝓝 (aK d k)) := by
      obtain ⟨N, hNc, _, hN₂, heq⟩ :=
        wedge_brownianSL_eq_add_martingale hd hG hY hk hkd (lyapCoordinateFrame_orthonormal s hs)
      have hb : 0 ≤ bK d k := by
        unfold bK
        have hdk : (k : ℝ) ≤ d := by exact_mod_cast hkd
        have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from by omega)
        positivity
      filter_upwards [lyapAe_tendsto_inv_mul_of_square_martingale hb hN₂ hNc, heq] with ω hω hEq
      have h := (tendsto_const_nhds (x := aK d k)).add hω
      rw [add_zero] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
      have ht' : (t : ℝ) ≠ 0 := (show 0 < (t : ℝ) from ht).ne'
      rw [hEq, mul_add, mul_left_comm, inv_mul_cancel₀ ht', mul_one]
    have hall : ∀ᵐ ω ∂P, ∀ k, 1 ≤ k → k ≤ d →
        ∀ s : Finset (Fin d), ∀ hs : s.card = k,
          Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
            Real.log (wedgeNorm fun i => (Y t ω)ᵀ *ᵥ lyapCoordinateFrame s hs i))
            atTop (𝓝 (aK d k)) := by
      rw [ae_all_iff]
      intro k
      by_cases hk : 1 ≤ k
      · by_cases hkd : k ≤ d
        · suffices ∀ᵐ ω ∂P, ∀ s : Finset (Fin d), ∀ hs : s.card = k,
              Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
                Real.log (wedgeNorm fun i => (Y t ω)ᵀ *ᵥ lyapCoordinateFrame s hs i))
                atTop (𝓝 (aK d k)) by
            filter_upwards [this] with ω hω _ _
            exact hω
          classical
          refine ae_all_iff.mpr fun s => ?_
          by_cases hs : s.card = k
          · filter_upwards [hw k hk hkd s hs] with ω hω _
            exact hω
          · exact ae_of_all _ fun _ h => False.elim (hs h)
        · exact ae_of_all _ fun _ _ h => False.elim (hkd h)
      · exact ae_of_all _ fun _ h => False.elim (hk h)
    filter_upwards [det_brownianSL hd hG hY, hall] with ω hdet hω
    exact lyapTendsto_singularValues_of_frames (fun t => by rw [hdet t]; exact isUnit_one)
      (aK d) (by simp [aK]) hω

end MatrixChaos.Provider
