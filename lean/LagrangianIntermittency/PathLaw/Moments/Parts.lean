module

public import LagrangianIntermittency.PathLaw.Moments.Main
import LagrangianIntermittency.PathLaw.Moments.Compare
import AnomalousScaling.Model.Core.Facts

/-! # Lemma 14.1(a): the three observables separately

`sections/11-law.tex:32-47`, `13-tree.tex:79-83`. From `lllaw1_moments` (at order `q ≥ 2`; for the
`L²`-boundedness of `|𝖬̃_s|^p`, `(sup |𝖬̃|)^p`, `Ã^{p/2}` take `q = 2p`, `p ≥ 1`) the moments of the increment
`𝖬̃_s` at a fixed time `s ≤ t₀`, of its running maximum, and of the dissipation `Ã_{t₀}` are bounded
separately, eventually and uniformly in the unit vector `ξ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

/-- `τ_n ≥ 0`. -/
theorem lllaw1_diffusiveTime_nonneg {d : ℕ} (M : ABKModel d) (n : ℤ) : 0 ≤ diffusiveTime M n :=
  div_nonneg (zpow_nonneg (by norm_num) _) (Annealed.sigmaBar M n).2.le

/-- Moments of order `q ≥ 2` of `|𝖬̃_s|` for `s ∈ [0, t₀]`, of `sup_{s ≤ t₀} |𝖬̃_s|` and of
`Ã_{t₀}^{1/2}` (`3^{-nq}` times `|𝖬_{sτ_n}|^q`, `(𝖬*_{t₀τ_n})^q`, `A_{t₀τ_n}^{q/2}`) are bounded by one
constant, eventually and uniformly in the unit vector `ξ`. -/
theorem lllaw1_moments_parts (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (t₀ : ℝ) (q : ℝ) (hq : 2 ≤ q) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      (∀ s : ℝ, 0 ≤ s → s ≤ t₀ → lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * q)) * ENNReal.ofReal (|pathIncrement
          (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω)
          (s * diffusiveTime (M N) (n N)).toNNReal w| ^ q)) ≤ ENNReal.ofReal C) ∧
      lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * q)) * pathMaxIncrement (cube 0 (m N))
          (continuousSolution (M N) (m N) ξ ω) (t₀ * diffusiveTime (M N) (n N)).toNNReal w ^ q)
        ≤ ENNReal.ofReal C ∧
      lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * q)) * pathDissipation (cube 0 (m N)) (M N).nu
          (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
            (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0)
          (t₀ * diffusiveTime (M N) (n N)).toNNReal w ^ (q / 2)) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := lllaw1_moments d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim
    t₀ q hq
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN ξ hξ
  refine ⟨fun s hs0 hs ↦ (lllaw1_lagExpect_mono _ hd (hγ N) _ fun ω w ↦ ?_).trans (hN ξ hξ),
    (lllaw1_lagExpect_mono _ hd (hγ N) _ fun ω w ↦ ?_).trans (hN ξ hξ),
    (lllaw1_lagExpect_mono _ hd (hγ N) _ fun ω w ↦ ?_).trans (hN ξ hξ)⟩
  · refine mul_le_mul_right (le_trans ?_ le_self_add) _
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
    refine ENNReal.rpow_le_rpow (le_iSup₂_of_le _ ⟨zero_le, ?_⟩ le_rfl) (by linarith)
    exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hs
      (lllaw1_diffusiveTime_nonneg _ _))
  · exact mul_le_mul_right le_self_add _
  · exact mul_le_mul_right le_add_self _

end LagrangianIntermittency.PathLaw
