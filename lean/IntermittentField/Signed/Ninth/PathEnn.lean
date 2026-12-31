module

public import IntermittentField.Signed.Ninth.Path
import IntermittentField.Inviscid.Limit.Sup
import IntermittentField.Inviscid.Negative.Path.Finite

/-!
# The pathwise Cauchy bound with the oscillation as the random factor

`sections/07-inviscid.tex:291-296`. On the regularity event, for `ν, μ ≤ ν₀` and `n ≤ -2`,
`‖𝟙_{A_*}(F^ν - F^μ)‖_{H^{-s}} ≤ K (3^{(s-a/2)n}(r_ν + r_μ) + 2·3^{-n} ∑_k osc_{ν₀}(e_k))`, in `[0,∞]`, where
`r_ν = K_{a,ν}^{1/2} R_ν` and `osc_{ν₀}` is the oscillation of `ν ↦ u^ν_0[e_k]` over `ν ≤ ν₀`
(`ivcells_dist_le_osc`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `r_ν = K_{a,ν}^{1/2} R_ν` as an extended nonnegative real. -/
@[expose] noncomputable def cnlim_r [NeZero d] (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω)

/-- `∑_k osc_{ν₀}(e_k)`. -/
@[expose] noncomputable def cnlim_osc [NeZero d] (ν₀ : ℝ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ k : Fin d, ivlim_osc 0 (Pi.single k 1 : Vec d) ω ν₀

/-- **The pathwise bound in `[0,∞]`** (07:291-296). -/
theorem cnlim_path_enn [NeZero d] (hd : 2 ≤ d) {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ABKModel d) (_ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
      {ω : ℤ → ShellField d} (_ : ω ∈ ivbridge_regEvent M)
      (_ : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M)
      (_ : ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
      (e : Vec d), vecDot e e = 1 → ∀ (ν μ : {v : ℝ // 0 < v}) (ν₀ : ℝ), ν.1 ≤ ν₀ → μ.1 ≤ ν₀ →
      ivcoarse_K M a ν ω ≠ ⊤ → ivcoarse_K M a μ ω ≠ ⊤ → ∀ {n : ℤ}, n ≤ -2 →
      MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) ≤
        ENNReal.ofReal K * (ENNReal.ofReal (((3 : ℝ) ^ n) ^ (s - a / 2)) *
          (cnlim_r M a ν ω + cnlim_r M a μ ω) + ENNReal.ofReal ((3 : ℝ) ^ n)⁻¹ * (2 * cnlim_osc ν₀ ω)) := by
  obtain ⟨K, hK, hpath⟩ := cnlim_path hd hs hs1 ha
  refine ⟨K, hK, fun M hγ ω hω hT hinv e he ν μ ν₀ hν hμ hKν hKμ n hn ↦ ?_⟩
  by_cases htop : cnlim_osc ν₀ ω = ⊤
  · have h3 : (0 : ℝ) < ((3 : ℝ) ^ n)⁻¹ := by positivity
    rw [htop, ENNReal.mul_top (by norm_num), ENNReal.mul_top (ENNReal.ofReal_pos.2 h3).ne',
      add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  have hfin : ∀ k : Fin d, ivlim_osc 0 (Pi.single k 1 : Vec d) ω ν₀ ≠ ⊤ :=
    fun k ↦ ENNReal.sum_ne_top.1 htop k (Finset.mem_univ k)
  set δ : Fin d → ℝ := fun k ↦ 2 * (ivlim_osc 0 (Pi.single k 1 : Vec d) ω ν₀).toReal with hδ
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ by positivity
  have hδ' : ∀ k, ENNReal.ofReal (δ k) = 2 * ivlim_osc 0 (Pi.single k 1 : Vec d) ω ν₀ := fun k ↦ by
    rw [hδ, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (hfin k)]
    simp
  have hdist : ∀ k, ivcells_dist 0 (Pi.single k 1) ω ν + ivcells_dist 0 (Pi.single k 1) ω μ ≤
      ENNReal.ofReal (δ k) := fun k ↦ by
    rw [hδ', two_mul]
    exact add_le_add ((ivcells_dist_le_osc (hinv 0 _) ν).trans (ivlim_osc_mono 0 _ ω hν))
      ((ivcells_dist_le_osc (hinv 0 _) μ).trans (ivlim_osc_mono 0 _ ω hμ))
  refine (hpath M hγ hω hT hinv e he ν μ hKν hKμ hδ0 hdist hn).trans (le_of_eq ?_)
  have hX : (0 : ℝ) ≤ ((3 : ℝ) ^ n) ^ (s - a / 2) := by positivity
  have hY : (0 : ℝ) ≤ ((3 : ℝ) ^ n)⁻¹ := by positivity
  have hρ ν' := mul_nonneg (Real.sqrt_nonneg (ivcoarse_K M a ν' ω).toReal)
    (zero_le_one.trans (ivpre_one_le_R M ν' ω))
  have hsum : ENNReal.ofReal (∑ k, δ k) = 2 * cnlim_osc ν₀ ω := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hδ0 k, cnlim_osc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hδ' k
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_add (mul_nonneg hX (add_nonneg (hρ ν) (hρ μ)))
    (mul_nonneg hY (Finset.sum_nonneg fun k _ ↦ hδ0 k)), ENNReal.ofReal_mul hX,
    ENNReal.ofReal_add (hρ ν) (hρ μ), ENNReal.ofReal_mul hY, hsum]
  rfl

end IntermittentField
