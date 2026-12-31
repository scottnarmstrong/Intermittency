module

public import MatrixChaos.Lengths.GramSde.Eq.ProductRule
import MatrixChaos.Frozen.exists_integral_frobNorm_rpow_leftBrownian_le
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Euler.L2.Limit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The product rule as an `L²` limit

`sections/06-pf-brownian.tex:47`: the Riemann sums
`∑ 2β e^{-κ s_j} Y_{s_j}ᵗ (S_{s_{j+1}} - S_{s_j}) Y_{s_j}` over the dyadic grids of `[0, t]`
converge in `L²` to `e^{-κt} Y_tᵗ Y_t - Id`, with `S = (G + Gᵗ)/2` and `κ = β² c(𝖢)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The limit `e^{-κt} Y_tᵗ Y_t - Id` of the product rule has square-integrable entries. -/
theorem gram_memLp_limit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β))
    (t : ℝ≥0) (c : ℝ) (i j : Fin d) :
    MemLp (fun ω => (c • ((Y t ω)ᵀ * Y t ω) - 1) i j) 2 P := by
  obtain ⟨M, hM⟩ := exists_integral_frobNorm_rpow_leftBrownian_le hd hS hΩ hne hG β 4 t
  obtain ⟨h1, -⟩ := hM t le_rfl
  simp only [Real.rpow_ofNat] at h1
  have he : (fun ω => frobNorm (Y t ω) ^ 4) =ᵐ[P] fun ω => frobNorm (leftBrownian hG β t ω) ^ 4 :=
    (hY.2.2 t).mono fun ω (hω : Y t ω = leftBrownian hG β t ω) => by simp only [hω]
  have hI : Integrable (fun ω => frobNorm (Y t ω) ^ 4) P := h1.congr he.symm
  have hYm : Measurable (Y t) :=
    (gram_adapted_version hG β hY t).mono ((augmentedFiltration P G hG.measurable).le t) le_rfl
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hm : Measurable (fun ω => c • ((Y t ω)ᵀ * Y t ω) - 1) :=
    ((gram_measurable_mul (htr.comp hYm) hYm).const_smul c).sub measurable_const
  refine gram_memLp_entries hm ?_ i j
  have hdom : Integrable (fun ω => 2 * c ^ 2 * frobNorm (Y t ω) ^ 4 + 2 * (d : ℝ)) P :=
    (hI.const_mul _).add (integrable_const _)
  refine hdom.mono' (gram_measurable_frobNorm.comp hm |>.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hb : frobNorm (c • ((Y t ω)ᵀ * Y t ω) - 1) ≤ |c| * frobNorm (Y t ω) ^ 2 + Real.sqrt d := by
    have h1 : c • ((Y t ω)ᵀ * Y t ω) - 1 = c • ((Y t ω)ᵀ * Y t ω) + (-1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [neg_smul, one_smul]
      exact sub_eq_add_neg _ _
    rw [h1]
    refine (frobNorm_add_le _ _).trans ?_
    rw [frobNorm_smul_eq, frobNorm_smul_eq, frobNorm_one_eq, abs_neg, abs_one, one_mul]
    gcongr
    refine (frobNorm_mul_le _ _).trans ?_
    rw [gram_frobNorm_transpose, sq]
  have hd0 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hn := frobNorm_nonneg (c • ((Y t ω)ᵀ * Y t ω) - 1)
  calc frobNorm (c • ((Y t ω)ᵀ * Y t ω) - 1) ^ 2
      ≤ (|c| * frobNorm (Y t ω) ^ 2 + Real.sqrt d) ^ 2 := pow_le_pow_left₀ hn hb 2
    _ ≤ 2 * (|c| * frobNorm (Y t ω) ^ 2) ^ 2 + 2 * Real.sqrt d ^ 2 := by
        nlinarith [sq_nonneg (|c| * frobNorm (Y t ω) ^ 2 - Real.sqrt d)]
    _ = _ := by rw [hd0, mul_pow, sq_abs]; ring

/-- **The product rule for the Gram matrix**, as an `L²` limit of Riemann sums over the dyadic
grids of `[0, t]`. -/
theorem gram_productRule (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β))
    (t : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => fun ω => stochSum 0 (gramSym G)
        (fun u ω => (2 * β * Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u))) • (Y u ω)ᵀ) Y 0 t (2 ^ n) ω)
      atTop (fun ω => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω) - 1) := by
  refine ⟨gram_memLp_limit hd hS hΩ hne hG β hY t _, fun i j => ?_⟩
  obtain ⟨C, hC, HC⟩ := gram_productRule_energy hd hS hΩ hne hG β hY t
  have hsmall : ∀ n : ℕ, MemLp (fun ω => (stochSum 0 (gramSym G)
        (fun u ω => (2 * β * Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u))) • (Y u ω)ᵀ) Y 0 t (2 ^ n) ω -
          (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω) - 1)) i j) 2 P ∧
      lpNorm (fun ω => (stochSum 0 (gramSym G)
        (fun u ω => (2 * β * Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u))) • (Y u ω)ᵀ) Y 0 t (2 ^ n) ω -
          (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω) - 1)) i j) 2 P ≤
        Real.sqrt (C / (2 ^ n : ℕ)) := fun n => by
    obtain ⟨hm, he⟩ := HC t le_rfl (2 ^ n) (by positivity)
    refine ⟨hm i j, ?_⟩
    rw [lpNorm_two_eq_sqrt_integral_sq (hm i j)]
    exact Real.sqrt_le_sqrt ((entry_sq_le_energy hm i j).trans he)
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (C / (2 ^ n : ℕ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => C / ((2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul C
      simpa [div_eq_mul_inv, inv_pow] using this
    simpa using (h0.sqrt)
  have hnorm := tendsto_eLpNorm_two_zero (Eventually.of_forall fun n => (hsmall n).1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => lpNorm_nonneg) (Eventually.of_forall fun n => (hsmall n).2))
  simpa only [Matrix.sub_apply] using hnorm

end MatrixChaos
