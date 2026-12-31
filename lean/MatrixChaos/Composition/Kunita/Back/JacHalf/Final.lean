module

public import MatrixChaos.Composition.Kunita.Back.Jac.Final
import MatrixChaos.Composition.Kunita.Back.JacHalf.Scale
import MatrixChaos.Common.Ito.Unique.Two
import MatrixChaos.Composition.Kunita.Forward.Strat

/-! # The backward Jacobian sums along `Y` converge, `θ = 1/2`

Clause (B) of Proposition 3.3(ii) at `θ = 1/2`: the entry `(i, j)` of `fieldStochSumMul (1/2)` along
`(E_{u,t}(x), Y_{u,t}(x))` differs from that of `fieldStochSumMul 1` by a term whose `L¹` norm is bounded at
scale `δ = (t - s)/2ⁿ` by `A (√δ + √(R(δ + η²)) + √(R'(δ + η²)) + √(E √δ))`
(`compFlow_exists_back_jac_scale_le`), with `η` a modulus of continuity of `√g` at scale `δ`; so the
difference tends to `0` and the `θ = 1` clause (`compFlow_tendstoInMeasure_back_jac_fieldStochSum`) gives the
limit `E_{s,t}(x) - 1` (`sections/01-statements.tex:243-245`).
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Clause (B) of Proposition 3.3(ii), `θ = 1/2`.** The backward Jacobian sums along `(E, Y)` converge to
`E_{s,t}(x) - 1` entrywise (`sections/01-statements.tex:243-245`). -/
theorem compFlow_tendstoInMeasure_back_jac_fieldStochSum_half (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g)
    (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    TendstoInMeasure P (fun n ω => fieldStochSumMul (1 / 2) (fun u => Real.sqrt (g u))
      (fun u ω => compE φ u t ω x) (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j) atTop
      (fun ω => (compE φ s t ω x - 1) i j) := by
  have hθ1 := compFlow_tendstoInMeasure_back_jac_fieldStochSum hd hQ hW hg hφ hst x i j
  have hκ : Continuous fun u => Real.sqrt (g u) := Real.continuous_sqrt.comp hg
  obtain ⟨A, R, R', E, hA, hR, hR', hE, hscale⟩ := compFlow_exists_back_jac_scale_le hd hQ hW hg hφ
    hst x i j
  set L : ℝ := ((t - s : ℝ≥0) : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  set δ : ℕ → ℝ := fun n => L / ((2 ^ n : ℕ) : ℝ) with hδ
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul L
    simpa [hδ, div_eq_mul_inv, inv_pow] using this
  obtain ⟨η, hη0, hηlim, hηosc⟩ := exists_modulus_seq (f := fun u => Real.sqrt (g u)) hκ t hδ0 hδlim
  have h1 : Tendsto (fun n => Real.sqrt (δ n)) atTop (𝓝 0) := by simpa using hδlim.sqrt
  have h2 : Tendsto (fun n => Real.sqrt (R * (δ n + η n ^ 2))) atTop (𝓝 0) := by
    simpa using ((hδlim.add (hηlim.pow 2)).const_mul R).sqrt
  have h3 : Tendsto (fun n => Real.sqrt (R' * (δ n + η n ^ 2))) atTop (𝓝 0) := by
    simpa using ((hδlim.add (hηlim.pow 2)).const_mul R').sqrt
  have h4 : Tendsto (fun n => Real.sqrt (E * Real.sqrt (δ n))) atTop (𝓝 0) := by
    simpa using (h1.const_mul E).sqrt
  have hD : TendstoInMeasure P (fun n ω => fieldStochSumMul 1 (fun u => Real.sqrt (g u))
      (fun u ω => compE φ u t ω x) (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j - fieldStochSumMul (1 / 2)
      (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
      (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n => ENNReal.ofReal (A * (Real.sqrt (δ n) + Real.sqrt (R * (δ n + η n ^ 2)) +
        Real.sqrt (R' * (δ n + η n ^ 2)) + Real.sqrt (E * Real.sqrt (δ n))))) ?_
      (.of_forall fun n => zero_le) ?_
    · have := ENNReal.tendsto_ofReal ((((h1.add h2).add h3).add h4).const_mul A)
      simpa using this
    · filter_upwards [hδlim.eventually_le_const one_pos] with n hn
      obtain ⟨hmeas, hb⟩ := hscale (N := 2 ^ n) (by positivity)
      rw [eLpNorm_one_eq_lintegral_enorm]
      · simp only [Pi.sub_apply, sub_zero]
        exact hb (η := η n) (fun a ha b hb' hab => hηosc n a ha b hb' hab) hn
      · exact (hmeas.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have := tendstoInMeasure_sub hθ1 hD
  simpa using this

end MatrixChaos
