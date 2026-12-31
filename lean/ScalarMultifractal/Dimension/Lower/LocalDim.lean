module

public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Dimension.Cells
import MatrixChaos.Frozen.local_and_global_dimensions
import ScalarMultifractal.Dimension.Lower.Ball
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Dimension.Measures.Matrix

/-! # The lower local dimension of the energy measure of one realization (Theorem 3.1(b),(c))

Source: `sections/05-dimension.tex:46-74`. Bounds for the cell masses of the restrictions of `τ` to compact cubes which
exhaust `D` bound the lower local dimension of `τ` almost everywhere on `D̄`. The measures `μ_tr` and `μ_ξ` are
dominated by `τ`, so they have the local dimensions of `τ` almost everywhere (Lemma 5.2), and Lemma 5.1 bounds the
Hausdorff dimensions. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Lower

variable {d : ℕ}

/-- **Exhaustion.** Let `τ` be a finite measure on `D̄` with null cell faces. If, for every `j` and `k`, some order `q > 1`
has `∑_Q τ_K(Q)^q ≤ 3^{-tN}` for large `N`, with `K` the closed cube of index `k + 2` and `t > (a - 1/(j+1))(q - 1)`, then
`dim_loc(τ, x) ≥ a` at `τ`-almost every `x`. -/
theorem ae_le_lowerLocalDim_of_exhaustion {τ : Measure (Vec d)} [IsFiniteMeasure τ]
    (hD : τ (closure (cube 0 0))ᶜ = 0)
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) {a : ℝ}
    (h : ∀ j k : ℕ, ∃ q t : ℝ, 1 < q ∧ (a - 1 / ((j : ℝ) + 1)) * (q - 1) < t ∧ ∀ᶠ N : ℕ in atTop,
      ∑' w : Fin d → ℤ, τ.restrict (Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℤ) + 1))))
        (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ))) ^ q ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(t * N)))) :
    ∀ᵐ x ∂τ, (a : EReal) ≤ lowerLocalDim τ x := by
  let K (k : ℕ) : Set (Vec d) := Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℤ) + 1)))
  have hKm (k : ℕ) : MeasurableSet (K k) := Metric.isClosed_closedBall.measurableSet
  -- the bound on every compact cube
  have hK (j k : ℕ) : ∀ᵐ x ∂τ, x ∈ K k → ((a - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ lowerLocalDim τ x := by
    obtain ⟨q, t, hq, ht, hsum⟩ := h j k
    have h1 := ae_le_lowerLocalDim_of_tsum_rpow_le (μ := τ.restrict (K k))
      (fun n z ↦ nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq (hfr n z))) hq ht hsum
    refine (ae_restrict_iff' (hKm k)).1 ?_
    filter_upwards [h1, Measures.ae_localDim_eq_of_le (Measure.restrict_le_self (μ := τ) (s := K k))] with x hx hx'
    exact hx'.1 ▸ hx
  -- the compact cubes exhaust `D`
  have hin : ∀ᵐ x ∂τ, x ∈ cube (0 : Vec d) 0 := by
    have h0 := hfr 0 0
    rw [TwoLevel.latticePt_zero] at h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD, measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2
    by_contra hx
    exact h2 ⟨not_not.1 h1, fun hi ↦ hx (interior_subset hi)⟩
  filter_upwards [ae_all_iff.2 fun j ↦ ae_all_iff.2 (hK j), hin] with x hx hxD
  rw [IntermittentField.Dimension.cube_eq_ball, zpow_zero, mem_ball_zero_iff] at hxD
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hxD) (show (3 : ℝ)⁻¹ < 1 by norm_num)
  have hxk : x ∈ K k := by
    refine mem_closedBall_zero_iff.2 ?_
    have : (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℤ) + 1)) ≤ 3⁻¹ ^ k := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hlim : Tendsto (fun j : ℕ ↦ ((a - 1 / ((j : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (a : EReal)) := by
    have := (tendsto_const_nhds (x := a)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at this
    exact EReal.tendsto_coe.2 this
  exact le_of_tendsto' hlim fun j ↦ hx j k hxk

/-- A bound for the lower local dimension almost everywhere bounds the lower Hausdorff dimension of the measure. -/
theorem le_lowerDimH_of_ae {μ : Measure (Vec d)} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᵐ x ∂μ, (a : EReal) ≤ lowerLocalDim μ x) : (a : EReal) ≤ lowerDimH μ hμ :=
  le_iInf fun E ↦ le_iInf fun hE ↦ le_iInf fun hpos ↦ (local_and_global_dimensions hμ ha).1 h E hE hpos

/-- **Theorem 3.1(b),(c) for one realization**, from the bound for `τ`. -/
theorem dimensions_of_ae_le [NeZero d] {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hτ : traceMeasure A hA ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᵐ x ∂traceMeasure A hA, (a : EReal) ≤ lowerLocalDim (traceMeasure A hA) x) :
    ((∀ᵐ x ∂traceMeasure A hA, (a : EReal) ≤ lowerLocalDim (traceMeasure A hA) x) ∧
      (∀ᵐ x ∂centralTraceMeasure A hA, (a : EReal) ≤ lowerLocalDim (centralTraceMeasure A hA) x) ∧
      ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ A,
        (a : EReal) ≤ lowerLocalDim (slopeEnergyMeasure ξ A) x) ∧
    (∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
      0 < traceMeasure A hA E → (a : EReal) ≤ hausdorffDim E) ∧
    (∃ hτ : traceMeasure A hA ≠ 0, (a : EReal) ≤ lowerDimH (traceMeasure A hA) hτ) ∧
    (∀ hne : centralTraceMeasure A hA ≠ 0, (a : EReal) ≤ lowerDimH (centralTraceMeasure A hA) hne) ∧
    ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (hne : slopeEnergyMeasure ξ A ≠ 0),
      (a : EReal) ≤ lowerDimH (slopeEnergyMeasure ξ A) hne := by
  have hdom {ρ : Measure (Vec d)} (hρ : ρ ≤ traceMeasure A hA) : ∀ᵐ x ∂ρ, (a : EReal) ≤ lowerLocalDim ρ x := by
    filter_upwards [Measures.ae_localDim_eq_of_le hρ, (Measure.absolutelyContinuous_of_le hρ).ae_le h] with x h1 h2
    rwa [h1.1]
  have hc := hdom (ρ := centralTraceMeasure A hA) Measure.restrict_le_self
  have hs (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) := hdom (Measures.slopeEnergyMeasure_le_traceMeasure hA hξ)
  exact ⟨⟨h, hc, hs⟩, fun E hE _ hpos ↦ (local_and_global_dimensions hτ ha).1 h E hE hpos,
    ⟨hτ, le_lowerDimH_of_ae hτ ha h⟩, fun hne ↦ le_lowerDimH_of_ae hne ha hc,
    fun ξ hξ hne ↦ le_lowerDimH_of_ae hne ha (hs ξ hξ)⟩

end ScalarMultifractal.Dimension.Lower
