module

public import MatrixChaos.Energy.Sub.Increments
import MatrixChaos.Energy.Sub.Convergence
import MatrixChaos.Energy.Sub.DensityBounds
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Frozen.martingale_energyM
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2

/-! Subcritical convergence of spatially tested energies. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The tested energies have an L^q and integer almost-sure limit, with the original mean. -/
theorem exists_tendsto_energyM_test (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hE : IsJointVersion hX β E) {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hsub : energyExponent d σS2 β * q < 2 * d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfb : ∀ x, f x ≤ 1) (hfs : Bornology.IsBounded (Function.support f)) (i j : Fin d) :
    ∃ L : Ω → ℝ, MemLp L (ENNReal.ofReal q) P ∧
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => energyM σS2 σΩ2 β E t f ω i j - L ω)
        (ENNReal.ofReal q) P) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E n f ω i j) atTop (𝓝 (L ω))) ∧
      (∫ ω, L ω ∂P) = (∫ x, f x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  let A := Function.support f
  have hA : MeasurableSet A := measurableSet_support hfm
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  have hk₁ := SatisfiesK2.satisfiesK1 hd hk
  have hk0 := Kernel.k2_apply_zero hk
  have hfB (x) : |f x| ≤ 1 := (abs_of_nonneg (hf0 x)).symm ▸ hfb x
  let F (t : ℝ≥0) (ω : Ω) := energyM σS2 σΩ2 β E t f ω i j
  obtain ⟨hmart, _, hmean⟩ := martingale_energyM hd hS hΩ hk₁ hk0 hX hβ hE hfm ⟨1, hfB⟩ hfs hf0
  let : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfs.measure_lt_top (μ := volume)⟩
  have hF (n : ℕ) : MemLp (F n) (ENNReal.ofReal q) P := by
    have H := (memLp_spatialIntegral (D := fun ω x => f x * energyDensity σS2 σΩ2 β E n ω x i j) hq.le
      ((hfm.comp measurable_snd).mul (measurable_energyDensity_apply hE n i j))
      (memLp_weighted_energyDensity hd hS.le hΩ hne hk₁ hk0 hE n
        (μ := volume.restrict A) hfm hfB i j hq.le)).1
    convert H using 1
    funext ω
    change (∫ x, f x * energyDensity σS2 σΩ2 β E n ω x i j) =
      ∫ x in A, f x * energyDensity σS2 σΩ2 β E n ω x i j
    rw [← integral_indicator hA]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, Function.notMem_support.1 hx]
  obtain ⟨C, hC, hΔ⟩ := integral_abs_energyIncrement_rpow_le hd hS.le hΩ hne hk hE hq hq'
  have ha : 0 < (q - 1) * ((d : ℝ) - energyExponent d σS2 β * q / 2) :=
    mul_pos (sub_pos.mpr hq) (by linarith)
  obtain ⟨L, hL, ht, hae⟩ := exists_tendsto_of_martingale_geometric_increments (hmart i j)
    hq.le hF (mul_nonneg hC ENNReal.toReal_nonneg) ha (fun n => by
      simpa only [F, Nat.cast_add, Nat.cast_one, NNReal.coe_natCast, neg_mul] using
        (hΔ A hA hfs hfm hfB Set.Subset.rfl n i j).2)
  refine ⟨L, hL, ht, hae, ?_⟩
  have ht1 : Tendsto (fun t => eLpNorm (F t - L) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := ENNReal.ofReal q) (by simpa using hq.le) (μ := P))
  have hlim := tendsto_integral_of_L1' L (.of_forall (hmart i j).integrable) ht1
  have hmean' (t : ℝ≥0) : (∫ ω, F t ω ∂P) = (∫ x, f x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
    congrFun (congrFun (hmean t) i) j
  exact tendsto_nhds_unique (hlim.congr hmean') tendsto_const_nhds

end MatrixChaos.Energy
