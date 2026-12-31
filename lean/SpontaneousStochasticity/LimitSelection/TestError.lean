module

public import SpontaneousStochasticity.LimitSelection.Compactness
import SpontaneousStochasticity.Pathtest.KilledError
import SpontaneousStochasticity.Pathtest.Family
public import SpontaneousStochasticity.Viscous.Tests.Basic
import SpontaneousStochasticity.Viscous.Tests.Gaps
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform removal of killing for discounted path tests -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Pathtest Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

private theorem selection_discount_tail_tendsto {k : ℕ} (lam : Fin k → ℝ)
    (hlam : ∀ i, 0 < lam i) :
    Tendsto (fun T : ℝ => ∫ s : Fin k → ℝ in Ici 0, {s | T < ∑ i, s i}.indicator
      (fun s => ∏ i, lam i * Real.exp (-lam i * s i)) s) atTop (𝓝 0) := by
  let D := fun s : Fin k → ℝ => ∏ i, lam i * Real.exp (-lam i * s i)
  have he (s : Fin k → ℝ) : D s = (∏ i, lam i) * pathTestWeight lam s := by
    simp only [D, pathTestWeight, Finset.prod_mul_distrib, ← Real.exp_sum,
      neg_mul, Finset.sum_neg_distrib]
  have hD : IntegrableOn D (Ici 0) :=
    ((integrableOn_pathTestWeight lam hlam).const_mul _).congr (Eventually.of_forall fun s => (he s).symm)
  have hs (T : ℝ) : MeasurableSet {s : Fin k → ℝ | T < ∑ i, s i} :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  suffices Tendsto (fun T : ℝ => ∫ s : Fin k → ℝ in Ici 0,
      {s | T < ∑ i, s i}.indicator D s) atTop (𝓝 (∫ _s : Fin k → ℝ in Ici 0, (0 : ℝ))) by
    simpa only [integral_zero] using this
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖D s‖)
  · exact Eventually.of_forall fun T => (hD.indicator (hs T)).aestronglyMeasurable
  · exact Eventually.of_forall fun T => Eventually.of_forall fun s => by
      by_cases h : s ∈ {s : Fin k → ℝ | T < ∑ i, s i}
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, norm_zero]
        exact norm_nonneg _
  · exact hD.norm
  · exact Eventually.of_forall fun s => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (∑ i, s i)] with T hT
      exact (indicator_of_notMem (s := {v : Fin k → ℝ | T < ∑ i, v i}) (a := s)
        (not_lt.mpr hT) D).symm)

/-- Uniformly over starts in a compact set and viscosities at most one,
the error in replacing a full test by a killed test tends to zero as the
triadic cube grows. -/
theorem eventually_selectionCube_test_error {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (ht : Interfaces.Tight.viscousTightFromCompacts hd hg j)
    {K : Set (Vec d)} (hK : IsCompact K) {k : ℕ} (lam : Fin k → Ioi (0 : ℝ))
    (f : Fin k → Vec d →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ+ in atTop, ∀ (nu : Ioi (0 : ℝ)), (nu : ℝ) ≤ 1 → ∀ x ∈ K,
      let L := (Viscous.livePathLawFor hd hg j nu x).toMeasure
      |(∫ w, pathTest (fun i => (lam i : ℝ)) f w ∂L) -
        ∫ w, Viscous.viscousPathTest (triadicCube d M) lam f w ∂L| ≤ ε := by
  let a (i : Fin k) := (lam i : ℝ)
  let C := ∏ i, ‖f i‖ / a i
  have ha (i : Fin k) : 0 < a i := (lam i).property
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) (ha i).le
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have htend := selection_discount_tail_tendsto a ha
  obtain ⟨T, hT, htail⟩ := (((eventually_gt_atTop (0 : ℝ)).and
    (htend.eventually_lt tendsto_const_nhds hδ)).exists)
  filter_upwards [eventually_selectionCube_exit_le hd hg j ht hK T.toNNReal
    (ENNReal.ofReal_pos.mpr hδ)] with M hM nu hnu x hx
  let Q : Set (Vec d) := triadicCube d M
  let L := Viscous.livePathLawFor hd hg j nu x
  let S := {w | ContinuousPath.exitTime Q w ≤ ENNReal.ofReal T}
  have he : L.toMeasure.real S ≤ δ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM nu hnu x hx)
    change (L.toMeasure S).toReal ≤ (ENNReal.ofReal δ).toReal at hh
    simpa only [Measure.real, ENNReal.toReal_ofReal hδ.le] using hh
  let B := pathTestBCF a ha f
  have hwhole : Integrable (pathTest a f) L.toMeasure := B.integrable (μ := L.toMeasure)
  have hkilled : Integrable (Viscous.viscousPathTest Q lam f) L.toMeasure :=
    Integrable.of_bound ((Viscous.measurable_viscousPathTest (triadicCube d M).isOpen
      lam f).aestronglyMeasurable) _
      (Eventually.of_forall (Viscous.norm_viscousKilledPathTest_le (0 : Vec d) (3 ^ M.val)
        lam (fun i => Viscous.restrictBCF Q (f i))))
  have hb := pathTest_killed_error a ha f L Q (triadicCube d M).isOpen T hT
  change |∫ w, pathTest a f w - Viscous.viscousPathTest Q lam f w ∂L.toMeasure| ≤ _ at hb
  rw [integral_sub hwhole hkilled] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add he htail.le) hC).trans ?_)
  dsimp only [δ]
  have hpos : 0 < C + 1 := by positivity
  calc
    C * (ε / (2 * (C + 1)) + ε / (2 * (C + 1))) = (C / (C + 1)) * ε := by
      field_simp
      ring
    _ ≤ ε := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr (by linarith)) hε.le

end SpontaneousStochasticity.LimitSelection
