module

public import SpontaneousStochasticity.Compare.WeakFixedTest
public import Homogenization.Sobolev.WeakDerivatives
import Homogenization.Sobolev.Foundations.H1Graph.Preliminaries
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common event for the spatial weak derivative -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Grad MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_weak_test_memLp {U : Set (Vec d)} (i : Fin d) (ψ : H1WeakTestFunction U) :
    MemLp (euclideanCoordDeriv i ψ) 2 (volumeMeasureOn U) ∧
      MemLp (⇑ψ) 2 (volumeMeasureOn U) := by
  have hc : Continuous (euclideanCoordDeriv i ψ) :=
    ((ψ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ⟨(hc.memLp_of_hasCompactSupport (ψ.compactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict U,
    (ψ.smooth.continuous.memLp_of_hasCompactSupport ψ.compactSupport).restrict U⟩

private noncomputable def comparison_weak_test_pair {U : Set (Vec d)} (i : Fin d)
    (ψ : H1WeakTestFunction U) : Lp ℝ 2 (volumeMeasureOn U) × Lp ℝ 2 (volumeMeasureOn U) :=
  ⟨(comparison_weak_test_memLp i ψ).1.toLp _, (comparison_weak_test_memLp i ψ).2.toLp _⟩

private theorem comparison_weak_test_pairing {U : Set (Vec d)} (i : Fin d) (ψ : H1WeakTestFunction U)
    {f z : Vec d → ℝ} (hf : MemLp f 2 (volumeMeasureOn U)) (hz : MemLp z 2 (volumeMeasureOn U)) :
    ⟪hf.toLp f, (comparison_weak_test_pair i ψ).1⟫_ℝ +
      ⟪hz.toLp z, (comparison_weak_test_pair i ψ).2⟫_ℝ =
      (∫ x in U, f x * euclideanCoordDeriv i ψ x) + (∫ x in U, z x * ψ x) := by
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, (comparison_weak_test_memLp i ψ).1.coeFn_toLp] with x hx hψ
    change (comparison_weak_test_pair i ψ).1 x = _ at hψ
    rw [hx, hψ, RCLike.inner_apply, conj_trivial, mul_comm]
  · apply integral_congr_ae
    filter_upwards [hz.coeFn_toLp, (comparison_weak_test_memLp i ψ).2.coeFn_toLp] with x hx hψ
    change (comparison_weak_test_pair i ψ).2 x = _ at hψ
    rw [hx, hψ, RCLike.inner_apply, conj_trivial, mul_comm]

/-- On one full-measure event, the weak stationary limit is the weak
coordinate derivative on every cube of the triadic exhaustion. -/
theorem ae_comparison_weak_derivative (hP : ShellLaw d gamma cstar P)
    (F z : Lp ℝ 2 P.toMeasure) (i : Fin d) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, δ n ≠ 0) (hδ₁ : ∀ n, |δ n| ≤ 1)
    (hweak : ∀ L : Lp ℝ 2 P.toMeasure →L[ℝ] ℝ,
      Tendsto (fun n => L (comparisonDifferenceQuotient hP (δ n • basisVec i) (δ n) F))
        atTop (𝓝 (L z))) :
    ∀ᵐ j ∂P.toMeasure, ∀ M : ℕ+,
      HasWeakPartialDerivOn (triadicCube d M) i (shellRealization (⇑F) j) (shellRealization (⇑z) j) := by
  classical
  refine ae_all_iff.mpr fun M => ?_
  let U : Set (Vec d) := triadicCube d M
  let η := volumeMeasureOn U
  have hclosedU : IsCompact (closure U) := by
    change IsCompact (closure (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))))
    rw [Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
    exact isCompact_closedBall _ _
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt hclosedU.measure_lt_top).ne
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let T := Lp ℝ 2 η × Lp ℝ 2 η
  let S : Set T := Set.range (comparison_weak_test_pair (U := U) i)
  obtain ⟨D, hDS, hcount, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  let : Countable D := hcount.to_subtype
  have hex (k : D) : ∃ ψ : H1WeakTestFunction U, comparison_weak_test_pair i ψ = k.1 := hDS k.2
  choose ψ hψ using hex
  have hD : ∀ᵐ j ∂P.toMeasure, ∀ k : D,
      (∫ x in U, shellRealization (⇑F) j x * euclideanCoordDeriv i (ψ k) x) =
        -(∫ x in U, shellRealization (⇑z) j x * ψ k x) := by
    refine ae_all_iff.mpr fun k => ?_
    have h := ae_comparison_weak_derivative_fixed_test hP F z i hδ hδ₀ hδ₁ hweak
      (ψ k).smooth (ψ k).compactSupport
    filter_upwards [h] with j hj
    have he (x : Vec d) (hx : x ∉ U) : ¬ x ∈ tsupport (ψ k : Vec d → ℝ) :=
      fun hy => hx ((ψ k).support_subset hy)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · exact hj
    · rw [Function.notMem_support.mp (fun h => he x hx (subset_tsupport _ h)), mul_zero]
    · change shellRealization (⇑F) j x * fderiv ℝ (ψ k : Vec d → ℝ) x (basisVec i) = 0
      rw [fderiv_of_notMem_tsupport ℝ (he x hx), zero_apply, mul_zero]
  have hF := ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable (Lp.memLp F) η
  have hz := ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable z).measurable (Lp.memLp z) η
  filter_upwards [hF, hz, hD] with j hjF hjz hjD
  let p := hjF.toLp (shellRealization (⇑F) j)
  let q := hjz.toLp (shellRealization (⇑z) j)
  let Z := {v : T | ⟪p, v.1⟫_ℝ + ⟪q, v.2⟫_ℝ = 0}
  have hclosed : IsClosed Z := isClosed_eq
    (((innerSL ℝ p).continuous.comp continuous_fst).add
      ((innerSL ℝ q).continuous.comp continuous_snd)) continuous_const
  have hsub : D ⊆ Z := by
    intro k hk
    have he : comparison_weak_test_pair i (ψ ⟨k, hk⟩) = k := hψ ⟨k, hk⟩
    change ⟪p, k.1⟫_ℝ + ⟪q, k.2⟫_ℝ = 0
    rw [← he, comparison_weak_test_pairing i (ψ ⟨k, hk⟩) hjF hjz, hjD ⟨k, hk⟩, neg_add_cancel]
  intro φ hφ hc hs
  let φ' : H1WeakTestFunction U := ⟨φ, hφ, hc, hs⟩
  have hpair := closure_minimal hsub hclosed (hdense (Set.mem_range_self φ'))
  change ⟪p, (comparison_weak_test_pair i φ').1⟫_ℝ +
    ⟪q, (comparison_weak_test_pair i φ').2⟫_ℝ = 0 at hpair
  rw [comparison_weak_test_pairing i φ' hjF hjz] at hpair
  exact eq_neg_of_add_eq_zero_left hpair

end SpontaneousStochasticity.Compare
