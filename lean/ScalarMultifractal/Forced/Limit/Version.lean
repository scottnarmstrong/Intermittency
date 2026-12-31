module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import SpontaneousStochasticity.Resolvent.Killed.MeasurableVariational

/-!
# Measurable families of `L²` classes

Two tools for the measurability in the sample of the viscous resolvents
(`sections/14-forced.tex:37`): a family in a separable Hilbert space is measurable if its pairings
with a dense set are, and a measurable family of `L²` classes has a jointly measurable version.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

namespace ScalarMultifractal.Forced

/-- A family in a separable Hilbert space is measurable if its inner products with a dense set of
vectors are. -/
theorem stronglyMeasurable_of_dense_inner {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [SecondCountableTopology Z] {u : P → Z} {D : Set Z} (hD : Dense D)
    (h : ∀ v ∈ D, Measurable fun p ↦ inner ℝ (u p) v) : StronglyMeasurable u := by
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have hall (v : Z) : Measurable fun p ↦ inner ℝ (u p) v := by
    obtain ⟨s, hs, hsv⟩ := mem_closure_iff_seq_limit.1 (hD v)
    exact measurable_of_tendsto_metrizable (fun n ↦ h (s n) (hs n))
      (tendsto_pi_nhds.2 fun p ↦ tendsto_const_nhds.inner hsv)
  have hm : Measurable u := by
    refine SpontaneousStochasticity.Resolvent.killed_measurable_variational
      (R := fun p z v ↦ inner ℝ (z - u p) v) (fun z v ↦ ?_)
      fun p ↦ ⟨innerSL ℝ, ⟨1, one_pos, fun v ↦ ?_⟩, fun z v ↦ rfl⟩
    · simp only [inner_sub_left]
      exact (hall v).const_sub _
    · rw [one_mul]
      exact (real_inner_self_eq_norm_mul_norm v).ge
  exact hm.stronglyMeasurable

/-- A measurable family of `L²` classes has a jointly measurable version. -/
theorem exists_measurable_version {P X E : Type*} [MeasurableSpace P] [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E]
    {μ : Measure X} [SecondCountableTopology (Lp E 2 μ)] {U : P → Lp E 2 μ}
    (hU : StronglyMeasurable U) :
    ∃ w : P × X → E, Measurable w ∧ ∀ p, ⇑(U p) =ᵐ[μ] fun x ↦ w (p, x) := by
  classical
  let s := denseSeq (Lp E 2 μ)
  have hε (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hex (n : ℕ) (p : P) : ∃ i, ‖s i - U p‖ < (1 / 2) ^ n := by
    obtain ⟨i, hi⟩ := (denseRange_denseSeq (Lp E 2 μ)).exists_dist_lt (U p) (hε n)
    exact ⟨i, by rwa [← dist_eq_norm, dist_comm]⟩
  let i (n : ℕ) (p : P) := Nat.find (hex n p)
  have hi (n : ℕ) : Measurable (i n) := measurable_find _ fun k ↦
    measurableSet_lt (stronglyMeasurable_const.sub hU).norm.measurable measurable_const
  let g (n : ℕ) (q : P × X) : E := s (i n q.1) q.2
  have hg (n : ℕ) : Measurable (g n) := by
    have h0 : Measurable fun q : ℕ × X ↦ s q.1 q.2 :=
      measurable_from_prod_countable_right fun k ↦ (Lp.stronglyMeasurable (s k)).measurable
    exact h0.comp (((hi n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun q ↦ limUnder atTop (g · q),
    (StronglyMeasurable.limUnder fun n ↦ (hg n).stronglyMeasurable).measurable, fun p ↦ ?_⟩
  have hn (n : ℕ) : ‖s (i n p) - U p‖ < (1 / 2) ^ n := Nat.find_spec (hex n p)
  have hlim : Tendsto (fun n ↦ s (i n p)) atTop (𝓝 (U p)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hn n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hcau : ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n ↦ s (i n p) x) atTop (𝓝 l) := by
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (p := 2) (fun n ↦ Lp.aestronglyMeasurable _)
      (by norm_num)
      (B := fun n ↦ ENNReal.ofReal (2 * (1 / 2) ^ n)) ?_ fun N n m hN hM ↦ ?_
    · exact (summable_geometric_two.mul_left 2).tsum_ofReal_ne_top
    · rw [← eLpNorm_congr_ae (Lp.coeFn_sub _ _), ← Lp.enorm_def, ← ofReal_norm]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have h1 := (hn n).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN)
      have h2 := (hn m).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hM)
      calc ‖s (i n p) - s (i m p)‖ = ‖(s (i n p) - U p) - (s (i m p) - U p)‖ := by
             rw [sub_sub_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
        _ < _ := by linarith
  filter_upwards [hae, hcau] with x hx ⟨l, hl⟩
  rw [tendsto_nhds_unique hx (hl.comp hns.tendsto_atTop)]
  exact hl.limUnder_eq.symm

end ScalarMultifractal.Forced
