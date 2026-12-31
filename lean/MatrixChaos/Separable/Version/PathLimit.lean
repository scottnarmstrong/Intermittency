module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Joint measurability by countable approximation of continuous paths -/

public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SeparableSpace S] [Nonempty S]

private theorem exists_measurable_approx (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ → S, ∃ a : S → ℕ, Measurable a ∧ ∀ x, dist (q (a x)) x < δ := by
  classical
  let q := denseSeq S
  have hex (x : S) : ∃ n, dist (q n) x < δ := by
    obtain ⟨n, hn⟩ := (denseRange_denseSeq S).exists_dist_lt x hδ
    exact ⟨n, (dist_comm _ _).trans_lt hn⟩
  exact ⟨q, fun x => Nat.find (hex x),
    measurable_find hex (fun n => measurableSet_lt (measurable_const.dist measurable_id)
      measurable_const), fun x => Nat.find_spec (hex x)⟩

/-- Uniform local control in probability yields a jointly measurable version taking values
in continuous paths. Agreement holds for each spatial point almost surely as paths. -/
theorem exists_measurable_path_version {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (F : S → Ω → C(ℝ≥0, E))
    (hF : ∀ x, Measurable (F x)) (a₀ : E)
    (hsmall : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ r : ℝ≥0, 0 < r →
      ∃ δ > 0, ∀ x y, dist x y < δ →
        P {ω | ∃ t ≤ T, ε < dist (F x ω t) (F y ω t)} ≤ (r : ℝ≥0∞)) :
    ∃ v : Ω × S → C(ℝ≥0, E), Measurable v ∧ ∀ x, (fun ω => v (ω, x)) =ᵐ[P] F x := by
  classical
  let ε (n : ℕ) := (2⁻¹ : ℝ) ^ n
  let r (n : ℕ) := (2⁻¹ : ℝ≥0) ^ n
  choose δ hδ hbound using fun n : ℕ => hsmall n (ε n) (by positivity) (r n) (by positivity)
  choose q a ha hqa using fun n => exists_measurable_approx (S := S) (δ n) (hδ n)
  let A (n : ℕ) (p : Ω × S) := F (q n (a n p.2)) p.1
  have hA (n : ℕ) : Measurable (A n) := by
    have hm : Measurable (fun p : Ω × ℕ => F (q n p.2) p.1) :=
      measurable_from_prod_countable_left fun k => hF (q n k)
    exact hm.comp (measurable_fst.prodMk ((ha n).comp measurable_snd))
  have hl (x : S) : ∀ᵐ ω ∂P, Tendsto (fun n => A n (ω, x)) atTop (𝓝 (F x ω)) := by
    let B (n : ℕ) : Set Ω := {ω | ∃ t ≤ (n : ℝ≥0), ε n < dist (A n (ω, x) t) (F x ω t)}
    have hB (n : ℕ) : P (B n) ≤ r n := hbound n _ _ (hqa n x)
    have hr (n : ℕ) : (r n : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ n := by
      simp only [r, ENNReal.coe_pow, ENNReal.coe_inv_two]
    have hfin : (∑' n, (r n : ℝ≥0∞)) ≠ ⊤ := by
      simp only [hr, ENNReal.tsum_geometric_two, ENNReal.ofNat_ne_top, ne_eq, not_false_eq_true]
    have hsum : (∑' n, P (B n)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum hB)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    obtain ⟨T, hT⟩ := hK.bddAbove
    obtain ⟨N, hN⟩ := exists_nat_ge T
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro b hb
    have hε : Tendsto ε atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    filter_upwards [hω, eventually_ge_atTop N, hε.eventually_lt_const hb] with n hn hNn hnε t ht
    have htn : t ≤ (n : ℝ≥0) := (hT ht).trans (hN.trans (by exact_mod_cast hNn))
    have h : dist (A n (ω, x) t) (F x ω t) ≤ ε n := le_of_not_gt (fun h => hn ⟨t, htn, h⟩)
    exact (dist_comm _ _).trans_lt (h.trans_lt hnε)
  let G : Set (Ω × S) := {p | ∃ v, Tendsto (fun n => A n p) atTop (𝓝 v)}
  have hG : MeasurableSet G := measurableSet_exists_tendsto hA
  let V (p : Ω × S) := if hp : p ∈ G then hp.choose else ContinuousMap.const _ a₀
  have hlim (p : Ω × S) :
      Tendsto (fun n => G.piecewise (A n) (fun _ => ContinuousMap.const _ a₀) p)
        atTop (𝓝 (V p)) := by
    by_cases hp : p ∈ G
    · simpa only [V, dite_eq_left hp, piecewise_eq_of_mem _ _ _ hp] using hp.choose_spec
    · simpa only [V, dite_eq_right hp, piecewise_eq_of_notMem _ _ _ hp] using
        (tendsto_const_nhds (x := ContinuousMap.const (ℝ≥0) a₀))
  refine ⟨V, measurable_of_tendsto_metrizable
    (fun n => (hA n).piecewise hG measurable_const) (tendsto_pi_nhds.mpr hlim), fun x => ?_⟩
  filter_upwards [hl x] with ω hω
  have hmem : (ω, x) ∈ G := ⟨F x ω, hω⟩
  exact tendsto_nhds_unique (by simpa only [V, dite_eq_left hmem] using hmem.choose_spec) hω

end MatrixChaos.Separable
