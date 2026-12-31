module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Joint representatives for scalar L² families

Simple-function approximation in the L² class gives jointly measurable
approximations of its representatives. A measurable selection of
approximation indices gives summable section-wise error probabilities.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_measurable_simple_eval {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure X} (v : SimpleFunc Ω (Lp ℝ 2 ν)) :
    Measurable (fun p : Ω × X ↦ v p.1 p.2) := by
  let : MeasurableSpace (Lp ℝ 2 ν) := ⊤
  let : MeasurableSingletonClass (Lp ℝ 2 ν) := ⟨fun _ ↦ trivial⟩
  let S := v.range
  have h : Measurable (fun p : X × S ↦ p.2.val p.1) :=
    measurable_from_prod_countable_left fun z : S ↦ (Lp.stronglyMeasurable z.val).measurable
  have hm : Measurable (fun p : Ω × X ↦ (⟨v p.1, SimpleFunc.mem_range_self _ _⟩ : S)) :=
    (v.measurable.comp measurable_fst).subtype_mk
  exact h.comp (measurable_snd.prodMk hm)

private theorem blk_joint_l2_section_tendsto {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (v : ℕ → Lp ℝ 2 ν) (f : Lp ℝ 2 ν)
    (hv : ∀ n : ℕ, ‖v n - f‖ ≤ ((1 / 2 : ℝ) ^ n) ^ 2) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ v n x) atTop (𝓝 (f x)) := by
  let t (n : ℕ) := (1 / 2 : ℝ) ^ n
  let S (n : ℕ) := {x : X | ENNReal.ofReal (t n) ≤ ‖v n x - f x‖ₑ}
  have ht (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have H (n : ℕ) : ν (S n) ≤ (ENNReal.ofReal (1 / 2)) ^ (2 * n) := by
    have hh := mul_meas_ge_le_pow_eLpNorm' ν (f := fun x ↦ v n x - f x)
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top (ENNReal.ofReal (t n))
    change ENNReal.ofReal (t n) ^ (2 : ℝ≥0∞).toReal * ν (S n) ≤ _ at hh
    have hn : eLpNorm (fun x ↦ v n x - f x) 2 ν = ‖v n - f‖ₑ :=
      (eLpNorm_congr_ae (show (fun x ↦ v n x - f x) =ᵐ[ν] (v n - f : Lp ℝ 2 ν) from
        (Lp.coeFn_sub (v n) f).symm)).trans (Lp.enorm_def _).symm
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two, hn, ← ofReal_norm] at hh
    have hlt : ENNReal.ofReal (t n) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hpos : ENNReal.ofReal (t n) ^ 2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.2 (ht n))
    have hg : ENNReal.ofReal ((t n) ^ 2) = ENNReal.ofReal (t n) ^ 2 := ENNReal.ofReal_pow (ht n).le 2
    have hp := hh.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hv n)) 2)
    rw [hg, pow_two (ENNReal.ofReal (t n) ^ 2)] at hp
    have hbound : ν (S n) ≤ ENNReal.ofReal (t n) ^ 2 := by
      apply (ENNReal.mul_le_mul_iff_left hpos hlt).1
      rwa [mul_comm (ν (S n))]
    refine hbound.trans_eq ?_
    dsimp only [t]
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_mul, mul_comm n]
  have hS : (∑' n, ν (S n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum H)
    simp_rw [pow_mul]
    rw [ENNReal.tsum_geometric]
    apply ENNReal.inv_ne_top.2
    have hlt : (ENNReal.ofReal (1 / 2)) ^ (2 : ℕ) < 1 := by
      rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.ofReal_lt_one.2 (by norm_num)
    exact (tsub_pos_of_lt hlt).ne'
  filter_upwards [ae_eventually_notMem hS] with x hx
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have htn : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hx, (tendsto_order.1 htn).2 ε hε] with n hn hnt
  change ¬ ENNReal.ofReal (t n) ≤ ‖v n x - f x‖ₑ at hn
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hn
  exact (by simpa only [dist_eq_norm] using lt_of_not_ge hn : dist (v n x) (f x) < t n).trans hnt

/-- A strongly measurable family of scalar L² classes has a jointly
measurable representative with equality almost everywhere in every section. -/
theorem blk_exists_joint_l2_representative {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure X} {f : Ω → Lp ℝ 2 ν} (hf : StronglyMeasurable f) :
    ∃ F : Ω × X → ℝ, Measurable F ∧ ∀ ω, (fun x ↦ F (ω, x)) =ᵐ[ν] f ω := by
  classical
  let : MeasurableSpace (Lp ℝ 2 ν) := borel _
  let : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩
  let A := hf.approx
  let t (n : ℕ) := ((1 / 2 : ℝ) ^ n) ^ 2
  have hex (n : ℕ) (ω : Ω) : ∃ k : ℕ, ‖A k ω - f ω‖ ≤ t n := by
    have ht : 0 < t n := by dsimp only [t]; positivity
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 (hf.tendsto_approx ω) (t n) ht)
    exact ⟨k, le_of_lt (by simpa only [dist_eq_norm] using hk k le_rfl)⟩
  let G (n : ℕ) (p : Ω × X) := A (Nat.find (hex n p.1)) p.1 p.2
  have hG (n : ℕ) : Measurable (G n) := by
    refine Measurable.find (f := fun k p ↦ A k p.1 p.2)
      (p := fun k (p : Ω × X) ↦ ‖A k p.1 - f p.1‖ ≤ t n)
      (fun k ↦ blk_measurable_simple_eval (A k)) ?_ (fun p ↦ hex n p.1)
    intro k
    exact measurableSet_le
      ((((A k).stronglyMeasurable.sub hf).norm.measurable).comp measurable_fst) measurable_const
  let H (p : Ω × X) : EReal := Filter.limsup (fun n ↦ (G n p : EReal)) atTop
  have hH : Measurable H := by
    simp only [H, limsup_eq_iInf_iSup_of_nat']
    exact Measurable.iInf fun n ↦ Measurable.iSup fun k ↦ measurable_coe_real_ereal.comp (hG (k + n))
  refine ⟨fun p ↦ (H p).toReal, measurable_ereal_toReal.comp hH, fun ω ↦ ?_⟩
  have h := blk_joint_l2_section_tendsto (fun n ↦ A (Nat.find (hex n ω)) ω) (f ω)
    (fun n ↦ Nat.find_spec (hex n ω))
  filter_upwards [h] with x hx
  have ht : Tendsto (fun n ↦ (G n (ω, x) : EReal)) atTop (𝓝 (f ω x : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hx
  change (Filter.limsup (fun n ↦ (G n (ω, x) : EReal)) atTop).toReal = _
  rw [ht.limsup_eq, EReal.toReal_coe]

end AnomalousScaling.Block
