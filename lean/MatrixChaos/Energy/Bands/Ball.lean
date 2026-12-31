module

public import MatrixChaos.Energy.Bands.Step
import MatrixChaos.Energy.Bands.Majorant
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.tensorAExp
import MatrixChaos.Energy.Bands.Point
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Separable.XVersion.Version
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Spatial suprema and the normalized moment recursion of Lemma 9.1. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β q : ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The supremum over an open ball, including the empty ball convention. -/
@[expose] noncomputable def bandsBallSup {V : Type*} [PseudoMetricSpace V] (f : V → ℝ≥0∞)
    (x : V) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ y ∈ Metric.ball x ρ, f y

private theorem bandsBallSup_dense {V : Type*} [PseudoMetricSpace V] {x : V} {ρ : ℝ}
    {z : ℕ → Metric.ball x ρ} (hz : DenseRange z) {f : V → ℝ≥0∞} (hf : Continuous f) :
    bandsBallSup f x ρ = ⨆ j, f (z j) := by
  rw [bandsBallSup, ← iSup_subtype'' (Metric.ball x ρ) f]
  exact (bands_iSup_dense hz (hf.comp continuous_subtype_val)).symm

/-- Applying the real power after taking the spatial supremum gives the supremum of powers. -/
theorem bandsBallSup_rpow {V : Type*} [PseudoMetricSpace V] (hq : 0 < q)
    (f : V → ℝ≥0∞) (x : V) (ρ : ℝ) :
    bandsBallSup f x ρ ^ q = ⨆ y ∈ Metric.ball x ρ, f y ^ q := by
  rw [bandsBallSup, ← iSup_subtype'' (Metric.ball x ρ) f,
    ← iSup_subtype'' (Metric.ball x ρ) (fun y => f y ^ q)]
  exact bands_iSup_rpow (fun y : Metric.ball x ρ => f y) hq

private theorem bandsBallSup_le {V : Type*} [PseudoMetricSpace V] {x : V} {ρ : ℝ} {c : ℝ≥0∞}
    {f : V → ℝ≥0∞} (h : ∀ y ∈ Metric.ball x ρ, f y ≤ c) :
    bandsBallSup f x ρ ≤ c :=
  iSup₂_le h

private theorem bands_le_ballSup {V : Type*} [PseudoMetricSpace V] {x y : V} {ρ : ℝ}
    (hy : y ∈ Metric.ball x ρ) (f : V → ℝ≥0∞) :
    f y ≤ bandsBallSup f x ρ :=
  le_iSup₂ (f := fun z (_ : z ∈ Metric.ball x ρ) => f z) y hy

private theorem bands_scale_mem_ball {x z : EuclideanSpace ℝ (Fin d)} {r n : ℝ}
    (h : z ∈ Metric.ball x (r * Real.exp (-n))) (s : ℝ) :
    Real.exp s • z ∈ Metric.ball (Real.exp s • x) (r * Real.exp (s - n)) := by
  rw [Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), sub_eq_add_neg s n, Real.exp_add, mul_left_comm r]
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  simpa only [Metric.mem_ball, dist_eq_norm] using h

private theorem bandsLp_suffix_le
    (hq : 0 ≤ q) (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀)
    (hE : IsJointVersion hX β E) (s t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (hz : ∀ j, z j ∈ Metric.ball x (r * Real.exp (-(t : ℝ)))) :
    eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β s t (z j) ω)) q P ≤
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E (t - s) ω y))
        (Real.exp (s : ℝ) • x) (r * Real.exp ((s : ℝ) - t))) q P := by
  let F (A : ℕ → Matrix (Fin d) (Fin d) ℝ) := ⨆ j, bandsNorm (A j)
  have hF : Measurable F := Measurable.iSup fun j =>
    bandsNorm_continuous.measurable.comp (measurable_pi_apply j)
  rw [bandsLp_observe (q := q) hX hk hE s t z F hF]
  exact bandsLp_mono hq (ae_of_all _ fun ω =>
    iSup_le fun j => bands_le_ballSup (bands_scale_mem_ball (hz j) (s : ℝ))
      (fun y => bandsNorm (E (t - s) ω y)))

private theorem bandsLp_unitOsc_le
    (hq : 0 ≤ q) (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀)
    (hE : IsJointVersion hX β E) (s t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (hz : ∀ j, z j ∈ Metric.ball x (r * Real.exp (-(t : ℝ)))) :
    eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β s (s + 1) (z j) ω -
      bandsChaos hX hk β s (s + 1) x ω)) q P ≤
      eLpNorm' (fun ω => bandsBallSup
        (fun y => bandsNorm (E 1 ω y - E 1 ω (Real.exp (s : ℝ) • x)))
        (Real.exp (s : ℝ) • x) (r * Real.exp ((s : ℝ) - t))) q P := by
  let w : Option ℕ → EuclideanSpace ℝ (Fin d) := fun j => j.elim x z
  let F (A : Option ℕ → Matrix (Fin d) (Fin d) ℝ) := ⨆ j, bandsNorm (A (some j) - A none)
  let _ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hF : Measurable F := Measurable.iSup fun j =>
    bandsNorm_continuous.measurable.comp ((measurable_pi_apply (some j)).sub (measurable_pi_apply none))
  change eLpNorm' (fun ω => F (fun j => bandsChaos hX hk β s (s + 1) (w j) ω)) q P ≤ _
  rw [bandsLp_observe (q := q) hX hk hE s (s + 1) w F hF, add_tsub_cancel_left]
  exact bandsLp_mono hq (ae_of_all _ fun ω =>
    iSup_le fun j => bands_le_ballSup (bands_scale_mem_ball (hz j) (s : ℝ))
      (fun y => bandsNorm (E 1 ω y - E 1 ω (Real.exp (s : ℝ) • x))))

private theorem bandsLp_ball_le_add (hq : 0 < q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hE : IsJointVersion hX β E)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (z : ℕ → Metric.ball x ρ) (hz : DenseRange z) (hc : ∀ ω, Continuous (E n ω)) :
    eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E n ω y)) x ρ) q P ^ min 1 q ≤
      eLpNorm' (fun ω => bandsNorm (E n ω x)) q P ^ min 1 q +
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E n ω y - E n ω x)) x ρ) q P ^ min 1 q := by
  let _ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hm (y : EuclideanSpace ℝ (Fin d)) : Measurable (fun ω => E n ω y) :=
    (hE.1 n).comp (measurable_id.prodMk measurable_const)
  let F (ω : Ω) := bandsNorm (E n ω x)
  let G (ω : Ω) := bandsBallSup (fun y => bandsNorm (E n ω y - E n ω x)) x ρ
  have hf : Measurable F := bandsNorm_continuous.measurable.comp (hm x)
  have hg : Measurable G := by
    have he (ω : Ω) : G ω = ⨆ j, bandsNorm (E n ω (z j) - E n ω x) :=
      bandsBallSup_dense hz (bandsNorm_continuous.comp ((hc ω).sub continuous_const))
    simp only [show G = _ from funext he]
    exact Measurable.iSup fun j => bandsNorm_continuous.measurable.comp ((hm (z j)).sub (hm x))
  have hs : ∀ ω, bandsBallSup (fun y => bandsNorm (E n ω y)) x ρ ≤ (F + G) ω := by
    intro ω
    refine bandsBallSup_le fun y hy => ?_
    have h := frobNorm_add_le (E n ω x) (E n ω y - E n ω x)
    rw [add_comm, sub_add_cancel] at h
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_add (frobNorm_nonneg _) (frobNorm_nonneg _)]
    exact add_le_add le_rfl (bands_le_ballSup hy (fun z => bandsNorm (E n ω z - E n ω x)))
  refine (ENNReal.rpow_le_rpow (bandsLp_mono hq.le (ae_of_all _ hs))
    (le_min zero_le_one hq.le)).trans ?_
  let D : Bool → Ω → ℝ≥0∞ := fun i => if i then F else G
  have hD (i : Bool) : Measurable (D i) := by cases i <;> assumption
  simpa [D] using
    (bandsLp_sum_rpow_le (P := P) hq ({true, false} : Finset Bool) D (fun i _ => hD i))

private theorem bands_time_arithmetic {i n : ℕ} (hi : i < n) :
    let k := n - 1 - i
    (n : ℝ≥0) - ((i : ℝ≥0) + 1) = k ∧
      (i : ℝ) + 1 - n = -(k : ℝ) ∧ (i : ℝ) - n = -(k : ℝ) - 1 ∧
      (k : ℝ) + i + 1 = n := by
  dsimp only
  have hn : n - 1 - i + i + 1 = n := by omega
  have hnR : ((n - 1 - i : ℕ) : ℝ) + (i : ℝ) + 1 = n := by exact_mod_cast hn
  have hnN : ((n - 1 - i : ℕ) : ℝ≥0) + ((i : ℝ≥0) + 1) = n := by
    exact_mod_cast (show n - 1 - i + (i + 1) = n by omega)
  exact ⟨eq_tsub_of_add_eq hnN |>.symm, by linarith, by linarith, hnR⟩

private theorem bands_product_weight {i k n : ℕ} (hn : (k : ℝ) + i + 1 = n)
    (θ D K r w b : ℝ) :
    (b * Real.exp (θ * k)) * (K * (r * w)) * (D * Real.exp (θ * i)) =
      (D * K * Real.exp (-θ) * w * b) * (r * Real.exp (θ * n)) := by
  have he : Real.exp (θ * k) * Real.exp (θ * i) =
      Real.exp (-θ) * Real.exp (θ * n) := by
    rw [← Real.exp_add, ← Real.exp_add, ← hn]
    congr 1
    ring
  calc
    _ = (D * K * r * w * b) *
        (Real.exp (θ * k) * Real.exp (θ * i)) := by ring
    _ = _ := by rw [he]; ring

private theorem bandsLp_scaled_term (hq : 0 < q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hE : IsJointVersion hX β E)
    {i n : ℕ} (hi : i < n) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (θ K : ℝ) (hK : 0 ≤ K) (b : ℝ) (hb : 0 ≤ b)
    (z : ℕ → EuclideanSpace ℝ (Fin d))
    (hz : ∀ j, z j ∈ Metric.ball x (r * Real.exp (-(n : ℝ))))
    (hpoint : eLpNorm' (fun ω => bandsNorm (E i ω x)) q P ^ min 1 q ≤
      ENNReal.ofReal (d * Real.exp (θ * i * min 1 q)))
    (hunit : ∀ x₁ ρ, 0 < ρ →
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E 1 ω y - E 1 ω x₁)) x₁ ρ) q P ≤
        ENNReal.ofReal (K * ρ))
    (hprev : ∀ x₁,
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E (n - 1 - i : ℕ) ω y)) x₁
        (r * Real.exp (-((n - 1 - i : ℕ) : ℝ)))) q P ^ min 1 q ≤
          ENNReal.ofReal (b * Real.exp (θ * (n - 1 - i : ℕ) * min 1 q))) :
    (eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β ((i : ℝ≥0) + 1) n (z j) ω)) q P *
      eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β i ((i : ℝ≥0) + 1) (z j) ω -
        bandsChaos hX hk β i ((i : ℝ≥0) + 1) x ω)) q P *
      eLpNorm' (fun ω => bandsNorm (E i ω x)) q P) ^ min 1 q ≤
        ENNReal.ofReal ((d * K ^ min 1 q * Real.exp (-(θ * min 1 q)) *
          bandsWeight (n - 1 - i) ^ min 1 q * b) *
          (r ^ min 1 q * Real.exp (θ * n * min 1 q))) := by
  let k := n - 1 - i
  let m := min 1 q
  have hm : 0 ≤ m := le_min zero_le_one hq.le
  obtain ⟨ht, hs, hu, hn⟩ := bands_time_arithmetic hi
  have hs' : (((i : ℝ≥0) + 1 : ℝ≥0) : ℝ) - ((n : ℝ≥0) : ℝ) = -(k : ℝ) := by
    simpa only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast] using hs
  have ha := bandsLp_suffix_le hq.le hX hk hE ((i : ℝ≥0) + 1) n x r z hz
  rw [ht, hs'] at ha
  have hA := (ENNReal.rpow_le_rpow ha hm).trans (hprev (Real.exp (((i : ℝ≥0) + 1 : ℝ≥0) : ℝ) • x))
  have hu' : ((i : ℝ≥0) : ℝ) - ((n : ℝ≥0) : ℝ) = -(k : ℝ) - 1 := by
    simpa only [NNReal.coe_natCast] using hu
  have hdif := bandsLp_unitOsc_le hq.le hX hk hE i n x r z hz
  rw [hu'] at hdif
  have hrad : 0 < r * bandsWeight k := mul_pos hr (Real.exp_pos _)
  have hB := ENNReal.rpow_le_rpow
    (hdif.trans (hunit (Real.exp ((i : ℝ≥0) : ℝ) • x) (r * bandsWeight k) hrad)) hm
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK hrad.le) hm, Real.mul_rpow hK hrad.le,
    Real.mul_rpow hr.le (show 0 ≤ bandsWeight k from Real.exp_nonneg _)] at hB
  rw [ENNReal.mul_rpow_of_nonneg _ _ hm, ENNReal.mul_rpow_of_nonneg _ _ hm]
  refine (mul_le_mul' (mul_le_mul' hA hB) hpoint).trans_eq ?_
  have hb₀ : 0 ≤ b * Real.exp (θ * k * m) := mul_nonneg hb (Real.exp_nonneg _)
  have hK₀ : 0 ≤ K ^ m * (r ^ m * bandsWeight k ^ m) := by unfold bandsWeight; positivity
  rw [← ENNReal.ofReal_mul hb₀, ← ENNReal.ofReal_mul (mul_nonneg hb₀ hK₀)]
  apply congrArg ENNReal.ofReal
  have he (x : ℝ) : θ * min 1 q * x = θ * x * min 1 q := mul_right_comm θ _ _
  simpa only [k, m, he] using
    bands_product_weight hn (θ * m) d (K ^ m) (r ^ m) (bandsWeight k ^ m) b

private theorem bandsLp_osc_step (hd : 2 ≤ d) (hq : 0 < q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) (θ K : ℝ) (hK : 0 ≤ K) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (z : ℕ → Metric.ball x (r * Real.exp (-(n : ℝ)))) (hz : DenseRange z)
    (hc : ∀ ω, Continuous (E n ω))
    (hpoint : ∀ i : ℕ, eLpNorm' (fun ω => bandsNorm (E i ω x)) q P ^ min 1 q ≤
      ENNReal.ofReal (d * Real.exp (θ * i * min 1 q)))
    (hunit : ∀ x₁ ρ, 0 < ρ →
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E 1 ω y - E 1 ω x₁)) x₁ ρ) q P ≤
        ENNReal.ofReal (K * ρ))
    (hprev : ∀ k < n, ∀ x₁,
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E k ω y)) x₁
        (r * Real.exp (-(k : ℝ)))) q P ^ min 1 q ≤ ENNReal.ofReal (b k * Real.exp (θ * k * min 1 q))) :
    eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E n ω y - E n ω x))
      x (r * Real.exp (-(n : ℝ)))) q P ^ min 1 q ≤
        ENNReal.ofReal ((∑ k ∈ Finset.range n,
          d * K ^ min 1 q * Real.exp (-(θ * min 1 q)) * bandsWeight k ^ min 1 q * b k) *
          (r ^ min 1 q * Real.exp (θ * n * min 1 q))) := by
  let m := min 1 q
  let L : ℝ := d * K ^ m * Real.exp (-(θ * m))
  let c (k : ℕ) : ℝ := L * bandsWeight k ^ m * b k * (r ^ m * Real.exp (θ * n * m))
  have hc0 (k : ℕ) : 0 ≤ c k := by
    have := hb k
    unfold c L bandsWeight
    positivity
  have he (ω : Ω) : bandsBallSup (fun y => bandsNorm (E n ω y - E n ω x))
        x (r * Real.exp (-(n : ℝ))) = ⨆ j, bandsNorm (E n ω (z j) - E n ω x) :=
    bandsBallSup_dense hz (bandsNorm_continuous.comp ((hc ω).sub continuous_const))
  simp_rw [he]
  refine (bandsLp_telescope_rpow_le hd hq hX hk hk0 hE n x (fun j => (z j).val)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (c (n - 1 - i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hin := Finset.mem_range.mp hi
      let k := n - 1 - i
      have hklt : k < n := by dsimp [k]; omega
      exact bandsLp_scaled_term hq hX hk hE hin x hr θ K hK
        (b k) (hb k) (fun j => (z j).val) (fun j => (z j).property)
        (hpoint i) hunit (hprev k hklt)
    _ = _ := by
      rw [Finset.sum_range_reflect (fun k => ENNReal.ofReal (c k)) n,
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hc0 k)]
      rw [Finset.sum_mul]

private theorem bandsWeight_rpow_summable {m : ℝ} (hm : 0 < m) :
    Summable (fun k : ℕ => bandsWeight k ^ m) := by
  have he : Real.exp (-m) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hm)
  convert (summable_geometric_of_lt_one (Real.exp_nonneg (-m)) he).mul_left (Real.exp (-m))
    using 1
  funext k
  rw [bandsWeight, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- The spatial supremum and oscillation have uniform powered moment bounds
for every positive order and bounded range of radius factors. -/
theorem bandsLp_ball_rpow_estimate (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hq : 0 < q)
    (hk₂ : SatisfiesK2 k₀ 1 φ) (β R : ℝ) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {hX : IsSepNoise P X σS2 σΩ2 k₀}
        {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      IsJointVersion hX β E → (∀ t ω, Continuous (E t ω)) →
      ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r ≤ R →
      let θ := β ^ 2 * tensorAExp d σS2 σΩ2 q / q
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E n ω y)) x (r * Real.exp (-(n : ℝ)))) q P ^ min 1 q ≤
        ENNReal.ofReal (B * Real.exp (θ * n * min 1 q)) ∧
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E n ω y - E n ω x))
        x (r * Real.exp (-(n : ℝ)))) q P ^ min 1 q ≤ ENNReal.ofReal (B * r ^ min 1 q * Real.exp (θ * n * min 1 q)) := by
  let θ := β ^ 2 * tensorAExp d σS2 σΩ2 q / q
  let m := min 1 q
  have hm : 0 < m := lt_min zero_lt_one hq
  let p := max 1 q
  have hp : 1 ≤ p := le_max_left _ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC, hunitRaw⟩ := Separable.lintegral_iSup_sepChaos_one_sub_le hk₂ σS2 σΩ2 β hp
  let K := C ^ (1 / p)
  have hK : 0 ≤ K := Real.rpow_nonneg hC _
  let L : ℝ := d * K ^ m * Real.exp (-(θ * m))
  have hL : 0 ≤ L := by unfold L; positivity
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let w (k : ℕ) := L * R ^ m * bandsWeight k ^ m
  have hw (k : ℕ) : 0 ≤ w k := by unfold w bandsWeight; positivity
  have hwSum : Summable w := (bandsWeight_rpow_summable hm).mul_left (L * R ^ m)
  let b (n : ℕ) : ℝ := d * ∏ k ∈ Finset.range n, (1 + w k)
  let B : ℝ := d * Real.exp (∑' k, w k)
  have hb (n : ℕ) : 0 ≤ b n :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun k _ => by have := hw k; positivity)
  have hbB (n : ℕ) : b n ≤ B := by
    refine mul_le_mul_of_nonneg_left ((Real.prod_one_add_le_exp_sum _ hw).trans
      (Real.exp_le_exp.mpr (hwSum.sum_le_tsum _ (fun k _ => hw k)))) (Nat.cast_nonneg _)
  have hb_eq (n : ℕ) : b n = d + ∑ k ∈ Finset.range n, w k * b k := by
    have hdiff (k : ℕ) : w k * b k = b (k + 1) - b k := by
      simp only [b, Finset.prod_range_succ]
      ring
    simp_rw [hdiff]
    rw [Finset.sum_range_sub b]
    simp [b]
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro Ω _ P _ X hX E hE hc n x r hr hrR
  let hk := SatisfiesK2.satisfiesK1 hd hk₂
  have hk0 := Kernel.k2_apply_zero hk₂
  have hunit (x₁ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ) :
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E 1 ω y - E 1 ω x₁)) x₁ ρ) q P ≤
        ENNReal.ofReal (K * ρ) := by
    let F (ω : Ω) := bandsBallSup (fun y => bandsNorm (E 1 ω y - E 1 ω x₁)) x₁ ρ
    have hF : Measurable F := by
      have : Nonempty (Metric.ball x₁ ρ) := ⟨⟨x₁, Metric.mem_ball_self hρ⟩⟩
      let z := TopologicalSpace.denseSeq (Metric.ball x₁ ρ)
      have he (ω : Ω) : F ω = ⨆ j, bandsNorm (E 1 ω (z j) - E 1 ω x₁) :=
        bandsBallSup_dense (TopologicalSpace.denseRange_denseSeq _)
          (bandsNorm_continuous.comp ((hc 1 ω).sub continuous_const))
      have hmeas (y : EuclideanSpace ℝ (Fin d)) : Measurable (fun ω => E 1 ω y) :=
        (hE.1 1).comp (measurable_id.prodMk measurable_const)
      let _ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
        inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
      rw [show F = _ from funext he]
      exact Measurable.iSup fun j => bandsNorm_continuous.measurable.comp
        ((hmeas (z j)).sub (hmeas x₁))
    refine (eLpNorm'_le_eLpNorm'_of_exponent_le (q := p) hq (le_max_right _ _) P
      hF.aestronglyMeasurable).trans ?_
    apply (bandsLp_le_iff hp0 _ _).2
    have hpow (A : Matrix (Fin d) (Fin d) ℝ) :
        bandsNorm A ^ p = ENNReal.ofReal (frobNorm A ^ p) :=
      ENNReal.ofReal_rpow_of_nonneg (frobNorm_nonneg _) hp0.le
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK hρ.le) hp0.le, Real.mul_rpow hK hρ.le]
    unfold K
    rw [← Real.rpow_mul hC, one_div_mul_cancel hp0.ne', Real.rpow_one]
    simp only [F, bandsBallSup_rpow hp0, hpow]
    exact hunitRaw hE (hc 1) x₁ ρ hρ
  have hpoint (i : ℕ) (x₁ : EuclideanSpace ℝ (Fin d)) :
      eLpNorm' (fun ω => bandsNorm (E i ω x₁)) q P ^ m ≤
        ENNReal.ofReal (d * Real.exp (θ * i * m)) := by
    simpa only [← Real.exp_mul, NNReal.coe_natCast, bandsNorm] using bandsLp_point_rpow_le hd hS hΩ hq hX hk hk0 hE i x₁
  let A (i : ℕ) := ∑ k ∈ Finset.range i, L * bandsWeight k ^ m * b k
  have hA (i : ℕ) : 0 ≤ A i := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (Real.exp_nonneg _) _)) (hb k)
  have hAr (i : ℕ) : A i * r ^ m ≤ b i - d := by
    rw [hb_eq i, add_sub_cancel_left, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hkr := Real.rpow_le_rpow hr.le hrR hm.le
    unfold w
    calc
      _ ≤ L * bandsWeight k ^ m * b k * R ^ m :=
        mul_le_mul_of_nonneg_left hkr
          (mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (Real.exp_nonneg _) _)) (hb k))
      _ = _ := by ring
  have hstep (i : ℕ) (x₁ : EuclideanSpace ℝ (Fin d))
      (hprev : ∀ k < i, ∀ x₂,
        eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E k ω y)) x₂
          (r * Real.exp (-(k : ℝ)))) q P ^ m ≤ ENNReal.ofReal (b k * Real.exp (θ * k * m))) :
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E i ω y - E i ω x₁))
        x₁ (r * Real.exp (-(i : ℝ)))) q P ^ m ≤
          ENNReal.ofReal (A i * (r ^ m * Real.exp (θ * i * m))) := by
    have : Nonempty (Metric.ball x₁ (r * Real.exp (-(i : ℝ)))) :=
      ⟨⟨x₁, Metric.mem_ball_self (mul_pos hr (Real.exp_pos _))⟩⟩
    let z := TopologicalSpace.denseSeq (Metric.ball x₁ (r * Real.exp (-(i : ℝ))))
    exact bandsLp_osc_step hd hq hX hk hk0 hE i x₁ hr θ K hK b hb z
      (TopologicalSpace.denseRange_denseSeq _) (hc i) (fun j => hpoint j x₁) hunit hprev
  have hsup (i : ℕ) (x₁ : EuclideanSpace ℝ (Fin d)) :
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E i ω y)) x₁
        (r * Real.exp (-(i : ℝ)))) q P ^ m ≤ ENNReal.ofReal (b i * Real.exp (θ * i * m)) := by
    induction i using Nat.strong_induction_on generalizing x₁ with
    | h i ih =>
      have : Nonempty (Metric.ball x₁ (r * Real.exp (-(i : ℝ)))) :=
        ⟨⟨x₁, Metric.mem_ball_self (mul_pos hr (Real.exp_pos _))⟩⟩
      let z := TopologicalSpace.denseSeq (Metric.ball x₁ (r * Real.exp (-(i : ℝ))))
      have hs := bandsLp_ball_le_add hq hX hE i x₁ _ z (TopologicalSpace.denseRange_denseSeq _) (hc i)
      refine hs.trans ((add_le_add (hpoint i x₁) (hstep i x₁ ih)).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (hA i) (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_le_mul_of_nonneg_right (hAr i) (Real.exp_nonneg (θ * i * m))]
  dsimp only
  refine ⟨(hsup n x).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hbB n) (Real.exp_nonneg _))), ?_⟩
  refine (hstep n x (fun k _ x₁ => hsup k x₁)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc B]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_nonneg _))
  have hAR : A n ≤ b n - d := by
    have hs : A n * R ^ m ≤ b n - d := by
      rw [hb_eq n, add_sub_cancel_left, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => le_of_eq (by unfold w; ring)
    exact (le_mul_of_one_le_right (hA n) (Real.one_le_rpow hR hm.le)).trans hs
  exact hAR.trans ((sub_le_self _ (Nat.cast_nonneg _)).trans (hbB n))

/-- The spatial supremum and oscillation have the same normalized bound at every
integer time, uniformly over the noise and its probability space. -/
theorem bandsLp_ball_estimate (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hq : 1 ≤ q)
    (hk₂ : SatisfiesK2 k₀ 1 φ) (β : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {hX : IsSepNoise P X σS2 σΩ2 k₀}
        {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      IsJointVersion hX β E → (∀ t ω, Continuous (E t ω)) →
      ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r ≤ 1 →
      let θ := β ^ 2 * tensorAExp d σS2 σΩ2 q / q
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E n ω y)) x (r * Real.exp (-(n : ℝ)))) q P ≤
        ENNReal.ofReal (B * Real.exp (θ * n)) ∧
      eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (E n ω y - E n ω x))
        x (r * Real.exp (-(n : ℝ)))) q P ≤ ENNReal.ofReal (B * r * Real.exp (θ * n)) := by
  simpa only [min_eq_left hq, ENNReal.rpow_one, Real.rpow_one, mul_one] using
    bandsLp_ball_rpow_estimate hd hS hΩ (zero_lt_one.trans_le hq) hk₂ β 1 le_rfl

end MatrixChaos.Energy
