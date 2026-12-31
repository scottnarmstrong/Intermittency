module

public import MatrixChaos.Frozen.Defs.lowerPartitionRate
public import MatrixChaos.Frozen.cubeCells_nonempty
public import MatrixChaos.Frozen.cubeCells_measurableSet
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MatrixChaos.Frozen.Defs.openCube
import MatrixChaos.Common.Partition.Cells
import MatrixChaos.Common.Partition.Scales
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A lower bound on partition rates from the expected partition sums. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace MatrixChaos

private theorem energyLimit_triadic_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ≥0∞} (hZ : ∀ᶠ n in atTop, AEMeasurable (Z n) P)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) {a b : ℝ} (hab : a < b)
    (hmean : ∀ᶠ n in atTop, (∫⁻ ω, Z n ω ∂P) ≤ C * (3 : ℝ≥0∞) ^ (-(n : ℝ) * b)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Z n ω ≤ (3 : ℝ≥0∞) ^ (-(n : ℝ) * a) := by
  let R (n : ℕ) := (3 : ℝ≥0∞) ^ (-(n : ℝ) * a)
  let r := (3 : ℝ≥0∞) ^ (a - b)
  have hr : r < 1 := by
    unfold r
    rw [← (show (3 : ℝ≥0∞) ^ (0 : ℝ) = 1 from ENNReal.rpow_zero)]
    exact ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by simp) (sub_neg.2 hab)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hZ.and hmean)
  let S (n : ℕ) := {ω | N ≤ n ∧ R n ≤ Z n ω}
  have hS (n : ℕ) : P (S n) ≤ C * r ^ n := by
    by_cases hn : N ≤ n
    · have hset : S n = {ω | R n ≤ Z n ω} := by simp [S, hn]
      rw [hset]
      have hR₀ : R n ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by simp)).ne'
      have hRtop : R n ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp)
      refine (meas_ge_le_lintegral_div (hN n hn).1 hR₀ hRtop).trans ?_
      apply (ENNReal.div_le_iff_le_mul (Or.inl hR₀) (Or.inl hRtop)).2
      refine (hN n hn).2.trans_eq ?_
      rw [mul_assoc]
      congr 1
      unfold r R
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ (by norm_num) (by simp)]
      congr 1
      ring
    · simp [S, hn]
  have ht : ∑' n, P (S n) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hS)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')
  filter_upwards [ae_eventually_notMem ht] with ω hω
  exact (hω.and (eventually_ge_atTop N)).mono fun n ⟨hn, hnN⟩ =>
    (lt_of_not_ge fun h => hn ⟨hnN, h⟩).le

private theorem energyLimit_ae_lowerPartitionRate_of_mean {Ω V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] {P : Measure Ω} (μ : Ω → Measure V)
    {q : ℝ} (hq : q ≠ 0) (𝒬 : ℕ → Finset (Set V))
    (h𝒬 : ∀ N, 1 ≤ N → (𝒬 N).Nonempty)
    (hBorel : ∀ N, 1 ≤ N → ∀ Q ∈ 𝒬 N, MeasurableSet Q)
    (hmeas : ∀ᶠ N in atTop, AEMeasurable (fun ω => ∑ Q ∈ 𝒬 N, μ ω Q ^ q) P)
    (τ : ℝ) (hmean : ∀ b < τ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N in atTop,
      (∫⁻ ω, ∑ Q ∈ 𝒬 N, μ ω Q ^ q ∂P) ≤ C * (3 : ℝ≥0∞) ^ (-(N : ℝ) * b)) :
    ∀ᵐ ω ∂P, (τ : EReal) ≤ lowerPartitionRate (μ ω) q 𝒬 hq 1 (by decide) h𝒬 hBorel := by
  let Z (n : ℕ) (ω : Ω) := ∑ Q ∈ 𝒬 (n + 1), μ ω Q ^ q
  have hf (u : {a : ℚ // (a : ℝ) < τ}) :
      ∀ᵐ ω ∂P, (↑(u.1 : ℝ) : EReal) ≤
        lowerPartitionRate (μ ω) q 𝒬 hq 1 (by decide) h𝒬 hBorel := by
    obtain ⟨b, hab, hb⟩ := exists_between u.2
    obtain ⟨C, hC, hmean⟩ := hmean b hb
    let D := C * (3 : ℝ≥0∞) ^ (-b)
    have hD : D ≠ ⊤ := ENNReal.mul_ne_top hC
      (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp))
    have hZ : ∀ᶠ n : ℕ in atTop, (∫⁻ ω, Z n ω ∂P) ≤ D * (3 : ℝ≥0∞) ^ (-(n : ℝ) * b) := by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hmean] with n hn
      refine hn.trans_eq ?_
      unfold D
      rw [mul_assoc, ← ENNReal.rpow_add _ _ (by norm_num) (by simp)]
      congr 2
      push_cast
      ring
    obtain ⟨a', ha', ha'b⟩ := exists_between hab
    filter_upwards [energyLimit_triadic_tail ((tendsto_add_atTop_nat 1).eventually hmeas) hD ha'b hZ] with ω hω
    unfold lowerPartitionRate
    apply le_liminf_of_le (by isBoundedDefault)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ (a' - (u.1 : ℝ)) * N ≥ |(u.1 : ℝ)| := by
      obtain ⟨n, hn⟩ := exists_nat_gt (|(u.1 : ℝ)| / (a' - (u.1 : ℝ)))
      refine ⟨n + 1, by omega, ?_⟩
      have hh := (div_lt_iff₀ (sub_pos.2 ha')).1 hn
      push_cast
      linarith
    filter_upwards [hω, eventually_ge_atTop N] with n hn hnN
    apply (le_partitionExponent_iff (μ ω) _ (by omega) hq _ _ (u.1 : ℝ)).2
    refine hn.trans (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hmul := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ n by exact_mod_cast hnN)
      (sub_nonneg.2 ha'.le)
    push_cast
    linarith [hN.2, le_abs_self (u.1 : ℝ), neg_le_abs (u.1 : ℝ)]
  filter_upwards [ae_all_iff.2 hf] with ω hω
  by_contra! hlt
  obtain ⟨b, hb, hbτ⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨u, hbu, huτ⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hbτ)
  exact (hb.trans (EReal.coe_lt_coe_iff.mpr hbu)).not_ge (hω ⟨u, huτ⟩)

private theorem energyLimit_partition_sum_le_of_between {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (Q : Finset (Set V)) {p q r : ℝ} (hp : p ≤ q) (hr : q ≤ r) :
    (∑ A ∈ Q, μ A ^ q) ≤ (∑ A ∈ Q, μ A ^ p) + ∑ A ∈ Q, μ A ^ r := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ => ?_
  rcases le_total (μ A) 1 with h | h
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge h hp).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hr).trans le_add_self

private theorem energyLimit_ae_lowerPartitionRate_of_rational_mean {Ω V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] {P : Measure Ω} (μ : Ω → Measure V)
    (𝒬 : ℕ → Finset (Set V)) (h𝒬 : ∀ N, 1 ≤ N → (𝒬 N).Nonempty)
    (hBorel : ∀ N, 1 ≤ N → ∀ Q ∈ 𝒬 N, MeasurableSet Q)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0 : ℝ) ∉ I) {τ : ℝ → ℝ} (hτ : ContinuousOn τ I)
    (hmeas : ∀ u : ℚ, (u : ℝ) ∈ I → ∀ᶠ N in atTop,
      AEMeasurable (fun ω => ∑ Q ∈ 𝒬 N, μ ω Q ^ (u : ℝ)) P)
    (hmean : ∀ u : ℚ, (u : ℝ) ∈ I → ∀ b < τ u,
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N in atTop,
        (∫⁻ ω, ∑ Q ∈ 𝒬 N, μ ω Q ^ (u : ℝ) ∂P) ≤ C * (3 : ℝ≥0∞) ^ (-(N : ℝ) * b)) :
    ∀ᵐ ω ∂P, ∀ q ∈ I, ∀ (hq : q ≠ 0),
      (τ q : EReal) ≤ lowerPartitionRate (μ ω) q 𝒬 hq 1 (by decide) h𝒬 hBorel := by
  have hne {q : ℝ} (hq : q ∈ I) : q ≠ 0 := fun h => hI0 (h ▸ hq)
  have he (u : {u : ℚ // (u : ℝ) ∈ I}) :
      ∀ᵐ ω ∂P, (τ u.1 : EReal) ≤
        lowerPartitionRate (μ ω) u.1 𝒬 (hne u.2) 1 (by decide) h𝒬 hBorel :=
    energyLimit_ae_lowerPartitionRate_of_mean μ (hne u.2) 𝒬 h𝒬 hBorel
      (hmeas u.1 u.2) _ (hmean u.1 u.2)
  filter_upwards [ae_all_iff.2 he] with ω hω
  intro q hq hq0
  by_contra! hlt
  obtain ⟨a, ha, haq⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨b, hab, hbq⟩ := exists_between (EReal.coe_lt_coe_iff.mp haq)
  let J := I ∩ τ ⁻¹' Ioi b
  have hJ : IsOpen J := hτ.isOpen_inter_preimage hI isOpen_Ioi
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ q ⟨hq, hbq⟩
  obtain ⟨u, hlu, huq⟩ := exists_rat_btwn (show q - ε < q by linarith)
  obtain ⟨w, hqw, hwu⟩ := exists_rat_btwn (show q < q + ε by linarith)
  have hu : (u : ℝ) ∈ J := hεJ (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  have hw : (w : ℝ) ∈ J := hεJ (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  have hl (v : {u : ℚ // (u : ℝ) ∈ J}) :
      ∀ᶠ n : ℕ in atTop, (∑ Q ∈ 𝒬 (n + 1), μ ω Q ^ (v.1 : ℝ)) ≤
        (3 : ℝ≥0∞) ^ (-((n + 1 : ℕ) : ℝ) * b) := by
    have hv : (v.1 : ℝ) ∈ I := v.2.1
    have hvb : (b : EReal) < lowerPartitionRate (μ ω) v.1 𝒬 (hne hv) 1 (by decide) h𝒬 hBorel :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr v.2.2) (hω ⟨v.1, hv⟩)
    exact (eventually_lt_of_lt_liminf hvb).mono fun n hn =>
      (le_partitionExponent_iff (μ ω) _ (by omega) (hne hv) _ _ b).1 hn.le
  have ht : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (b - a) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (b - a))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN' := (div_lt_iff₀ (sub_pos.2 hab)).1 hN
    exact hN'.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show N ≤ n + 1 by omega)) (sub_nonneg.2 hab.le))
  have hr : (a : EReal) ≤ lowerPartitionRate (μ ω) q 𝒬 hq0 1 (by decide) h𝒬 hBorel := by
    unfold lowerPartitionRate
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hl ⟨u, hu⟩, hl ⟨w, hw⟩, ht] with n hnu hnw hnb
    apply (le_partitionExponent_iff (μ ω) _ (by omega) hq0 _ _ a).2
    refine (energyLimit_partition_sum_le_of_between _ _ huq.le hqw.le).trans ?_
    refine (add_le_add hnu hnw).trans ?_
    rw [← two_mul]
    refine (mul_le_mul' (show (2 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) ^ (1 : ℝ) by norm_num) le_rfl).trans ?_
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by simp)]
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  exact ha.not_ge hr

private theorem energyLimit_singleton_null_of_partitionRate {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (𝒬 : ℕ → Finset (Set V)) {x : V}
    (hx : ∀ n, 1 ≤ n → ∃ Q ∈ 𝒬 n, x ∈ Q)
    (h𝒬 : ∀ N, 1 ≤ N → (𝒬 N).Nonempty)
    (hBorel : ∀ N, 1 ≤ N → ∀ Q ∈ 𝒬 N, MeasurableSet Q)
    {q : ℝ} (hq : 0 < q)
    (hr : 0 < lowerPartitionRate μ q 𝒬 hq.ne' 1 (by decide) h𝒬 hBorel) : μ {x} = 0 := by
  obtain ⟨b, hb0, hb⟩ := EReal.exists_between_coe_real hr
  have hb' : (0 : ℝ) < b := EReal.coe_pos.1 hb0
  have hlim : Tendsto (fun n : ℕ => (3 : ℝ≥0∞) ^ (-((n + 1 : ℕ) : ℝ) * b)) atTop (𝓝 0) := by
    have hg := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.rpow_lt_one_of_one_lt_of_neg (x := 3) (by norm_num) (neg_neg_of_pos hb'))
    refine (hg.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, neg_mul, neg_mul, mul_comm b]
  have hz : μ {x} ^ q ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_lt_of_lt_liminf hb] with n hn
    obtain ⟨Q, hQ, hxQ⟩ := hx (n + 1) (by omega)
    exact ((ENNReal.rpow_le_rpow (measure_mono (singleton_subset_iff.2 hxQ)) hq.le).trans
      (Finset.single_le_sum (f := fun A => μ A ^ q) (fun _ _ => zero_le) hQ)).trans
        ((le_partitionExponent_iff μ _ (by omega) hq.ne' _ _ b).1 hn.le)
  by_contra hm
  exact (ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr hm) (by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos hq] at hz
    simp at hz)).not_ge hz

private theorem energyLimit_triadic_cell_in_open {d : ℕ} (hd : 0 < d)
    {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hx : x ∈ openCube a r hr)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hxV : x ∈ V) (N : ℕ) :
    ∃ n ≥ N, ∃ Q ∈ cubeCells a r hr n, x ∈ Q ∧ Q ⊆ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x hxV
  let R : ℝ := 3 * Real.sqrt d * r
  have hlim : Tendsto (fun n : ℕ => 3 * Real.sqrt d * (r / 3 ^ n)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ (3 : ℝ)⁻¹ by positivity)
      (show (3 : ℝ)⁻¹ < 1 by norm_num)).const_mul R
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [inv_pow, div_eq_mul_inv]
    unfold R
    ring
  obtain ⟨n, hn, hnε⟩ := (eventually_ge_atTop N).and
    (hlim.eventually (eventually_lt_nhds hε)) |>.exists
  obtain ⟨Q, hQ, hxQ, hQV⟩ := exists_cubeCells_mem_subset_ball hr hd n hx
  exact ⟨n, hn, Q, hQ, hxQ, hQV.trans ((Metric.ball_subset_ball hnε.le).trans hεV)⟩

/-- On a countable cover by open cubes, the partition-sum estimates imply the simultaneous
rate bounds, absence of atoms, and positive mass on every nonempty open set. -/
theorem energyLimit_ae_cube_partition_consequences {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 0 < d)
    (μ : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (𝒰 : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (h𝒰 : 𝒰.Countable)
    (hpos : ∀ U ∈ 𝒰, 0 < U.2) (hcover : (⋃ U : 𝒰, openCube U.1.1 U.1.2 (hpos U.1 U.2)) = univ)
    {I : Set ℝ} (hI : IsOpen I) (hI0 : (0 : ℝ) ∉ I) {τ : ℝ → ℝ} (hτ : ContinuousOn τ I)
    {p : ℝ} (hp : 0 < p) (hpI : p ∈ I) (hτp : 0 < τ p)
    {u : ℚ} (hu : (u : ℝ) < 0) (huI : (u : ℝ) ∈ I)
    (hmeas : ∀ U (hU : U ∈ 𝒰), ∀ v : ℚ, (v : ℝ) ∈ I → ∀ᶠ N in atTop,
      AEMeasurable (fun ω => ∑ Q ∈ cubeCells U.1 U.2 (hpos U hU) N, μ ω Q ^ (v : ℝ)) P)
    (hmean : ∀ U (hU : U ∈ 𝒰), ∀ v : ℚ, (v : ℝ) ∈ I → ∀ b < τ v,
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N in atTop,
        (∫⁻ ω, ∑ Q ∈ cubeCells U.1 U.2 (hpos U hU) N, μ ω Q ^ (v : ℝ) ∂P) ≤
          C * (3 : ℝ≥0∞) ^ (-(N : ℝ) * b)) :
    ∀ᵐ ω ∂P,
      (∀ U (hU : U ∈ 𝒰), ∀ q ∈ I, ∀ (hq : q ≠ 0),
        (τ q : EReal) ≤ lowerPartitionRate (μ ω) q (cubeCells U.1 U.2 (hpos U hU)) hq 1 (by decide)
          (fun N _ => cubeCells_nonempty U.1 U.2 (hpos U hU) N)
          (fun N _ => cubeCells_measurableSet U.1 U.2 (hpos U hU) N)) ∧
      (∀ x, μ ω {x} = 0) ∧
      ∀ V, IsOpen V → V.Nonempty → 0 < μ ω V := by
  have := h𝒰.to_subtype
  let cells (U : 𝒰) := cubeCells U.1.1 U.1.2 (hpos U.1 U.2)
  have hnonempty (U : 𝒰) (N : ℕ) : (cells U N).Nonempty :=
    cubeCells_nonempty U.1.1 U.1.2 (hpos U.1 U.2) N
  have hBorel (U : 𝒰) (N : ℕ) : ∀ Q ∈ cells U N, MeasurableSet Q :=
    cubeCells_measurableSet U.1.1 U.1.2 (hpos U.1 U.2) N
  have hrate (U : 𝒰) := energyLimit_ae_lowerPartitionRate_of_rational_mean μ (cells U)
    (fun N _ => hnonempty U N) (fun N _ => hBorel U N) hI hI0 hτ (hmeas U.1 U.2) (hmean U.1 U.2)
  have hmass (U : 𝒰) : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∀ Q ∈ cells U N, 0 < μ ω Q := by
    obtain ⟨C, hC, hC'⟩ := hmean U.1 U.2 u huI (τ u - 1) (sub_lt_self _ zero_lt_one)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hmeas U.1 U.2 u huI).and hC')
    have hN (N : ℕ) : ∀ᵐ ω ∂P, N₀ ≤ N → ∀ Q ∈ cells U N, 0 < μ ω Q := by
      by_cases hN : N₀ ≤ N
      · obtain ⟨hmeasN, hbound⟩ := hN₀ N hN
        have hfin : (∫⁻ ω, ∑ Q ∈ cells U N, μ ω Q ^ (u : ℝ) ∂P) < ⊤ :=
          hbound.trans_lt (ENNReal.mul_lt_top hC.lt_top
            (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp)).lt_top)
        filter_upwards [ae_lt_top' hmeasN hfin.ne] with ω hω
        intro _ Q hQ
        by_contra! h
        have hzero : μ ω Q = 0 := bot_unique h
        have hs := Finset.single_le_sum (f := fun A => μ ω A ^ (u : ℝ))
          (fun _ _ => zero_le) hQ
        rw [hzero, ENNReal.zero_rpow_of_neg hu] at hs
        exact hω.not_ge hs
      · exact ae_of_all _ fun _ h => (hN h).elim
    exact (ae_all_iff.2 hN).mono fun _ hω => eventually_atTop.2 ⟨N₀, hω⟩
  have hmem (x : EuclideanSpace ℝ (Fin d)) : ∃ U : 𝒰, x ∈ openCube U.1.1 U.1.2 (hpos U.1 U.2) :=
    mem_iUnion.1 (hcover ▸ mem_univ x)
  filter_upwards [ae_all_iff.2 hrate, ae_all_iff.2 hmass] with ω hr hm
  refine ⟨fun U hU => hr ⟨U, hU⟩, ?_, ?_⟩
  · intro x
    obtain ⟨U, hx⟩ := hmem x
    have hx' (N : ℕ) (_ : 1 ≤ N) : ∃ Q ∈ cells U N, x ∈ Q := by
      obtain ⟨Q, hQ, hxQ, _⟩ := exists_cubeCells_mem_subset_ball (hpos U.1 U.2) hd N hx
      exact ⟨Q, hQ, hxQ⟩
    exact energyLimit_singleton_null_of_partitionRate (μ ω) (cells U) hx'
      (fun N _ => hnonempty U N) (fun N _ => hBorel U N) hp
      ((EReal.coe_pos.2 hτp).trans_le (hr U p hpI hp.ne'))
  · intro V hV hVne
    obtain ⟨x, hx⟩ := hVne
    obtain ⟨U, hxU⟩ := hmem x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hm U)
    obtain ⟨n, hn, Q, hQ, _, hQV⟩ :=
      energyLimit_triadic_cell_in_open hd (hpos U.1 U.2) hxU hV hx N
    exact (hN n hn Q hQ).trans_le (measure_mono hQV)

end MatrixChaos
