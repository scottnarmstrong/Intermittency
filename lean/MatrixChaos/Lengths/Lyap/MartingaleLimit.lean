module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort

/-! # Sublinear path growth from a linear martingale second moment -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Lengths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

private theorem lyapFinite_max_tail {f : ℝ≥0 → Ω → ℝ} (hf : Submartingale f 𝓕 P)
    (hn : 0 ≤ f) {T ε : ℝ≥0} (D : Finset ℝ≥0) (hD : ∀ s ∈ D, s ≤ T) :
    (ε : ℝ≥0∞) * P {ω | ∃ s ∈ D, (ε : ℝ) < f s ω} ≤
      ENNReal.ofReal (∫ ω, f T ω ∂P) := by
  let U := insert T D
  have hU : U.Nonempty := ⟨T, Finset.mem_insert_self _ _⟩
  let n := U.card - 1
  have hcard : U.card = n + 1 := by have := Finset.card_pos.mpr hU; dsimp [n]; omega
  let e := U.orderIsoOfFin hcard
  let τ (j : ℕ) := (e ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩).val
  have hτ : Monotone τ := fun _ _ h => e.monotone (min_le_min_right _ h)
  have hT : τ n = T := by
    have hmax : U.max' hU = T := le_antisymm
      (Finset.max'_le U hU T fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact le_rfl
        · exact hD s hs)
      (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    have hlast := Finset.orderEmbOfFin_last hcard (Nat.succ_pos n)
    simpa [τ, e, Finset.coe_orderIsoOfFin_apply] using hlast.trans hmax
  let 𝒢 : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun j => 𝓕 (τ j), fun _ _ h => 𝓕.mono (hτ h), fun j => 𝓕.le (τ j)⟩
  have hg : Submartingale (fun j => f (τ j)) 𝒢 P :=
    ⟨fun j => hf.stronglyMeasurable _, fun _ _ h => hf.ae_le_condExp (hτ h),
      fun j => hf.integrable _⟩
  refine (mul_le_mul_right (measure_mono ?_) _).trans
    ((maximal_ineq hg (fun j => hn (τ j)) n).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨s, hs, hω⟩
    let j := e.symm ⟨s, Finset.mem_insert_of_mem hs⟩
    have hj : τ j.val = s := by
      have hj' : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      simpa only [τ, min_eq_left hj'] using congrArg Subtype.val
        (e.apply_symm_apply ⟨s, Finset.mem_insert_of_mem hs⟩)
    have hmax := Finset.le_sup'
      (s := Finset.range (n + 1)) (fun j => f (τ j) ω) (Finset.mem_range.mpr j.isLt)
    exact hω.le.trans (hj ▸ hmax)
  · rw [← hT]
    exact setIntegral_le_integral (hf.integrable _) (ae_of_all _ (hn _))

private theorem lyapContinuous_max_tail {f : ℝ≥0 → Ω → ℝ} (hf : Submartingale f 𝓕 P)
    (hn : 0 ≤ f) (hc : ∀ ω, Continuous fun t => f t ω) (T ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ s ≤ T, (ε : ℝ) < f s ω} ≤
      ENNReal.ofReal (∫ ω, f T ω ∂P) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  obtain ⟨u, rfl⟩ := hDc.exists_eq_range hDd.nonempty
  let E (n : ℕ) := (Finset.range n).image (fun j => min (u j) T)
  let B (n : ℕ) := {ω | ∃ s ∈ E n, (ε : ℝ) < f s ω}
  have hmono : Monotone B := fun i j hij ω ⟨s, hs, hω⟩ =>
    ⟨s, Finset.image_subset_image (Finset.range_subset_range.mpr hij) hs, hω⟩
  have hEq : {ω | ∃ s ≤ T, (ε : ℝ) < f s ω} = ⋃ n, B n := by
    ext ω
    constructor
    · intro hω
      by_contra hnω
      have hclosed : IsClosed {s | f (min s T) ω ≤ (ε : ℝ)} :=
        isClosed_le ((hc ω).comp (continuous_id.min continuous_const)) continuous_const
      have hDle : range u ⊆ {s | f (min s T) ω ≤ (ε : ℝ)} := by
        rintro _ ⟨j, rfl⟩
        change f (min (u j) T) ω ≤ (ε : ℝ)
        apply le_of_not_gt
        intro hj
        exact hnω (mem_iUnion.mpr ⟨j + 1, min (u j) T,
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self j)), hj⟩)
      obtain ⟨s, hs, hlt⟩ := hω
      have hmem : s ∈ {s | f (min s T) ω ≤ (ε : ℝ)} :=
        closure_minimal hDle hclosed (hDd s)
      exact hlt.not_ge (by simpa only [mem_ofPred_eq, min_eq_left hs] using hmem)
    · intro hω
      obtain ⟨n, s, hs, hlt⟩ := mem_iUnion.mp hω
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨_, min_le_right _ _, hlt⟩
  rw [hEq, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => lyapFinite_max_tail hf hn (E n) (fun s hs => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact min_le_right _ _)

private theorem lyapSquare_submartingale {N : ℝ≥0 → Ω → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hN : Martingale (fun t ω => N t ω ^ 2 - b * t) 𝓕 P) :
    Submartingale (fun t ω => N t ω ^ 2) 𝓕 P := by
  have hE (t : ℝ≥0) : (fun ω => N t ω ^ 2) =
      fun ω => (N t ω ^ 2 - b * t) + b * t := by ext ω; ring
  apply submartingale_of_setIntegral_le
  · intro t
    change StronglyMeasurable[𝓕 t] (fun ω => N t ω ^ 2)
    rw [hE t]
    exact (hN.stronglyMeasurable t).add stronglyMeasurable_const
  · intro t
    rw [hE t]
    exact (hN.integrable t).add (integrable_const _)
  · intro s t hst A hA
    rw [hE s, hE t,
      integral_add (hN.integrable s).integrableOn (integrable_const (b * (s : ℝ))).integrableOn,
      integral_add (hN.integrable t).integrableOn (integrable_const (b * (t : ℝ))).integrableOn]
    rw [hN.setIntegral_eq hst hA]
    have hst' : (s : ℝ) ≤ t := hst
    exact add_le_add le_rfl (setIntegral_mono (μ := P) (integrable_const (b * (s : ℝ))).integrableOn
      (integrable_const (b * (t : ℝ))).integrableOn (fun _ => mul_le_mul_of_nonneg_left hst' hb))

/-- A continuous process with martingale square compensated by a linear drift
grows sublinearly almost surely. -/
theorem lyapAe_tendsto_inv_mul_of_square_martingale {N : ℝ≥0 → Ω → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hN : Martingale (fun t ω => N t ω ^ 2 - b * t) 𝓕 P)
    (hc : ∀ ω, Continuous fun t => N t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * N t ω) atTop (𝓝 0) := by
  let f (t : ℝ≥0) (ω : Ω) := N t ω ^ 2
  have hf : Submartingale f 𝓕 P := lyapSquare_submartingale hb hN
  let C := ∫ ω, f 0 ω ∂P
  have hC : 0 ≤ C := integral_nonneg fun ω => sq_nonneg (N 0 ω)
  have hmean (t : ℝ≥0) : (∫ ω, f t ω ∂P) = C + b * t := by
    have h := hN.setIntegral_eq (zero_le : 0 ≤ t) (s := univ) MeasurableSet.univ
    change (∫ ω in univ, f 0 ω - b * (↑(0 : ℝ≥0) : ℝ) ∂P) =
      ∫ ω in univ, f t ω - b * (t : ℝ) ∂P at h
    simp only [NNReal.coe_zero, mul_zero, sub_zero, setIntegral_univ] at h
    rw [integral_sub (hf.integrable t) (integrable_const _)] at h
    simpa [C] using (eq_sub_iff_add_eq.mp h).symm
  -- On [8^n, 8^(n+1)], an amplitude threshold of 4^n makes both
  -- the normalized amplitude and the tail bound decay geometrically.
  let D (n : ℕ) := {ω | ∃ t ≤ (8 : ℝ≥0) ^ (n + 1), ((16 : ℝ≥0) ^ n : ℝ) < f t ω}
  have hD (n : ℕ) : P (D n) ≤ ENNReal.ofReal (C + 8 * b) * (2⁻¹ : ℝ≥0∞) ^ n := by
    have h := lyapContinuous_max_tail hf (fun t ω => sq_nonneg (N t ω))
      (fun ω => (hc ω).pow 2) (8 ^ (n + 1)) (16 ^ n)
    rw [hmean] at h
    change ((16 : ℝ≥0∞) ^ n) * P (D n) ≤ _ at h
    have hbound : C + b * (↑((8 : ℝ≥0) ^ (n + 1)) : ℝ) ≤
        (C + 8 * b) * (8 : ℝ) ^ n := by
      have hCn := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := n)) hC
      push_cast
      rw [pow_succ]
      nlinarith only [hCn]
    calc
      P (D n) = ((16 : ℝ≥0∞) ^ n)⁻¹ * (((16 : ℝ≥0∞) ^ n) * P (D n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
      _ ≤ ((16 : ℝ≥0∞) ^ n)⁻¹ * ENNReal.ofReal ((C + 8 * b) * (8 : ℝ) ^ n) :=
        mul_le_mul_right (h.trans (ENNReal.ofReal_le_ofReal hbound)) _
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num
        rw [mul_left_comm, ENNReal.inv_pow, ← mul_pow]
        congr 2
        rw [← ENNReal.div_eq_inv_mul]
        change (((8 : ℝ≥0) : ℝ≥0∞) / ((16 : ℝ≥0) : ℝ≥0∞)) = 2⁻¹
        rw [← ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0), ← ENNReal.coe_inv_two]
        exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (by norm_num)
  have hfinite : ∑' n, P (D n) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hD)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    finiteness
  filter_upwards [ae_finite_setOfPred_mem hfinite] with ω hω
  obtain ⟨m, hm⟩ := hω.bddAbove
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_nhds] at hpow ⊢
  intro ε hε
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hpow ε hε)
  apply eventually_atTop.mpr
  refine ⟨8 ^ (max (m + 1) r), fun t ht => ?_⟩
  have ht1 : (1 : ℝ≥0) ≤ t := (one_le_pow₀ (by norm_num)).trans ht
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ht1 (by norm_num : (1 : ℝ≥0) < 8)
  have hnr : max (m + 1) r ≤ n := Nat.le_of_lt_succ <|
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ≥0) < 8)).lt_iff_lt.mp (ht.trans_lt hn')
  have hout : ω ∉ D n := fun hmem => (Nat.not_succ_le_self m) ((le_max_left _ _).trans
    (hnr.trans (hm hmem)))
  have hsquare : N t ω ^ 2 ≤ ((16 : ℝ≥0) ^ n : ℝ) :=
    le_of_not_gt fun hgt => hout ⟨t, hn'.le, hgt⟩
  have hNabs : |N t ω| ≤ (4 : ℝ) ^ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, ← pow_mul, Nat.mul_comm, pow_mul]
    exact_mod_cast hsquare
  have htpos : 0 < (t : ℝ) := zero_lt_one.trans_le ht1
  have hnreal : (8 : ℝ) ^ n ≤ (t : ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr htpos.le)]
  calc
    (t : ℝ)⁻¹ * |N t ω| ≤ ((8 : ℝ) ^ n)⁻¹ * (4 : ℝ) ^ n :=
      mul_le_mul (inv_anti₀ (by positivity) hnreal) hNabs (abs_nonneg _) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ n := by rw [← inv_pow, ← mul_pow]; norm_num
    _ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ)⁻¹) ^ n)] using
        hr n ((le_max_right _ _).trans hnr)

end MatrixChaos.Lengths
