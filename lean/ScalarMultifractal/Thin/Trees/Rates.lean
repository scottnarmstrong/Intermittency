module

public import AnomalousScaling.Frozen.Defs.cube
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import ScalarMultifractal.Frozen.Defs.maxCellExponent
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
import MatrixChaos.Common.Partition.Scales
import ScalarMultifractal.Cells.Family

/-! # Rates from cells of comparable masses (Lemma 9.11, (b) and (c))

Source: `sections/09-thin.tex:130`. Suppose that for `N` large there are at least `a 3^{sN}` cells of
scale `-N` in `A_*` whose masses are comparable to `3^{-αN}`. Then `T̄(q; μ, A_*) ≤ qα - s` for `q ≠ 0`,
`liminf_N s_N(μ, A_*) ≥ α`, and the proportion of the cells of mass less than `3^{-AN}`, `A < α`, has a
lower rate at least `s - d`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- A constant is absorbed by an exponential of the scale. -/
theorem eventually_rpow_le_const_mul {c : ℝ} (hc : 0 < c) {s t : ℝ} (h : t < s) :
    ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ (t * ((N : ℝ) + 2)) ≤ c * (3 : ℝ) ^ (s * ((N : ℝ) + 2)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (3 : ℝ) ^ (-(s - t) * ((N : ℝ) + 2))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      ((tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
        (neg_lt_zero.2 (sub_pos.2 h)))
  filter_upwards [h1.eventually (eventually_le_nhds hc)] with N hN
  calc (3 : ℝ) ^ (t * ((N : ℝ) + 2)) =
        (3 : ℝ) ^ (-(s - t) * ((N : ℝ) + 2)) * (3 : ℝ) ^ (s * ((N : ℝ) + 2)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ _ := by gcongr

variable {μ : Measure (Vec d)} {α s a c C : ℝ}

/-- **The partition exponents.** -/
theorem limsup_partitionExponent_le (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hsel : ∀ᶠ N : ℕ in atTop, ∃ F ⊆ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
      a * (3 : ℝ) ^ (s * ((N : ℝ) + 2)) ≤ F.card ∧
      ∀ Q ∈ F, ENNReal.ofReal (c * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2)))) ≤ μ Q ∧
        μ Q ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2))))) {q : ℝ} (hq : q ≠ 0) :
    limsup (fun N : ℕ ↦ partitionExponent μ q (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2)
      (by omega) hq (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop ≤
      ((q * α - s : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ limsup_le_of_le (by isBoundedDefault) ?_
  have ht' : -t < s - q * α := by linarith [EReal.coe_lt_coe_iff.1 ht]
  have hm : 0 < min (c ^ q) (C ^ q) := by positivity
  filter_upwards [hsel, eventually_rpow_le_const_mul (mul_pos ha hm) ht'] with N ⟨F, hF, hcard, hmass⟩ hN
  rw [partitionExponent_le_iff]
  have h1 (Q : Set (Vec d)) (hQ : Q ∈ F) :
      ENNReal.ofReal (min (c ^ q) (C ^ q) * (3 : ℝ) ^ (-(q * α) * ((N : ℝ) + 2))) ≤ μ Q ^ q := by
    have e (u : ℝ) (hu : 0 < u) : ENNReal.ofReal (u * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2)))) ^ q =
        ENNReal.ofReal (u ^ q * (3 : ℝ) ^ (-(q * α) * ((N : ℝ) + 2))) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hu.le (by positivity),
        ← Real.rpow_mul (by norm_num)]
      congr 3
      ring
    obtain hq' | hq' := le_total 0 q
    · refine le_trans ?_ (ENNReal.rpow_le_rpow (hmass Q hQ).1 hq')
      rw [e c hc]
      gcongr
      exact min_le_left _ _
    · refine le_trans ?_ (show ENNReal.ofReal (C * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2)))) ^ q ≤ μ Q ^ q by
        have h := ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (hmass Q hQ).2 (neg_nonneg.2 hq'))
        rwa [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at h)
      rw [e C hC]
      gcongr
      exact min_le_right _ _
  calc (3 : ℝ≥0∞) ^ (-((N + 2 : ℕ) : ℝ) * t) = ENNReal.ofReal ((3 : ℝ) ^ (-t * ((N : ℝ) + 2))) := by
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        congr 1
        push_cast
        ring
    _ ≤ ENNReal.ofReal (F.card * (min (c ^ q) (C ^ q) * (3 : ℝ) ^ (-(q * α) * ((N : ℝ) + 2)))) := by
        refine ENNReal.ofReal_le_ofReal (hN.trans ?_)
        calc _ = a * (3 : ℝ) ^ (s * ((N : ℝ) + 2)) *
              (min (c ^ q) (C ^ q) * (3 : ℝ) ^ (-(q * α) * ((N : ℝ) + 2))) := by
              rw [show (s - q * α) * ((N : ℝ) + 2) = s * ((N : ℝ) + 2) + -(q * α) * ((N : ℝ) + 2) by ring,
                Real.rpow_add (by norm_num)]
              ring
          _ ≤ _ := by gcongr
    _ ≤ ∑ Q ∈ F, μ Q ^ q := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ h1
    _ ≤ _ := Finset.sum_le_sum_of_subset hF

/-- **The largest cell exponents.** -/
theorem le_liminf_maxCellExponent [IsFiniteMeasure μ] (hμ : μ (closure (cube (0 : Vec d) 0))ᶜ = 0)
    (hV : cube (latticePt (-2) (0 : Fin d → ℤ)) (-2) ⊆ cube 0 0) (ha : 0 < a) (hC : 0 < C)
    (hsel : ∀ᶠ N : ℕ in atTop, ∃ F ⊆ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
      a * (3 : ℝ) ^ (s * ((N : ℝ) + 2)) ≤ F.card ∧
      ∀ Q ∈ F, ENNReal.ofReal (c * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2)))) ≤ μ Q ∧
        μ Q ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2))))) :
    (α : EReal) ≤ liminf (fun N : ℕ ↦ maxCellExponent μ hμ 0 (-2) hV (N + 2) (by omega) (by omega))
      atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have ht' : -α < -t := neg_lt_neg (EReal.coe_lt_coe_iff.1 ht)
  filter_upwards [hsel, eventually_rpow_le_const_mul (inv_pos.2 hC) ht'] with N ⟨F, hF, hcard, hmass⟩ hN
  have hne : F.Nonempty := by
    rw [← Finset.card_pos]
    have h : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hcard
    exact_mod_cast h
  obtain ⟨Q, hQ⟩ := hne
  refine le_trans ?_ (Finset.le_sup' (fun Q ↦ -ENNReal.log (μ Q) / (((N + 2 : ℕ) * Real.log 3 : ℝ) : EReal))
    (hF hQ))
  have hp : (0 : ℝ) < (N + 2 : ℕ) * Real.log 3 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  rw [EReal.le_div_iff_mul_le (EReal.coe_pos.2 hp) (EReal.coe_ne_top _), EReal.le_neg, ← EReal.coe_mul,
    ← EReal.coe_neg]
  have h1 : μ Q ≤ ENNReal.ofReal ((3 : ℝ) ^ (-t * ((N : ℝ) + 2))) := by
    refine (hmass Q hQ).2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_inv_mul_iff₀ hC, neg_mul] at hN
    exact hN
  refine (ENNReal.log_le_log_iff.2 h1).trans_eq ?_
  rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num)]
  congr 1
  push_cast
  ring

/-- **The proportion of the small cells.** -/
theorem le_lowerLogRate_small (ha : 0 < a) (hC : 0 < C)
    (hsel : ∀ᶠ N : ℕ in atTop, ∃ F ⊆ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
      a * (3 : ℝ) ^ (s * ((N : ℝ) + 2)) ≤ F.card ∧
      ∀ Q ∈ F, ENNReal.ofReal (c * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2)))) ≤ μ Q ∧
        μ Q ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2))))) {A : ℝ} (hA : A < α) :
    ((s - d : ℝ) : EReal) ≤ lowerLogRate (fun k : ℕ ↦
      (∑ Q ∈ cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega),
          ({Q' | μ Q' < ENNReal.ofReal ((3 : ℝ) ^ (-(A * ((k : ℝ) + 2))))} :
            Set (Set (Vec d))).indicator (fun _ ↦ (1 : ℝ≥0∞)) Q) /
        ((cubeCells (d := d) 0 (-2) (-((k : ℤ) + 2)) (by omega)).card : ℝ≥0∞)) := by
  classical
  refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have ht' : t < s - d := EReal.coe_lt_coe_iff.1 ht
  obtain ⟨A', hA1, hA2⟩ := exists_between hA
  filter_upwards [hsel, eventually_rpow_le_const_mul (inv_pos.2 hC) (neg_lt_neg hA2),
    eventually_rpow_le_const_mul (by positivity : 0 < a * (3 : ℝ) ^ (2 * d : ℝ)) ht']
    with N ⟨F, hF, hcard, hmass⟩ hN hN'
  have hN0 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have h1 (Q : Set (Vec d)) (hQ : Q ∈ F) : μ Q < ENNReal.ofReal ((3 : ℝ) ^ (-(A * ((N : ℝ) + 2)))) := by
    refine (hmass Q hQ).2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [le_inv_mul_iff₀ hC, neg_mul, neg_mul] at hN
    refine hN.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg ?_))
    gcongr
  have h2 : (F.card : ℝ≥0∞) ≤ ∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega),
      ({Q' | μ Q' < ENNReal.ofReal ((3 : ℝ) ^ (-(A * ((N : ℝ) + 2))))} :
        Set (Set (Vec d))).indicator (fun _ ↦ (1 : ℝ≥0∞)) Q := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hF)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun Q hQ ↦ by
      rw [Set.indicator_of_mem (show Q ∈ {Q' | μ Q' < _} from h1 Q hQ), Nat.cast_one]
  have h3 : ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞) =
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N)) := by
    rw [Cells.card_cubeCells, show (-2 - -((N : ℤ) + 2)).toNat = N by omega,
      ← ENNReal.ofReal_natCast]
    push_cast
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have h4 : ENNReal.ofReal ((3 : ℝ) ^ (t * ((N : ℝ) + 2))) ≤
      F.card / ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞) := by
    rw [h3, ← ENNReal.ofReal_natCast F.card, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hN'.trans ?_)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hcard
    rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 2
    ring
  have h5 := ENNReal.log_le_log_iff.2 (h4.trans (ENNReal.div_le_div_right h2 _))
  rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num)] at h5
  have hp : 0 < (((N : ℝ) + 2) * Real.log 3)⁻¹ :=
    inv_pos.2 (mul_pos hN0 (Real.log_pos (by norm_num)))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h5 (EReal.coe_nonneg.2 hp.le))
  rw [← EReal.coe_mul]
  congr 1
  have : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

end ScalarMultifractal.Thin.Trees
