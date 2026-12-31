module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.RayBound
public import AnomalousScaling.Prelim.Shell.Net
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Decay of the solution of one cell

Step D4 of `sections/13-bshells.tex`. If the gradient of `v ∈ H¹₀(U)` is at most `K (1 + |x-z|)^{-d}`,
then `|v| ≤ C K (1 + |x-z|)^{1-d}`: integrate the gradient along the coordinate direction in which
`x - z` is largest, away from `z`. -/

public section

open MeasureTheory Homogenization Set
open scoped ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

private theorem lintegral_ray (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal ((c - t) ^ (-(d : ℝ))) ≤ ENNReal.ofReal (c ^ (1 - (d : ℝ))) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : Iic (0 : ℝ) = (fun t ↦ c - t) ⁻¹' Ici c := by ext t; simp
  have hm : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ (-(d : ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hs := (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).setLIntegral_comp_preimage
    (measurableSet_Ici (a := c)) hm
  rw [hp, hs, setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by linarith) hc)
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u hu ↦
        Real.rpow_nonneg (hc.trans hu).le _)),
    integral_Ioi_rpow_of_lt (by linarith) hc]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [neg_div, ← div_neg, show -(-(d : ℝ) + 1) = d - 1 by ring,
    show -(d : ℝ) + 1 = 1 - d by ring]
  exact div_le_self (Real.rpow_nonneg hc.le _) (by linarith)

private theorem abs_apply_le_euclideanNorm (x : Vec d) (i : Fin d) : |x i| ≤ euclideanNorm x := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i ↦ x i * x i) (fun i _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem euclideanNorm_le_of_abs_le {x : Vec d} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i| ≤ a) :
    euclideanNorm x ≤ Real.sqrt d * a := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  refine (Finset.sum_le_card_nsmul Finset.univ (fun i ↦ x i * x i) (a ^ 2) fun i _ ↦ ?_).trans_eq
    (by simp)
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem continuous_euclideanDist (z : Vec d) : Continuous fun x ↦ euclideanDist x z := by
  unfold euclideanDist
  simp only [euclideanNorm_eq_norm_ofVec]
  exact ((HilbertVec.ofVecL d).continuous.comp (continuous_id.sub continuous_const)).norm

/-- **Decay of a solution with one cell.** The bound `K (1 + |x-z|)^{-d}` of the gradient of a
function with zero trace gives the bound `C K (1 + |x-z|)^{1-d}` of the function. -/
theorem ae_abs_le_of_grad_decay (hd : 2 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (v : H10Function U) (z : Vec d) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ᵐ x ∂volume.restrict U,
      euclideanNorm (v.grad x) ≤ K * (1 + euclideanDist x z) ^ (-(d : ℝ))) :
    ∀ᵐ x ∂volume.restrict U,
      |v.toFun x| ≤ Real.sqrt d ^ ((d : ℝ) - 1) * K * (1 + euclideanDist x z) ^ (1 - (d : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 (x : Vec d) : 0 < 1 + euclideanDist x z :=
    add_pos_of_pos_of_nonneg one_pos (euclideanNorm_nonneg _)
  have hs1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by linarith)
  have hs0 := zero_lt_one.trans_le hs1
  have hm (p : ℝ) : Measurable fun x ↦ (1 + euclideanDist x z) ^ p :=
    (measurable_const.add (continuous_euclideanDist z).measurable).pow_const p
  refine ae_abs_le_of_ray hU hUb v (h := fun x ↦ K * (1 + euclideanDist x z) ^ (-(d : ℝ)))
    ((hm _).const_mul K) ((hm _).const_mul _)
    (fun x ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (h0 x).le _))
    (fun i ↦ hv.mono fun x hx ↦ (abs_apply_le_euclideanNorm _ i).trans hx) fun x _ ↦ ?_
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |x i - z i|
  set D := euclideanDist x z with hD
  have hDi : D ≤ Real.sqrt d * |x i - z i| := euclideanNorm_le_of_abs_le (abs_nonneg _) hi
  have hDc : D / Real.sqrt d ≤ |x i - z i| := (div_le_iff₀' hs0).2 hDi
  have hD0 : 0 ≤ D := euclideanNorm_nonneg _
  set c := 1 + D / Real.sqrt d with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨s, hs, hsx⟩ : ∃ s : SignType, s ≠ 0 ∧ ∀ t ≤ (0 : ℝ),
      |x i + t * (s : ℝ) - z i| = |x i - z i| - t := by
    rcases le_total 0 (x i - z i) with h | h
    · refine ⟨-1, by decide, fun t ht ↦ ?_⟩
      rw [abs_of_nonneg h, abs_of_nonneg] <;> simp <;> linarith
    · refine ⟨1, by decide, fun t ht ↦ ?_⟩
      rw [abs_of_nonpos h, abs_of_nonpos] <;> simp <;> linarith
  refine ⟨i, s, hs, ?_⟩
  have h1 (t : ℝ) (ht : t ≤ 0) : K * (1 + euclideanDist (x + t • ((s : ℝ) • basisVec i)) z) ^
      (-(d : ℝ)) ≤ K * (c - t) ^ (-(d : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) ?_
      (by linarith)) hK
    have h2 := abs_apply_le_euclideanNorm (x + t • ((s : ℝ) • basisVec i) - z) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, basisVec_apply, ite_true, smul_eq_mul,
      mul_one, hsx t ht] at h2
    have h3 : euclideanNorm (x + t • ((s : ℝ) • basisVec i) - z) =
      euclideanDist (x + t • ((s : ℝ) • basisVec i)) z := rfl
    rw [h3] at h2
    linarith
  calc ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal (K * (1 + euclideanDist
        (x + t • ((s : ℝ) • basisVec i)) z) ^ (-(d : ℝ)))
      ≤ ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal K * ENNReal.ofReal ((c - t) ^ (-(d : ℝ))) :=
        setLIntegral_mono' measurableSet_Iic fun t ht ↦ by
          rw [← ENNReal.ofReal_mul hK]
          exact ENNReal.ofReal_le_ofReal (h1 t ht)
    _ = ENNReal.ofReal K * ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal ((c - t) ^ (-(d : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (c ^ (1 - (d : ℝ))) := by
        gcongr
        exact lintegral_ray hd hc0
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hK]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm (Real.sqrt d ^ ((d : ℝ) - 1)) K, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK
        have h2 : (1 + D) / Real.sqrt d ≤ c := by
          rw [add_div, hc]
          have := (div_le_one hs0).2 hs1
          linarith
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)).trans_eq ?_
        rw [Real.div_rpow (by positivity) hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le, neg_sub,
          mul_comm]

/-- The lattice sum with the critical exponent grows like the number of scales. -/
theorem sum_lattice_le (x : Vec d) (s : Finset (Fin d → ℤ)) (R : ℕ)
    (hs : ∀ z ∈ s, 1 + euclideanDist x (fun i ↦ (z i : ℝ)) < 3 ^ (R + 1)) :
    ∑ z ∈ s, (1 + euclideanDist x fun i ↦ (z i : ℝ)) ^ (-(d : ℝ)) ≤ 9 ^ d * (R + 1) := by
  classical
  let w (z : Fin d → ℤ) : ℝ := 1 + euclideanDist x fun i ↦ (z i : ℝ)
  have hw (z : Fin d → ℤ) : 1 ≤ w z := le_add_of_nonneg_right (euclideanNorm_nonneg _)
  let I (i : ℕ) : Finset (Fin d → ℤ) := s.filter fun z ↦ w z < 3 ^ (i + 1)
  have hcard (i : ℕ) : ((I i).card : ℝ) ≤ 9 ^ d * (3 ^ i) ^ d := by
    let J (j : Fin d) : Finset ℤ := Finset.Icc ⌈x j - 3 ^ (i + 1)⌉ ⌊x j + 3 ^ (i + 1)⌋
    have hJ (j : Fin d) : (J j).card ≤ 3 ^ (i + 2) := by
      have h1 := Int.floor_le (x j + 3 ^ (i + 1))
      have h2 := Int.le_ceil (x j - 3 ^ (i + 1))
      have h3 : ((⌊x j + 3 ^ (i + 1)⌋ - ⌈x j - 3 ^ (i + 1)⌉ : ℤ) : ℝ) ≤
          ((2 * 3 ^ (i + 1) : ℤ) : ℝ) := by push_cast; linarith
      have h4 : ⌊x j + 3 ^ (i + 1)⌋ - ⌈x j - 3 ^ (i + 1)⌉ ≤ 2 * 3 ^ (i + 1) := by exact_mod_cast h3
      have h5 : (1 : ℤ) ≤ 3 ^ (i + 1) := one_le_pow₀ (by norm_num)
      rw [Int.card_Icc, Int.toNat_le]
      push_cast
      rw [show (3 : ℤ) ^ (i + 2) = 3 * 3 ^ (i + 1) by ring]
      linarith
    have hsub : I i ⊆ Fintype.piFinset J := fun z hz ↦ Fintype.mem_piFinset.2 fun j ↦ by
      have h1 := (Finset.mem_filter.1 hz).2
      have h2 := abs_le.1 ((abs_apply_le_euclideanNorm (x - fun i ↦ (z i : ℝ)) j).trans
        (show euclideanNorm (x - fun i ↦ (z i : ℝ)) ≤ 3 ^ (i + 1) from by
          have h3 : 1 + euclideanNorm (x - fun i ↦ (z i : ℝ)) < 3 ^ (i + 1) := h1
          linarith))
      rw [Pi.sub_apply] at h2
      exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith [h2.2]), Int.le_floor.2 (by linarith [h2.1])⟩
    have h1 : (I i).card ≤ (3 ^ (i + 2)) ^ d := (Finset.card_le_card hsub).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_prod fun j _ ↦ hJ j).trans_eq (by simp))
    calc ((I i).card : ℝ) ≤ (3 ^ (i + 2)) ^ d := by exact_mod_cast h1
      _ = 9 ^ d * (3 ^ i) ^ d := by rw [pow_add, mul_pow, mul_comm]; norm_num
  have hpt (z : Fin d → ℤ) (hz : z ∈ s) : w z ^ (-(d : ℝ)) ≤
      ∑ i ∈ Finset.range (R + 1), if z ∈ I i then ((3 : ℝ) ^ i) ^ (-(d : ℝ)) else 0 := by
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (hw z) (by norm_num : (1 : ℝ) < 3)
    have hnR : n < R + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
      (hn.trans_lt (hs z hz))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦
      if z ∈ I i then ((3 : ℝ) ^ i) ^ (-(d : ℝ)) else 0) (fun i _ ↦ ?_) (Finset.mem_range.2 hnR))
    · simp only [I, Finset.mem_filter, hz, hn', and_self, ite_true]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hn (neg_nonpos.2 (Nat.cast_nonneg d))
    · split_ifs
      · positivity
      · exact le_rfl
  calc ∑ z ∈ s, w z ^ (-(d : ℝ))
      ≤ ∑ z ∈ s, ∑ i ∈ Finset.range (R + 1),
          if z ∈ I i then ((3 : ℝ) ^ i) ^ (-(d : ℝ)) else 0 := Finset.sum_le_sum hpt
    _ = ∑ i ∈ Finset.range (R + 1), (I i).card * ((3 : ℝ) ^ i) ^ (-(d : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (Finset.filter_subset _ s), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _i ∈ Finset.range (R + 1), (9 : ℝ) ^ d := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h3 : (0 : ℝ) < 3 ^ i := by positivity
        rw [Real.rpow_neg h3.le, Real.rpow_natCast]
        exact (mul_inv_le_iff₀ (by positivity)).2 (hcard i)
    _ = _ := by simp [mul_comm]

end QuenchedIntermittency.ShellTiltLaw
