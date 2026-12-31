module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilution under subdivision

The subdivision estimate in AZ, Lemma l.pre.perturb (c),
sections/05-preliminaries.tex:160–166.
-/

public section

namespace AnomalousScaling.PerturbSum

open Finset
open scoped NNReal ENNReal BigOperators Classical

private theorem near_mass_le {Cube : Type*} [DecidableEq Cube]
    (children : Cube → Finset Cube) (parents next : Finset Cube)
    (hnext : next = parents.biUnion children)
    (hdisj : (↑parents : Set Cube).PairwiseDisjoint children)
    (N : Set Cube) (M : Cube → ℝ≥0) (b B : ℝ≥0)
    (hb : 0 < b) (hcard : ∀ Q, ((children Q).card : ℝ≥0) = b)
    (hM : ∀ Q, M Q ≤ (∑ R ∈ children Q, M R) / b)
    (hnear : ((parents.filter (· ∈ N)).card : ℝ≥0) ≤ B) :
    (∑ Q ∈ parents.filter (· ∈ N), M Q) ≤
      b⁻¹ * (∑ R ∈ next.filter (· ∈ N), M R) +
        B * (next.filter (· ∉ N)).sup M := by
  let near := parents.filter (· ∈ N)
  let far := (next.filter (· ∉ N)).sup M
  let nearChildren := fun Q => (children Q).filter (· ∈ N)
  have hc (Q : Cube) (hQ : Q ∈ near) : children Q ⊆ next := by
    rw [hnext]
    exact subset_biUnion_of_mem children (mem_filter.mp hQ).1
  have hfar (Q : Cube) (hQ : Q ∈ near) :
      ∑ R ∈ (children Q).filter (· ∉ N), M R ≤ b * far := by
    calc
      _ ≤ ∑ _R ∈ (children Q).filter (· ∉ N), far := by
        apply sum_le_sum
        intro R hR
        exact le_sup (mem_filter.mpr ⟨hc Q hQ (mem_filter.mp hR).1, (mem_filter.mp hR).2⟩)
      _ ≤ b * far := by
        rw [sum_const, nsmul_eq_mul, ← hcard Q]
        exact mul_le_mul' (by exact_mod_cast card_filter_le (children Q) (fun R : Cube => R ∉ N)) le_rfl
  have hparent (Q : Cube) (hQ : Q ∈ near) :
      M Q ≤ b⁻¹ * (∑ R ∈ nearChildren Q, M R) + far := by
    have hsplit := sum_filter_add_sum_filter_not (children Q) (fun R => R ∈ N) M
    calc
      M Q ≤ (∑ R ∈ children Q, M R) / b := hM Q
      _ ≤ ((∑ R ∈ nearChildren Q, M R) + b * far) / b := by
        rw [← hsplit]
        exact div_le_div_of_nonneg_right (add_le_add_right (hfar Q hQ) _) hb.le
      _ = _ := by rw [div_eq_inv_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have hsum : (∑ Q ∈ near, ∑ R ∈ nearChildren Q, M R) ≤
      ∑ R ∈ next.filter (· ∈ N), M R := by
    have hdisj' : (↑near : Set Cube).PairwiseDisjoint nearChildren :=
      fun Q hQ R hR hne =>
        (hdisj (mem_filter.mp hQ).1 (mem_filter.mp hR).1 hne).mono
          (filter_subset _ _) (filter_subset _ _)
    rw [← sum_biUnion hdisj']
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le)
    intro R hR
    obtain ⟨Q, hQ, hR⟩ := mem_biUnion.mp hR
    exact mem_filter.mpr ⟨hc Q hQ (mem_filter.mp hR).1, (mem_filter.mp hR).2⟩
  calc
    _ ≤ ∑ Q ∈ near, (b⁻¹ * (∑ R ∈ nearChildren Q, M R) + far) := sum_le_sum hparent
    _ = b⁻¹ * (∑ Q ∈ near, ∑ R ∈ nearChildren Q, M R) + (near.card : ℝ≥0) * far := by
      rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl hsum) (mul_le_mul' hnear le_rfl)

private theorem sum_range_le_of_next (A f : ℕ → ℝ≥0) (a : ℕ) (B : ℝ≥0)
    (h : ∀ n < a, A n ≤ (1 / 2 : ℝ≥0) * A (n + 1) + 2 * B * f (n + 1)) :
    (∑ n ∈ range a, A n) ≤ A a + 4 * B * ∑ n ∈ range (a + 1), f n := by
  have hs := sum_le_sum (fun n hn => h n (mem_range.mp hn))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hA : (∑ n ∈ range a, A (n + 1)) ≤ (∑ n ∈ range a, A n) + A a := by
    rw [← sum_range_succ, sum_range_succ']
    exact le_self_add
  have hf : (∑ n ∈ range a, f (n + 1)) ≤ ∑ n ∈ range (a + 1), f n := by
    rw [sum_range_succ']
    exact le_self_add
  have hshift := hs.trans (add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hf))
  have hshift' := NNReal.coe_le_coe.mpr hshift
  have hgoal : (((∑ n ∈ range a, A n) : ℝ≥0) : ℝ) ≤
      ((A a + 4 * B * ∑ n ∈ range (a + 1), f n : ℝ≥0) : ℝ) := by
    push_cast at hshift' ⊢
    linarith only [hshift']
  exact_mod_cast hgoal

private theorem add_weighted_tail_le (A f : ℕ → ℝ≥0∞) (a : ℕ) (B : ℝ≥0∞)
    (hhead : (∑ n ∈ range a, A n) ≤ B * A a + 4 * B * ∑ n ∈ range (a + 1), f n) :
    let T := ∑' n, A (n + a)
    let S := ∑' n, f n
    (∑' n, A n) ≤ B * T + 4 * B * S + T := by
  intro T S
  have hseed : A a ≤ T := by
    simpa only [sum_singleton, zero_add] using ENNReal.sum_le_tsum (f := fun n => A (n + a)) {0}
  have hfar : (∑ n ∈ range (a + 1), f n) ≤ S := ENNReal.sum_le_tsum (f := f) (range (a + 1))
  have hbound : (∑ n ∈ range a, A n) ≤ B * T + 4 * B * S :=
    hhead.trans (add_le_add (mul_le_mul' le_rfl hseed) (mul_le_mul' le_rfl hfar))
  calc
    (∑' n, A n) = (∑ n ∈ range a, A n) + T :=
      ((ENNReal.summable (f := fun n => A (n + a))).hasSum.sum_range_add (f := A) (k := a)).tsum_eq
    _ ≤ _ := add_le_add_left hbound T

private theorem add_dilution_bound (S T B : ℝ≥0∞) :
    S + (B * T + 4 * B * S + T) ≤ (1 + 4 * B) * (S + T) := by
  have hfour : B ≤ 4 * B := by
    simpa only [one_mul] using mul_le_mul' (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (le_refl B)
  calc
    _ ≤ S + (4 * B * T + 4 * B * S + T) :=
      add_le_add_right (add_le_add_left (add_le_add_left (mul_le_mul' hfour le_rfl) _) _) _
    _ = _ := by rw [add_mul, one_mul, mul_add]; ac_rfl

/-- AZ Lemma l.pre.perturb (c) for an abstract subdivision. The cubes in
levels n have scale l - n in W, and N selects cubes meeting the neighbourhood.
The count bound is needed only down to scale c - 2. The sums take extended
nonnegative values. -/
theorem perturbation_dilution (d : ℕ) (hd : 2 ≤ d) (C_N : ℝ≥0) (_hC_N : 1 ≤ C_N) :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ {Cube : Type*} [DecidableEq Cube] (children : Cube → Finset Cube),
        (∀ Q, (children Q).card = 3 ^ d) →
        ∀ (M : Cube → ℝ≥0),
        (∀ Q, M Q ≤ (∑ R ∈ children Q, M R) / (3 : ℝ≥0) ^ d) →
        ∀ (W : Cube) (l : ℤ) (levels : ℕ → Finset Cube),
        levels 0 = {W} →
        (∀ n, levels (n + 1) = (levels n).biUnion children) →
        (∀ n, (↑(levels n) : Set Cube).PairwiseDisjoint children) →
        ∀ (s : ℝ), 0 < s → s ≤ 1 / 4 → ∀ (c : ℤ), c ≤ l →
        ∀ (N : Set Cube),
        (∀ n ≤ (l - c).toNat + 2, (((levels n).filter (· ∈ N)).card : ℝ≥0) ≤ C_N) →
      let r := (3 : ℝ≥0) ^ (-2 * s)
      let w := fun n : ℕ => (1 - r) * r ^ n
      let near := fun n => ((levels n).filter (· ∈ N)).sup M
      let far := fun n => ((levels n).filter (· ∉ N)).sup M
      let E_M := (∑' n, (↑(w n * max (near n) (far n)) : ℝ≥0∞)) ^ (1 / 2 : ℝ)
      let F := (∑' n, (↑(w n * far n) : ℝ≥0∞)) ^ (1 / 2 : ℝ)
      let Nstar := (∑' n : ℕ, (↑(w (n + 2) * near (n + ((l - c).toNat + 2))) : ℝ≥0∞)) ^
        (1 / 2 : ℝ)
      F ≤ E_M ∧ E_M ≤ (C : ℝ≥0∞) * (F + (3 : ℝ≥0∞) ^ (-s * ((l : ℝ) - c)) * Nstar) := by
  let D := 1 + 4 * C_N
  refine ⟨(2 * D) ^ (1 / 2 : ℝ), ?_, ?_⟩
  · apply NNReal.one_le_rpow _ (by norm_num)
    dsimp [D]
    calc
      1 ≤ (2 : ℝ≥0) := by norm_num
      _ ≤ 2 * (1 + 4 * C_N) := by
        simpa only [mul_one] using mul_le_mul' (le_refl (2 : ℝ≥0)) (le_self_add (a := 1))
  intro Cube _ children hcard M hM W l levels _hroot hlevels hdisj s _hs hs' c hcl N hcount
    r w near far E_M F Nstar
  let a := (l - c).toNat + 2
  let mass := fun n => ∑ Q ∈ (levels n).filter (· ∈ N), M Q
  let b := (3 : ℝ≥0) ^ d
  have hr' : (1 / 2 : ℝ≥0) ≤ r := by
    have hbase : (1 / 2 : ℝ≥0) ≤ (3 : ℝ≥0) ^ (-(1 / 2) : ℝ) := by
      rw [NNReal.rpow_neg, ← NNReal.sqrt_eq_rpow]
      have hsqrt : NNReal.sqrt 3 ≤ 2 := by
        rw [NNReal.sqrt_le_iff_le_sq]
        norm_num
      rw [one_div]
      exact inv_anti₀ (by positivity) hsqrt
    exact hbase.trans (NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs']))
  have hb : (9 : ℝ≥0) ≤ b := by
    calc
      (9 : ℝ≥0) = 3 ^ (2 : ℕ) := by norm_num
      _ ≤ b := pow_le_pow_right₀ (by norm_num) hd
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hcoef : b⁻¹ ≤ (1 / 2 : ℝ≥0) * r := by
    calc
      b⁻¹ ≤ (9 : ℝ≥0)⁻¹ := inv_anti₀ (by norm_num) hb
      _ ≤ (1 / 2 : ℝ≥0) * (1 / 2) := by
        exact_mod_cast (show (9 : ℝ)⁻¹ ≤ 1 / 2 * (1 / 2) by norm_num)
      _ ≤ _ := mul_le_mul' le_rfl hr'
  have hw (n : ℕ) : w (n + 1) = w n * r := by dsimp [w]; rw [pow_succ, mul_assoc]
  -- The weighted near mass contracts by at least a factor of two under the shift.
  have hrec (n : ℕ) (hn : n < a) :
      w n * mass n ≤ (1 / 2 : ℝ≥0) * (w (n + 1) * mass (n + 1)) +
        2 * C_N * (w (n + 1) * far (n + 1)) := by
    have hm := near_mass_le children (levels n) (levels (n + 1)) (hlevels n) (hdisj n)
      N M b C_N hbpos (by intro Q; simp [hcard Q, b]) hM (hcount n hn.le)
    have hfactor : (1 : ℝ≥0) ≤ 2 * r := by
      calc
        (1 : ℝ≥0) = 2 * (1 / 2 : ℝ≥0) := by norm_num
        _ ≤ _ := mul_le_mul' le_rfl hr'
    calc
      _ ≤ w n * (b⁻¹ * mass (n + 1) + C_N * far (n + 1)) := mul_le_mul' le_rfl hm
      _ ≤ w n * ((1 / 2 : ℝ≥0) * r * mass (n + 1) +
          (2 * r) * (C_N * far (n + 1))) := by
        have hfar := mul_le_mul' hfactor (le_refl (C_N * far (n + 1)))
        rw [one_mul] at hfar
        exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' hcoef le_rfl) hfar)
      _ = _ := by rw [hw]; ring
  have hmass (n : ℕ) : near n ≤ mass n := by
    exact Finset.sup_le fun Q hQ => single_le_sum (fun _ _ => zero_le) hQ
  have hboundary : mass a ≤ C_N * near a := by
    calc
      _ ≤ ∑ _Q ∈ (levels a).filter (· ∈ N), near a := sum_le_sum fun _ hQ => le_sup hQ
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul' (hcount a le_rfl) le_rfl
  have hhead : (∑ n ∈ range a, w n * near n) ≤
      C_N * (w a * near a) + 4 * C_N * ∑ n ∈ range (a + 1), w n * far n := by
    refine (sum_le_sum fun n _ => mul_le_mul' le_rfl (hmass n)).trans ?_
    refine (sum_range_le_of_next (fun n => w n * mass n) (fun n => w n * far n) a C_N hrec).trans ?_
    apply add_le_add_left
    calc
      _ ≤ w a * (C_N * near a) := mul_le_mul' le_rfl hboundary
      _ = _ := by ring
  let S := ∑' n, (↑(w n * far n) : ℝ≥0∞)
  let T := ∑' n, (↑(w (n + a) * near (n + a)) : ℝ≥0∞)
  have hscale : (r ^ (l - c).toNat : ℝ≥0) = (3 : ℝ≥0) ^ (-2 * s * ((l : ℝ) - c)) := by
    dsimp [r]
    rw [← NNReal.rpow_mul_natCast]
    have he : (((l - c).toNat : ℕ) : ℝ) = (l : ℝ) - c := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hcl)
    rw [he]
  have htail :
      T = (↑(r ^ (l - c).toNat : ℝ≥0) : ℝ≥0∞) *
        ∑' n : ℕ, (↑(w (n + 2) * near (n + a)) : ℝ≥0∞) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    have hn : n + a = n + 2 + (l - c).toNat := by dsimp [a]; omega
    have heq : w (n + a) = r ^ (l - c).toNat * w (n + 2) := by
      rw [hn]
      dsimp [w]
      rw [pow_add]
      ring
    rw [heq, mul_assoc, ENNReal.coe_mul]
  let V := ∑' n, (↑(w n * max (near n) (far n)) : ℝ≥0∞)
  have hV : V ≤ (D : ℝ≥0∞) * (S + T) := by
    have hhead' : (∑ n ∈ range a, (↑(w n * near n) : ℝ≥0∞)) ≤
        (C_N : ℝ≥0∞) * (↑(w a * near a) : ℝ≥0∞) +
          4 * C_N * ∑ n ∈ range (a + 1), (↑(w n * far n) : ℝ≥0∞) := by
      exact_mod_cast hhead
    have hnearSum := add_weighted_tail_le _ _ a (C_N : ℝ≥0∞) hhead'
    change _ ≤ (↑C_N : ℝ≥0∞) * T + 4 * C_N * S + T at hnearSum
    have hmax : V ≤ S + ∑' n, (↑(w n * near n) : ℝ≥0∞) := by
      change V ≤ (∑' n, (↑(w n * far n) : ℝ≥0∞)) + ∑' n, (↑(w n * near n) : ℝ≥0∞)
      rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro n
      exact_mod_cast (show w n * max (near n) (far n) ≤ w n * far n + w n * near n by
        rw [← mul_add]
        exact mul_le_mul' le_rfl (max_le le_add_self le_self_add))
    exact hmax.trans ((add_le_add_right hnearSum S).trans (by
      simpa only [D, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul, ENNReal.coe_ofNat]
        using add_dilution_bound S T (C_N : ℝ≥0∞)))
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hT : T ^ (1 / 2 : ℝ) = (3 : ℝ≥0∞) ^ (-s * ((l : ℝ) - c)) * Nstar := by
    rw [htail, ENNReal.mul_rpow_of_nonneg _ _ hhalf, hscale,
      ENNReal.coe_rpow_of_ne_zero (by norm_num : (3 : ℝ≥0) ≠ 0), ← ENNReal.rpow_mul]
    congr 2
    ring
  constructor
  · apply ENNReal.rpow_le_rpow _ hhalf
    exact ENNReal.tsum_le_tsum fun n => ENNReal.coe_le_coe.mpr (mul_le_mul' le_rfl (le_max_right _ _))
  · calc
      E_M ≤ ((D : ℝ≥0∞) * (S + T)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hV hhalf
      _ ≤ ((2 * D : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) * (F + T ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ENNReal.coe_mul, ENNReal.coe_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ hhalf, mul_comm ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ)), mul_assoc]
        exact mul_le_mul' le_rfl (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow S T hhalf)
      _ = _ := by rw [ENNReal.coe_rpow_of_nonneg _ hhalf, hT]

end AnomalousScaling.PerturbSum
