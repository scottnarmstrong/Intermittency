module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Choice of the perturbation scale and iteration over the radii -/

public section

namespace SpontaneousStochasticity.Perturb

open Filter Set
open scoped Topology

/-- Choose the least grid scale that fits the gap and absorbs the perturbation.
The upper bound follows by testing the preceding scale, unless the minimum
allowed scale is already admissible. -/
theorem perturb_choose_scale {t A : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hA : 0 ≤ A) :
    ∃ k : ℕ, 2 ≤ k ∧ (3 : ℝ) ^ (-(k : ℤ)) ≤ t ∧ A ≤ (3 : ℝ) ^ ((k : ℝ) / 2) ∧
      (∀ j : ℕ, 2 ≤ j → j < k →
        t < (3 : ℝ) ^ (-(j : ℤ)) ∨ (3 : ℝ) ^ ((j : ℝ) / 2) < A) ∧
      (3 : ℝ) ^ k ≤ 9 * t⁻¹ * (1 + A) ^ (2 : ℕ) := by
  let B := max t⁻¹ (A ^ 2)
  have he : ∃ k : ℕ, 2 ≤ k ∧ B ≤ (3 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (show (1 : ℝ) < 3 by norm_num)
    exact ⟨max 2 k, le_max_left _ _, hk.le.trans
      (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))⟩
  have hfit (k : ℕ) : (3 : ℝ) ^ (-(k : ℤ)) ≤ t ↔ t⁻¹ ≤ (3 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast]
    exact ⟨fun h => (inv_le_comm₀ (by positivity) ht).mp h,
      fun h => (inv_le_comm₀ (by positivity) ht).mpr h⟩
  have habs (k : ℕ) : A ≤ (3 : ℝ) ^ ((k : ℝ) / 2) ↔ A ^ (2 : ℕ) ≤ (3 : ℝ) ^ k := by
    have hr : 0 ≤ (3 : ℝ) ^ ((k : ℝ) / 2) := by positivity
    have hp : ((3 : ℝ) ^ ((k : ℝ) / 2)) ^ (2 : ℕ) = (3 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [← hp, pow_le_pow_iff_left₀ hA hr (by decide : (2 : ℕ) ≠ 0)]
  let k := Nat.find he
  obtain ⟨hk₂, hkB⟩ := Nat.find_spec he
  have htinv : 1 ≤ t⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ ht).2 (by simpa only [one_mul] using ht₁)
  have hBcap : B ≤ t⁻¹ * (1 + A) ^ (2 : ℕ) := by
    have hpow : 1 ≤ (1 + A) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hA])
    refine max_le (le_mul_of_one_le_right (inv_nonneg.mpr ht.le) hpow) ?_
    exact (pow_le_pow_left₀ hA (by linarith only) 2).trans
      (le_mul_of_one_le_left (zero_le_one.trans hpow) htinv)
  refine ⟨k, hk₂, (hfit k).2 ((le_max_left _ _).trans hkB),
    (habs k).2 ((le_max_right _ _).trans hkB), ?_, ?_⟩
  · intro j hj₂ hjk
    by_contra! h
    exact (Nat.find_min he hjk) ⟨hj₂, max_le ((hfit j).1 h.1) ((habs j).1 h.2)⟩
  · rcases eq_or_lt_of_le hk₂ with h | h
    · have hJ : 1 ≤ t⁻¹ * (1 + A) ^ (2 : ℕ) :=
        htinv.trans (le_mul_of_one_le_right (inv_nonneg.mpr ht.le)
          (one_le_pow₀ (by linarith only [hA])))
      change 2 = k at h
      rw [← h]
      norm_num
      nlinarith only [hJ]
    · have hj : 2 ≤ k - 1 := by omega
      have hprev : (3 : ℝ) ^ (k - 1) < B :=
        lt_of_not_ge (fun hb => Nat.find_min he (show k - 1 < k by omega) ⟨hj, hb⟩)
      have hk : k - 1 + 1 = k := by omega
      calc
        _ = (3 : ℝ) ^ (k - 1) * 3 := by rw [← pow_succ, hk]
        _ ≤ (t⁻¹ * (1 + A) ^ (2 : ℕ)) * 3 :=
          mul_le_mul_of_nonneg_right (hprev.le.trans hBcap) (by norm_num)
        _ ≤ _ := by
          have hnn : 0 ≤ t⁻¹ * (1 + A) ^ (2 : ℕ) := by positivity
          linarith only [hnn]

/-- Iteration of a real-valued interior bound over concentric radii.
The constant depends only on the gap exponent and the two endpoint radii. -/
theorem perturb_geometric_radius_iteration {a r s : ℝ} (ha : 0 < a) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℝ}, 0 ≤ D →
      ∀ ψ : ℝ → ℝ, MonotoneOn ψ (Icc r s) →
        (∀ x y : ℝ, r ≤ x → x < y → y ≤ s →
          ψ x ≤ 1 / 2 * ψ y + D * (y - x) ^ (-a)) →
        ψ r ≤ C * D := by
  let b := (3 / 4 : ℝ) ^ a⁻¹
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb₁ : b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr ha)
  have hba : b ^ a = (3 / 4 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4), inv_mul_cancel₀ ha.ne', Real.rpow_one]
  let R := (s - r) * (1 - b)
  have hR : 0 < R := mul_pos (sub_pos.mpr hrs) (sub_pos.mpr hb₁)
  refine ⟨3 * R ^ (-a), mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _), ?_⟩
  intro D hD ψ hψ hstep
  let ρ (i : ℕ) := s - (s - r) * b ^ i
  have hρr (i : ℕ) : r ≤ ρ i := by
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := i) hb.le hb₁.le)
      (sub_nonneg.mpr hrs.le)
    dsimp only [ρ]
    linarith only [this]
  have hρs (i : ℕ) : ρ i ≤ s :=
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr hrs.le) (pow_nonneg hb.le _))
  have hρgap (i : ℕ) : ρ (i + 1) - ρ i = R * b ^ i := by
    dsimp only [ρ, R]
    rw [pow_succ]
    ring
  have hinc (i : ℕ) : ρ i < ρ (i + 1) := by
    refine sub_pos.mp ?_
    rw [hρgap]
    exact mul_pos hR (pow_pos hb _)
  let B := D * R ^ (-a)
  have hB : 0 ≤ B := mul_nonneg hD (Real.rpow_nonneg hR.le _)
  have hcost (i : ℕ) :
      (1 / 2 : ℝ) ^ i * (D * (ρ (i + 1) - ρ i) ^ (-a)) = B * (2 / 3 : ℝ) ^ i := by
    have hrpow : (b ^ i) ^ (-a) = (4 / 3 : ℝ) ^ i := by
      rw [← Real.rpow_natCast b i, ← Real.rpow_mul hb.le, mul_comm (i : ℝ),
        Real.rpow_mul hb.le, Real.rpow_neg hb.le, hba, Real.rpow_natCast]
      norm_num
    rw [hρgap, Real.mul_rpow hR.le (pow_nonneg hb.le _), hrpow]
    change (1 / 2 : ℝ) ^ i * (D * (R ^ (-a) * (4 / 3 : ℝ) ^ i)) =
      (D * R ^ (-a)) * (2 / 3 : ℝ) ^ i
    rw [show (2 / 3 : ℝ) = 1 / 2 * (4 / 3) by norm_num, mul_pow]
    ring
  have hρ0 : ρ 0 = r := by dsimp [ρ]; ring
  have hrec (i : ℕ) :
      ψ r ≤ (1 / 2 : ℝ) ^ i * ψ (ρ i) + 3 * B * (1 - (2 / 3 : ℝ) ^ i) := by
    induction i with
    | zero => rw [hρ0]; simp
    | succ i ih =>
      have hi := mul_le_mul_of_nonneg_left (hstep (ρ i) (ρ (i + 1)) (hρr i) (hinc i)
        (hρs (i + 1))) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i)
      rw [mul_add, ← mul_assoc, ← pow_succ, hcost] at hi
      have hh := ih.trans (add_le_add_left hi _)
      rwa [show (1 / 2 : ℝ) ^ (i + 1) * ψ (ρ (i + 1)) + B * (2 / 3 : ℝ) ^ i +
        3 * B * (1 - (2 / 3 : ℝ) ^ i) =
          (1 / 2 : ℝ) ^ (i + 1) * ψ (ρ (i + 1)) + 3 * B * (1 - (2 / 3 : ℝ) ^ (i + 1)) by
        rw [pow_succ (2 / 3 : ℝ)]
        ring] at hh
  have hbound (i : ℕ) : ψ r ≤ (1 / 2 : ℝ) ^ i * ψ s + 3 * B := by
    exact (hrec i).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hψ ⟨hρr i, hρs i⟩ ⟨hrs.le, le_rfl⟩ (hρs i))
        (pow_nonneg (by norm_num) _))
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) hB)
        (sub_le_self _ (pow_nonneg (by norm_num) _))))
  have hlim : Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i * ψ s + 3 * B) atTop (𝓝 (3 * B)) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa only [zero_mul, zero_add] using (ht.mul_const (ψ s)).add_const (3 * B)
  exact (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound).trans_eq (by dsimp [B]; ring)

private theorem perturb_scale_cost {a t A : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (ht₁ : t ≤ 1) (hA : 0 ≤ A) {k : ℕ}
    (hk : (3 : ℝ) ^ k ≤ 9 * t⁻¹ * (1 + A) ^ (2 : ℕ)) :
    (3 : ℝ) ^ (a * (k : ℝ)) ≤
      (9 : ℝ) ^ a * (1 + A) ^ (2 * a) * t ^ (-a - 3 / 4) := by
  rw [mul_comm a, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
  refine (Real.rpow_le_rpow (by positivity) hk ha).trans ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (inv_nonneg.mpr ht.le),
    ← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hA] : 0 ≤ 1 + A),
    Nat.cast_ofNat, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have h := Real.rpow_le_rpow_of_exponent_ge ht ht₁
    (show -a - 3 / 4 ≤ -a by linarith only)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Numerical absorption of the perturbative error, followed by iteration
from radius (7/8) to (1/3). The real-valued profile is bounded on the
iteration interval by its value at the outer endpoint. -/
theorem perturb_radius_absorption {a C₀ : ℝ} (ha : 0 < a) (hC : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z H D : ℝ}, 0 ≤ Z → 0 ≤ H → 0 ≤ D →
      ∀ ψ : ℝ → ℝ, MonotoneOn ψ (Icc (1 / 3) (7 / 8)) →
        (∀ x y : ℝ, 1 / 3 ≤ x → x < y → y ≤ 7 / 8 →
          ∀ k : ℕ, 2 ≤ k → (3 : ℝ) ^ (-(k : ℤ)) ≤ y - x →
          ψ x ≤ C₀ * Z * (3 : ℝ) ^ (a * (k : ℝ)) * D +
            C₀ * Z * (3 : ℝ) ^ (-(k : ℝ) / 2) * H * ψ y) →
        (∀ x y : ℝ, 1 / 3 ≤ x → x < y → y ≤ 7 / 8 →
          ψ x ≤ 1 / 2 * ψ y +
            C * (1 + Z * H) ^ C * Z * D * (y - x) ^ (-(a + 3 / 4))) ∧
        ψ (1 / 3) ≤ C * (1 + Z * H) ^ C * Z * D := by
  obtain ⟨Cr, hCr, hiter⟩ :=
    perturb_geometric_radius_iteration (a := a + 3 / 4) (by positivity)
      (show (1 / 3 : ℝ) < 7 / 8 by norm_num)
  let B := max 1 (2 * C₀)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let K := C₀ * (9 : ℝ) ^ a * B ^ (2 * a)
  have hK : 0 < K := by dsimp [K]; positivity
  let C := max (2 * a) (max K (Cr * K))
  have hKC : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCpos : 0 < C := hK.trans_le hKC
  refine ⟨C, hCpos, ?_⟩
  intro Z H D hZ hH hD ψ hψ hstep
  let A := 2 * C₀ * Z * H
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let S := (1 + Z * H) ^ (2 * a) * Z * D
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hpow : 1 + A ≤ B * (1 + Z * H) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * C₀))
      (mul_nonneg hZ hH)
    have hB₁ : 1 ≤ B := le_max_left _ _
    dsimp only [A]
    nlinarith only [hh, hB₁]
  have hstep' (x y : ℝ) (hx : 1 / 3 ≤ x) (hxy : x < y) (hy : y ≤ 7 / 8) :
      ψ x ≤ 1 / 2 * ψ y + (K * S) * (y - x) ^ (-(a + 3 / 4)) := by
    have ht : 0 < y - x := sub_pos.mpr hxy
    have ht₁ : y - x ≤ 1 := by linarith only [hx, hy]
    obtain ⟨k, hk, hfit, habs, _, hcost⟩ := perturb_choose_scale ht ht₁ hA
    have hΨ : 0 ≤ ψ y ∨ ψ y < 0 := le_or_gt 0 (ψ y)
    have hc : C₀ * Z * (3 : ℝ) ^ (-(k : ℝ) / 2) * H ≤ 1 / 2 := by
      have hp : 0 < (3 : ℝ) ^ ((k : ℝ) / 2) := by positivity
      rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
      apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
      calc
        _ = A * ((3 : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by dsimp [A]; ring
        _ ≤ 1 := (mul_inv_le_iff₀ hp).2 (by simpa only [one_mul] using habs)
    have hcost' := perturb_scale_cost ha.le ht ht₁ hA hcost
    have hs : (1 + A) ^ (2 * a) ≤ B ^ (2 * a) * (1 + Z * H) ^ (2 * a) := by
      rw [← Real.mul_rpow hB.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
    have hdata : C₀ * Z * (3 : ℝ) ^ (a * (k : ℝ)) * D ≤
        (K * S) * (y - x) ^ (-(a + 3 / 4)) := by
      calc
        _ ≤ C₀ * Z * ((9 : ℝ) ^ a * (1 + A) ^ (2 * a) *
            (y - x) ^ (-a - 3 / 4)) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost' (by positivity)) hD
        _ ≤ C₀ * Z * ((9 : ℝ) ^ a * (B ^ (2 * a) * (1 + Z * H) ^ (2 * a)) *
            (y - x) ^ (-a - 3 / 4)) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)) (by positivity)) hD
        _ = _ := by
          dsimp [K, S]
          rw [show -a - 3 / 4 = -(a + 3 / 4) by ring]
          ring
    rcases hΨ with hψy | hψy
    · exact (hstep x y hx hxy hy k hk hfit).trans
        ((add_le_add hdata (mul_le_mul_of_nonneg_right hc hψy)).trans_eq (add_comm _ _))
    · have hmon := hψ ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy.le, hy⟩ hxy.le
      have hnonneg : 0 ≤ (K * S) * (y - x) ^ (-(a + 3 / 4)) := by positivity
      linarith only [hmon, hψy, hnonneg]
  have hS' : S ≤ (1 + Z * H) ^ C * Z * D := by
    dsimp only [S]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith only [mul_nonneg hZ hH])
        (le_max_left _ _)) hZ) hD
  constructor
  · intro x y hx hxy hy
    refine (hstep' x y hx hxy hy).trans (add_le_add_right ?_ _)
    have h : K * S ≤ C * ((1 + Z * H) ^ C * Z * D) :=
      (mul_le_mul_of_nonneg_right hKC hS).trans (mul_le_mul_of_nonneg_left hS' hCpos.le)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h
      (Real.rpow_nonneg (sub_nonneg.mpr hxy.le) _)
  · calc
      _ ≤ Cr * (K * S) := hiter (mul_nonneg hK.le hS) ψ hψ hstep'
      _ = (Cr * K) * S := by ring
      _ ≤ C * ((1 + Z * H) ^ C * Z * D) :=
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hS).trans
          (mul_le_mul_of_nonneg_left hS' hCpos.le)
      _ = _ := by ring

end SpontaneousStochasticity.Perturb
