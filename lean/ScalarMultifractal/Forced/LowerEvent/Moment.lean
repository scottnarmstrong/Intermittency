module

public import QuenchedIntermittency.Lower.Cells.Index
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import QuenchedIntermittency.Lower.Main.Overlap
import QuenchedIntermittency.Lower.Main.RetainedMoment
import QuenchedIntermittency.Lower.Main.Slopes

/-! # From the energy to the slopes, with a load (Lemma 13.5(a))

Source: `sections/14-forced.tex:149-158`. The good cells of one scale `l` carry `2/25` of the energy
of `U`. If the load is small against that energy, the cells with `M_Q² ≤ A r_Q²` and `Φ ≤ ε₂ r_Q`
carry a fixed part of it, and the moments of the slopes on these cells bound the moment on `U` from
below. The two conditions follow from the single condition `(M_Q + (√A + 1) Φ/ε₂)² ≤ A r_Q²`, so the
selection of *Quenched intermittency* applies with this quantity in place of `M_Q`. -/

public section

open MeasureTheory Homogenization AnomalousScaling QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- The volumes of the cells add up to the volume of the parent. -/
private theorem ncard_lowCellsOf_mul {d : ℕ} {l m' : ℤ} (hlm : l ≤ m') (y : Fin d → ℤ) :
    ((lowCellsOf l m' y).ncard : ℝ) * ((3 : ℝ) ^ l) ^ d = ((3 : ℝ) ^ m') ^ d := by
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlm)
  rw [lowCellsOf_ncard hlm, TwoLevel.ncard_cellIndex_eq_pow hlm, hc, show m' = c + l by omega,
    zpow_add₀ three_ne_zero, zpow_natCast, mul_pow, Int.toNat_natCast]
  push_cast
  rw [← pow_mul, mul_comm c]

/-- The overlap bound for the oscillations increased by a multiple `K` of the load. -/
private theorem sum_oscillation_load_le {d : ℕ} [NeZero d] {l m' : ℤ} {k : ℕ} (hlm : l ≤ m')
    (y : Fin d → ℤ)
    {f : Vec d → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hf : IntegrableOn f (cube (latticePt m' y) m'))
    {B σ Φ K : ℝ} (hB : 0 ≤ B)
    (hσ : 0 ≤ σ) (G : Finset (Fin d → ℤ)) (M : (Fin d → ℤ) → ℝ)
    (hG : ∀ j ∈ G, cube (latticePt l j) (l + k) ⊆ cube (latticePt m' y) m')
    (hΦ : σ * ((3 : ℝ) ^ m') ^ d * Φ ^ 2 ≤ ∫ x in cube (latticePt m' y) m', f x)
    (hK : σ * ((3 : ℝ) ^ m') ^ d * K ^ 2 ≤ ∫ x in cube (latticePt m' y) m', f x)
    (hM : ∀ j ∈ G, σ * M j ^ 2 ≤
      B * ((∫ x in cube (latticePt l j) (l + k), f x) / ((3 : ℝ) ^ (l + k : ℤ)) ^ d + σ * Φ ^ 2)) :
    ∑ j ∈ G, σ * ((3 : ℝ) ^ l) ^ d * (M j + K) ^ 2 ≤ (4 * B + 2) *
      ∫ x in cube (latticePt m' y) m', f x := by
  have hP : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d := by positivity
  have hcard : (G.card : ℝ) * ((3 : ℝ) ^ l) ^ d ≤ ((3 : ℝ) ^ m') ^ d := by
    have h1 : G.card ≤ (lowCellsOf l m' y).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun j hj ↦ hG j hj (TwoLevel.twoRem_centre_mem_cube _ _))
        (lowCellsOf_finite hlm y)
    rw [← ncard_lowCellsOf_mul hlm y]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) hP.le
  have hsum (t : ℝ) (ht : 0 ≤ t) : ∑ _j ∈ G, σ * ((3 : ℝ) ^ l) ^ d * t ≤
    σ * ((3 : ℝ) ^ m') ^ d * t := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hcard (mul_nonneg hσ ht)
    linarith only [this]
  have hov : ∑ j ∈ G, ((3 : ℝ) ^ l) ^ d *
      ((∫ x in cube (latticePt l j) (l + k), f x) / ((3 : ℝ) ^ (l + k : ℤ)) ^ d) ≤
      ∫ x in cube (latticePt m' y) m', f x := by
    have hr (t : ℝ) : ((3 : ℝ) ^ l) ^ d * (t / ((3 : ℝ) ^ (l + k : ℤ)) ^ d) =
      (((3 : ℝ) ^ k) ^ d)⁻¹ * t := by
      rw [zpow_add₀ three_ne_zero, zpow_natCast, mul_pow]
      field_simp
    simp only [hr, ← Finset.mul_sum]
    exact (inv_mul_le_iff₀ (by positivity)).2 (qilowC_grid_window_integrals l k G hG hf hf₀)
  have hpt (j) (hj : j ∈ G) : σ * ((3 : ℝ) ^ l) ^ d * (M j + K) ^ 2 ≤
      2 * B *
        (((3 : ℝ) ^ l) ^ d *
        ((∫ x in cube (latticePt l j) (l + k), f x) / ((3 : ℝ) ^ (l + k : ℤ)) ^ d)) +
        2 * B * (σ * ((3 : ℝ) ^ l) ^ d * Φ ^ 2) + 2 * (σ * ((3 : ℝ) ^ l) ^ d * K ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left (hM j hj) hP.le
    have h2 := mul_le_mul_of_nonneg_left (add_sq_le (a := M j) (b := K)) (mul_nonneg hσ hP.le)
    linarith only [h1, h2]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (2 * B),
    ← Finset.mul_sum _ _ (2 * B),
    ← Finset.mul_sum _ _ 2]
  have h1 := mul_le_mul_of_nonneg_left hov (by positivity : 0 ≤ 2 * B)
  have h2 := mul_le_mul_of_nonneg_left ((hsum _ (sq_nonneg Φ)).trans hΦ) (by positivity : 0 ≤ 2 * B)
  linarith only [h1, h2, (hsum _ (sq_nonneg K)).trans hK]

/-- **The moment of the cells of `U` from the good cells of one scale, with a load.** The cells `G`
of scale `l` carry `2/25` of the integral of `f` over `U = 3^{m'} y + □_{m'}`, their enlargements of
scale `L = l + k` lie in `U`, and each has numbers `r`, `M` with the outputs of
`loadedCell_numbers`. If `ρ σ |U|` and the load term are at most the integral, the moment of the
cells of `U` is at least `4/5 (cw/2)^p (3ρ/(200 C_c))^{p/2} S`. -/
theorem loadedCells_moment {d : ℕ} [NeZero d] {n l m' L : ℤ} {k : ℕ} (hnl : n ≤ l) (hlm : l ≤ m')
    (hL : L = l + k)
    (y : Fin d → ℤ) {f : Vec d → ℝ} (hf₀ : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (cube (latticePt m' y) m'))
    (F : (Fin d → ℤ) → ℝ) (hF : ∀ z, 0 ≤ F z) {B Cc ε ε₂ Φ ρ p cw σ A : ℝ} (S : ℝ≥0∞) (hB : 0 < B)
    (hCc : 0 < Cc)
    (hA : A = (4 * B + 2) / (3 / (200 * Cc))) (hε : 16 * Cc * (4 * B + 2) * ε ^ 2 ≤ 1 / 25)
    (hε₂ : ε₂ ∈ Set.Ioc 0 1)
    (hΦ : 0 ≤ Φ) (hp : 2 ≤ p) (hcw : 0 ≤ cw) (hσ : 0 < σ) (hρ : 0 ≤ ρ) (G : Finset (Fin d → ℤ))
    (hG : ∀ j ∈ G, cube (latticePt l j) L ⊆ cube (latticePt m' y) m')
    (hE : 2 / 25 * ∫ x in cube (latticePt m' y) m', f x ≤
      ∑ j ∈ G, ∫ x in cube (latticePt l j) l, f x)
    (hY : ρ * (σ * ((3 : ℝ) ^ m') ^ d) ≤ ∫ x in cube (latticePt m' y) m', f x)
    (hload : σ * ((3 : ℝ) ^ m') ^ d * ((Real.sqrt A + 1) * (ε₂⁻¹ * Φ)) ^ 2 ≤
      ∫ x in cube (latticePt m' y) m', f x)
    (hcell : ∀ j ∈ G, ∃ r M : ℝ, 0 ≤ r ∧ 0 ≤ M ∧
      ∫ x in cube (latticePt l j) l, f x ≤
        16 * Cc * (σ * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε ^ 2 * (M + ε₂⁻¹ * Φ) ^ 2)) ∧
      σ * M ^ 2 ≤ B * ((∫ x in cube (latticePt l j) L, f x) / ((3 : ℝ) ^ L) ^ d + σ * Φ ^ 2) ∧
      (M ^ 2 ≤ A * r ^ 2 → Φ ≤ ε₂ * r →
        ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * S ≤
          ENNReal.ofReal (cellAvg (lowCellsOf n l j) fun z ↦ F z.1))) :
    ENNReal.ofReal (4 / 5 * (cw / 2) ^ p * (3 / (200 * Cc) * ρ) ^ (p / 2)) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) := by
  classical
  subst hL
  have hA0 : 0 < A := by rw [hA]; positivity
  set κ := Real.sqrt A + 1 with hκ
  have hκ1 : 1 ≤ κ := le_add_of_nonneg_left (Real.sqrt_nonneg A)
  have hinv : 1 ≤ ε₂⁻¹ := (one_le_inv₀ hε₂.1).2 hε₂.2
  have hΦ' : 0 ≤ ε₂⁻¹ * Φ := mul_nonneg (zero_le_one.trans hinv) hΦ
  have hK : ε₂⁻¹ * Φ ≤ κ * (ε₂⁻¹ * Φ) := le_mul_of_one_le_left hΦ' hκ1
  have hU : (0 : ℝ) < ((3 : ℝ) ^ m') ^ d := by positivity
  choose! r M hr hM h1 h2 h3 using hcell
  have hsel := qilowC_retained_slope_mass G (fun _ ↦ σ * ((3 : ℝ) ^ l) ^ d)
    (fun j ↦ (M j + κ * (ε₂⁻¹ * Φ)) ^ 2)
    (fun j ↦ r j ^ 2) (fun j ↦ ∫ x in cube (latticePt l j) l, f x) (integral_nonneg hf₀)
    (by positivity) hCc
    (fun _ _ ↦ by positivity) (fun _ _ ↦ sq_nonneg _) (fun j hj ↦ (h1 j hj).trans (by
      have := hM j hj
      gcongr)) hE
    (sum_oscillation_load_le hlm y hf₀ hf hB.le hσ.le G M hG ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hΦ ((le_mul_of_one_le_left hΦ hinv).trans hK) 2)
        (by positivity)).trans hload) hload h2) hε
  dsimp only at hsel
  rw [← hA] at hsel
  set G₁ := G.filter fun j ↦ (M j + κ * (ε₂⁻¹ * Φ)) ^ 2 ≤ A * r j ^ 2 with hG₁
  have hsub : (G₁ : Set (Fin d → ℤ)) ⊆ lowCellsOf l m' y := fun j hj ↦
    hG j (Finset.mem_filter.1 hj).1 (TwoLevel.twoRem_centre_mem_cube _ _)
  let r' (j : Fin d → ℤ) := max (r j) 0
  have hr' (j) (hj : j ∈ G₁) : r' j = r j := max_eq_left (hr j (Finset.mem_filter.1 hj).1)
  refine qilowC_retained_moment hnl hlm y G₁ hsub r' F (fun _ ↦ le_max_right ..) hF hp
    (by positivity) (by positivity) S
    ?_ fun j hj ↦ ?_
  · rw [le_div_iff₀ (by exact_mod_cast lowCellsOf_ncard_pos hlm y),
      Finset.sum_congr rfl fun j hj ↦ by rw [hr' j hj]]
    rw [← Finset.mul_sum] at hsel
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < σ * ((3 : ℝ) ^ l) ^ d)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hY (by positivity)).trans hsel)
    rw [← ncard_lowCellsOf_mul hlm y]
    ring
  · obtain ⟨hjG, hj'⟩ := Finset.mem_filter.1 hj
    have hrj := hr j hjG
    have hMj := hM j hjG
    have hle : M j + κ * (ε₂⁻¹ * Φ) ≤ Real.sqrt A * r j := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rwa [mul_pow, Real.sq_sqrt hA0.le]
    have hΦr : Φ ≤ ε₂ * r j := by
      have h : κ * (ε₂⁻¹ * Φ) ≤ κ * r j := by
        rw [hκ, add_mul _ _ (r j), ← hκ]
        linarith only [hle, hMj, hrj]
      exact (inv_mul_le_iff₀ hε₂.1).1 (le_of_mul_le_mul_left h (by linarith only [hκ1]))
    have hMr : M j ^ 2 ≤ A * r j ^ 2 :=
      (pow_le_pow_left₀ hMj (le_add_of_nonneg_right (hΦ'.trans hK)) 2).trans hj'
    have h := h3 j hjG hMr hΦr
    rwa [mul_div_right_comm, Real.mul_rpow (by positivity) hrj, ← mul_assoc, ← hr' j hj] at h

end ScalarMultifractal.Forced
