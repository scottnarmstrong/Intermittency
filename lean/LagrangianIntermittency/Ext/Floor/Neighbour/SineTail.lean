module

public import SpontaneousStochasticity.Cellpair.CubeSineDensity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Summability and decay of the higher Dirichlet modes

Powers of the discounted inverse Laplacian make the first cube mode dominate
the sum of all higher modes. -/

public section

open Filter SpontaneousStochasticity.Cellpair
open scoped Topology

namespace LagrangianIntermittency

private theorem floor_summable_product_nat {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ n, 0 ≤ w n)
    (d : ℕ) : Summable (fun k : Fin d → ℕ => ∏ i, w (k i)) := by
  classical
  have hp : Summable (fun k : Fin d × ℕ => w k.2) :=
    (summable_prod_of_nonneg fun k ↦ h0 k.2).2 ⟨fun _ ↦ hw, summable_of_hasFiniteSupport (Set.toFinite _)⟩
  let g (k : Fin d → ℕ) := Finset.univ.image fun i ↦ (i, k i)
  have hg : Function.Injective g := by
    intro k l he
    funext j
    have hj : (j, k j) ∈ g k := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    rw [he] at hj
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hj
    have hij : i = j := congrArg Prod.fst hi
    subst i
    exact (congrArg Prod.snd hi).symm
  have hs := (summable_finsetProd_of_summable_nonneg (fun k : Fin d × ℕ ↦ h0 k.2) hp).comp_injective hg
  refine hs.congr fun k ↦ ?_
  exact Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)

private theorem floor_sine_eigenvalue_ge {d : ℕ} (k : CellpairSineIndex d) :
    (d : ℝ) ≤ ∑ j : Fin d, (k.1 j : ℝ) ^ 2 := by
  calc
    (d : ℝ) = ∑ _ : Fin d, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
      have h : (1 : ℝ) ≤ k.1 j := by exact_mod_cast k.2 j
      nlinarith only [h, sq_nonneg ((k.1 j : ℝ) - 1)]

private theorem floor_sine_eigenvalue_gt {d : ℕ} (k : CellpairSineIndex d)
    (hk : k.1 ≠ fun _ ↦ 1) :
    (d : ℝ) < ∑ j : Fin d, (k.1 j : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, k.1 i ≠ 1 := by
    by_contra! h
    exact hk (funext h)
  calc
    (d : ℝ) = ∑ _ : Fin d, (1 : ℝ) := by simp
    _ < _ := Finset.sum_lt_sum (fun j _ ↦ by
      have h : (1 : ℝ) ≤ k.1 j := by exact_mod_cast k.2 j
      nlinarith only [h, sq_nonneg ((k.1 j : ℝ) - 1)]) ⟨i, Finset.mem_univ _, by
        have h : (2 : ℝ) ≤ k.1 i := by exact_mod_cast (show 2 ≤ k.1 i by have := k.2 i; omega)
        nlinarith only [h, sq_nonneg ((k.1 i : ℝ) - 2)]⟩

/-- After sufficiently many discounted resolvent steps, the total of the
higher-mode weights, relative to the first-mode weight, is as small as desired. -/
theorem floor_discounted_sineTail (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, d ≤ n ∧
      Summable (fun k : CellpairSineIndex d =>
        ((1 + Real.pi ^ 2 * d) / (1 + cellpairDirichletEigenvalue 1 k.1)) ^ n) ∧
      (∑' k : {k : CellpairSineIndex d // k.1 ≠ fun _ ↦ 1},
        ((1 + Real.pi ^ 2 * d) / (1 + cellpairDirichletEigenvalue 1 k.1.1)) ^ n) < ε := by
  let A : ℝ := 1 + Real.pi ^ 2 * d
  let D (k : CellpairSineIndex d) : ℝ := 1 + cellpairDirichletEigenvalue 1 k.1
  let r (k : CellpairSineIndex d) := A / D k
  have hA : 0 < A := by dsimp [A]; positivity
  have hD (k : CellpairSineIndex d) :
      D k = 1 + Real.pi ^ 2 * ∑ j : Fin d, (k.1 j : ℝ) ^ 2 := by
    simp [D, cellpairDirichletEigenvalue]
  have hpos (k : CellpairSineIndex d) : 0 < D k := by rw [hD]; positivity
  have h01 (k : CellpairSineIndex d) : r k ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hA (hpos k), (div_le_one (hpos k)).2 (by
      rw [hD]; exact add_le_add_right (mul_le_mul_of_nonneg_left (floor_sine_eigenvalue_ge k) (sq_nonneg Real.pi)) 1)⟩
  have hstrict (k : {k : CellpairSineIndex d // k.1 ≠ fun _ ↦ 1}) : r k.1 < 1 := by
    apply (div_lt_one (hpos k.1)).2
    rw [hD]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (floor_sine_eigenvalue_gt k.1 k.2)
      (sq_pos_of_pos Real.pi_pos)) 1
  have hprod := floor_summable_product_nat
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)) (fun n ↦ inv_nonneg.mpr (sq_nonneg (n : ℝ))) d
  have hbound : Summable (fun k : CellpairSineIndex d => (r k) ^ d) := by
    apply ((hprod.comp_injective Subtype.val_injective).mul_left (A ^ d)).of_nonneg_of_le
    · exact fun k ↦ pow_nonneg (h01 k).1.le _
    · intro k
      simp only [Function.comp_apply, r, div_pow]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA.le _)
      rw [Finset.prod_inv_distrib]
      apply inv_anti₀ (Finset.prod_pos fun i _ ↦ by
        have h : (0 : ℝ) < k.1 i := by exact_mod_cast k.2 i
        positivity)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
          (g := fun _ ↦ D k) (fun j _ ↦ sq_nonneg (k.1 j : ℝ)) fun j _ ↦ by
          have h := Finset.single_le_sum (f := fun i : Fin d => (k.1 i : ℝ) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
          rw [hD]
          have hp : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          exact h.trans (le_add_of_nonneg_of_le zero_le_one
            (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hp)))
  have htend : Tendsto (fun n : ℕ =>
      ∑' k : {k : CellpairSineIndex d // k.1 ≠ fun _ ↦ 1}, r k.1 ^ n) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (hbound.comp_injective Subtype.val_injective)
        (g := fun _ ↦ 0)
        (fun k ↦ tendsto_pow_atTop_nhds_zero_of_lt_one (h01 k.1).1.le (hstrict k))
        (eventually_atTop.mpr ⟨d, fun n hn k ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h01 k.1).1.le _)]
          exact pow_le_pow_of_le_one (h01 k.1).1.le (h01 k.1).2 hn⟩))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_lt_const hε)
  refine ⟨max d N, le_max_left _ _, ?_, hN _ (le_max_right _ _)⟩
  exact hbound.of_nonneg_of_le (fun k ↦ pow_nonneg (h01 k).1.le _) (fun k ↦
    pow_le_pow_of_le_one (h01 k).1.le (h01 k).2 (le_max_left _ _))

end LagrangianIntermittency
