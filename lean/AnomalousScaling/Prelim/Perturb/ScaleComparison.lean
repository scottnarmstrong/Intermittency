module

public import AnomalousScaling.Prelim.Defs.Weighted
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Comparing family and subcube errors

The geometric reweighting in AZ §5.4, source lines 183–185.
-/

public section

open Homogenization MeasureTheory

namespace AnomalousScaling

variable {d : ℕ}

/-- A subcube error at a faster discount is bounded by the family error.
The explicit discount ratio gives the factor of order s⁻¹ in source line 185. -/
theorem homogErrorS_sq_le_familyError_sq [NeZero d]
    {A : ℤ → Set (Set (Vec d))} {w : ℤ → ℝ} (hA : IsWeightedFamily A w)
    (hclosed : IsSubdivisionClosed A) {l k : ℤ} (hk : k ≤ l + 2)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hmem : rotCube R x k ∈ A k) {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x k) a)
    {σ s t : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ t)
    (hw : ∀ j ≤ l + 2, w j = (1 - (3 : ℝ) ^ (-(2 * s))) *
      (3 : ℝ) ^ (-(2 * s) * ((l - j : ℤ) : ℝ)))
    (hSum : Summable fun j ↦ w j * sSup ((fun Q ↦ coarseJ Q a σ) '' A j)) :
    homogErrorS t R x k a σ ^ 2 ≤
      ((1 - (3 : ℝ) ^ (-(2 * t))) / (1 - (3 : ℝ) ^ (-(2 * s))) *
        (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ))) * familyError A w a σ ^ 2 := by
  let f : ℤ → ℝ := fun j ↦ w j * sSup ((fun Q ↦ coarseJ Q a σ) '' A j)
  let g : ℕ → ℝ := fun n ↦ sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x k (k - n))
  let p : ℕ → ℤ := fun n ↦ k - (n : ℤ)
  let c (r : ℝ) := 1 - (3 : ℝ) ^ (-(2 * r))
  let C := (c t / c s) * (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ))
  have hc (r : ℝ) (hr : 0 < r) : 0 < c r :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (hc t (hs.trans_le hst)).le (hc s hs).le)
    (Real.rpow_nonneg three_pos.le _)
  have hpi : Function.Injective p := by
    intro m n h
    change k - (m : ℤ) = k - (n : ℤ) at h
    omega
  have hf (j : ℤ) : 0 ≤ f j := mul_nonneg (hA.2.2.2.1 j)
    (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q a σ)
  have hcomp (n : ℕ) :
      c t * (3 : ℝ) ^ (-(2 * t) * (n : ℝ)) * g n ≤ C * f (p n) := by
    have hsub := hclosed k R hR x hmem (p n) (show k - (n : ℤ) ≤ k by omega)
    have hmax : g n ≤ sSup ((fun Q ↦ coarseJ Q a σ) '' A (p n)) := by
      refine Real.sSup_le ?_ (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q a σ)
      rintro _ ⟨Q, hQ, rfl⟩
      exact le_csSup ((hA.2.1 (p n)).image _).bddAbove ⟨Q, hsub hQ, rfl⟩
    have hw' : C * w (p n) = c t * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) := by
      rw [hw _ (show k - (n : ℤ) ≤ l + 2 by omega)]
      change c t / c s * (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ)) *
        (c s * (3 : ℝ) ^ (-(2 * s) * ((l - (k - (n : ℤ)) : ℤ) : ℝ))) = _
      rw [mul_mul_mul_comm, div_mul_cancel₀ _ (hc s hs).ne', ← Real.rpow_add three_pos]
      congr 2
      push_cast
      ring
    change _ ≤ C * (w (p n) * _)
    rw [← mul_assoc, hw']
    refine mul_le_mul ?_ hmax
      (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q a σ) (mul_nonneg (hc t (hs.trans_le hst)).le (Real.rpow_nonneg three_pos.le _))
    apply mul_le_mul_of_nonneg_left _ (hc t (hs.trans_le hst)).le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have h₁ := hasSum_homogErrorS_sq hR ha (hs.trans_le hst) hσ
  have h₂ : Summable (fun n ↦ C * f (p n)) := (hSum.comp_injective hpi).mul_left _
  change _ ≤ C * (Real.sqrt (∑' j, f j)) ^ 2
  rw [Real.sq_sqrt (tsum_nonneg hf), ← h₁.tsum_eq]
  exact (h₁.summable.tsum_le_tsum hcomp h₂).trans (by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hSum hf hpi) hC)

end AnomalousScaling
