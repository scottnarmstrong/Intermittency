module

public import AnomalousScaling.Prelim.Defs.Weighted
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summing faster subcube discounts over a weighted family

The comparison in AZ §5.4, source line 192.
-/

public section

open Homogenization MeasureTheory

namespace AnomalousScaling

variable {d : ℕ}

theorem tsum_geometric_reindex {F : ℤ → ℝ} (hF : Summable F)
    (hF₀ : ∀ j, 0 ≤ F j) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) :
    (Summable fun k : ℤ ↦ ∑' n : ℕ, p ^ n * F (k - n)) ∧
      (∑' (k : ℤ) (n : ℕ), p ^ n * F (k - n)) = (1 - p)⁻¹ * ∑' k, F k := by
  let f (n : ℕ) (k : ℤ) := p ^ n * F (k - n)
  have he (n : ℕ) : (∑' k, f n k) = p ^ n * ∑' k, F k := by
    unfold f
    rw [tsum_mul_left]
    exact congrArg (p ^ n * ·) ((Equiv.subRight (n : ℤ)).tsum_eq F)
  have hrow (n : ℕ) : Summable (f n) := by
    have h : Summable (fun k : ℤ ↦ F ((Equiv.subRight (n : ℤ)) k)) :=
      (Equiv.subRight (n : ℤ)).summable_iff.2 hF
    exact h.mul_left _
  have hx : Summable fun a : ℕ × ℤ ↦ f a.1 a.2 := by
    have h₀ (a : ℕ × ℤ) : 0 ≤ f a.1 a.2 := mul_nonneg (pow_nonneg hp _) (hF₀ _)
    exact (summable_prod_of_nonneg h₀).2
      ⟨hrow, ((summable_geometric_of_lt_one hp hp₁).mul_right _).congr (fun n ↦ (he n).symm)⟩
  have hy : Summable (fun a : ℤ × ℕ ↦ f a.2 a.1) := hx.prod_symm
  have h₀ (a : ℤ × ℕ) : 0 ≤ f a.2 a.1 := mul_nonneg (pow_nonneg hp _) (hF₀ _)
  have hc : Summable fun k : ℤ ↦ ∑' n : ℕ, f n k := ((summable_prod_of_nonneg h₀).1 hy).2
  refine ⟨hc, ?_⟩
  change (∑' (k : ℤ) (n : ℕ), f n k) = _
  rw [Summable.tsum_comm (f := f) hx, tsum_congr he, tsum_mul_right,
    tsum_geometric_of_lt_one hp hp₁]

/-- Summing the squared error at the faster index t over the weighted
family costs only the ratio of two geometric discounts. -/
theorem tsum_family_homogErrorS_sq_le [NeZero d] {A : ℤ → Set (Set (Vec d))} {w : ℤ → ℝ}
    (hA : IsWeightedFamily A w) (hclosed : IsSubdivisionClosed A)
    {l : ℤ} (hAtop : ∀ k > l + 2, A k = ∅)
    {U : Set (Vec d)} {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    (hsub : ∀ k, ∀ Q ∈ A k, Q ⊆ U) {σ s t : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hst : s < t)
    (hw : ∀ j ≤ l + 2, w j = (1 - (3 : ℝ) ^ (-(2 * s))) *
      (3 : ℝ) ^ (-(2 * s) * ((l - j : ℤ) : ℝ)))
    (hSum : Summable fun j ↦ w j * sSup ((fun Q ↦ coarseJ Q a σ) '' A j)) :
    let M (k : ℤ) := sSup {z : ℝ |
      ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ x : Vec d,
        rotCube R x k ∈ A k ∧ z = homogErrorS t R x k a σ ^ 2}
    (Summable fun k ↦ w k * M k) ∧
      (∑' k, w k * M k) ≤ (1 - (3 : ℝ) ^ (-(2 * t))) /
        (1 - (3 : ℝ) ^ (-(2 * (t - s)))) * familyError A w a σ ^ 2 := by
  intro M
  let F : ℤ → ℝ := fun k ↦ w k * sSup ((fun Q ↦ coarseJ Q a σ) '' A k)
  let c := 1 - (3 : ℝ) ^ (-(2 * t))
  let p := (3 : ℝ) ^ (-(2 * (t - s)))
  have hp : 0 ≤ p := Real.rpow_nonneg three_pos.le _
  have hp₁ : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc : 0 ≤ c := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have hF (k : ℤ) : 0 ≤ F k := mul_nonneg (hA.2.2.2.1 k)
    (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q a σ)
  obtain ⟨hConv, hConvSum⟩ := tsum_geometric_reindex hSum hF hp hp₁
  have hlim (k : ℤ) : w k * M k ≤ c * ∑' n : ℕ, p ^ n * F (k - n) := by
    have hc₀ : 0 ≤ c * ∑' n : ℕ, p ^ n * F (k - n) :=
      mul_nonneg hc (tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hp _) (hF _))
    by_cases hk : k ≤ l + 2
    · have hkw : 0 < w k := by
        rw [hw k hk]
        exact mul_pos (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (by linarith))) (Real.rpow_pos_of_pos three_pos _)
      rw [← le_div_iff₀' hkw]
      refine Real.sSup_le ?_ (div_nonneg hc₀ hkw.le)
      rintro _ ⟨R, hR, x, hQ, rfl⟩
      rw [le_div_iff₀' hkw]
      have hU := hsub k (rotCube R x k) hQ
      have haQ : IsUniformlyElliptic (rotCube R x k) a := by
        obtain ⟨hm, lam, hlam, hae⟩ := ha
        exact ⟨fun i j ↦ (hm i j).mono_measure (Measure.restrict_mono hU le_rfl),
          lam, hlam, ae_restrict_of_ae_restrict_of_subset hU hae⟩
      have h := (hasSum_homogErrorS_sq hR haQ (hs.trans hst) hσ).mul_left (w k)
      rw [← h.tsum_eq, ← tsum_mul_left]
      have hpi : Function.Injective (fun n : ℕ ↦ k - (n : ℤ)) := by
        intro m n hm
        change k - (m : ℤ) = k - (n : ℤ) at hm
        omega
      have hS : Summable (fun n : ℕ ↦ c * (p ^ n * F (k - n))) := by
        refine (Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hp _) (hF _))
          (fun n ↦ ?_) (hSum.comp_injective hpi)).mul_left _
        exact mul_le_of_le_one_left (hF _) (pow_le_one₀ hp hp₁.le)
      refine h.summable.tsum_le_tsum (fun n ↦ ?_) hS
      have hkn : k - (n : ℤ) ≤ l + 2 := by omega
      have hratio : w k * (3 : ℝ) ^ (-(2 * t) * (n : ℝ)) = p ^ n * w (k - n) := by
        have hp' : p ^ n = (3 : ℝ) ^ (-(2 * (t - s)) * (n : ℝ)) :=
          (Real.rpow_mul_natCast three_pos.le _ _).symm
        rw [hw k hk, hw _ hkn, hp', mul_assoc, mul_left_comm ((3 : ℝ) ^ _),
          ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
        congr 2
        push_cast
        ring
      have hJ : sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x k (k - n)) ≤
          sSup ((fun Q ↦ coarseJ Q a σ) '' A (k - n)) := by
        refine Real.sSup_le ?_ (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q a σ)
        rintro _ ⟨Q, hQ', rfl⟩
        exact le_csSup ((hA.2.1 _).image _).bddAbove
          ⟨Q, hclosed k R hR x hQ _ (by omega) hQ', rfl⟩
      let J₁ := sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x k (k - n))
      let J₂ := sSup ((fun Q ↦ coarseJ Q a σ) '' A (k - n))
      change w k * (c * (3 : ℝ) ^ (-(2 * t) * (n : ℝ)) * J₁) ≤
        c * (p ^ n * (w (k - n) * J₂))
      calc
        _ = c * ((w k * (3 : ℝ) ^ (-(2 * t) * (n : ℝ))) * J₁) := by ring
        _ = c * ((p ^ n * w (k - n)) * J₁) := by rw [hratio]
        _ ≤ c * ((p ^ n * w (k - n)) * J₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ
            (mul_nonneg (pow_nonneg hp _) (hA.2.2.2.1 _))) hc
        _ = _ := by ring
    · have he : M k = 0 := by
        unfold M
        simp [hAtop k (lt_of_not_ge hk)]
      rw [he, mul_zero]
      exact hc₀
  have hM (k : ℤ) : 0 ≤ M k :=
    Real.sSup_nonneg fun _ ⟨_, _, _, _, he⟩ ↦ he ▸ sq_nonneg _
  have hsumM := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hA.2.2.2.1 k) (hM k))
    hlim (hConv.mul_left c)
  refine ⟨hsumM, (hsumM.tsum_le_tsum hlim (hConv.mul_left c)).trans_eq ?_⟩
  rw [tsum_mul_left, hConvSum]
  change c * ((1 - p)⁻¹ * ∑' k, F k) = c / (1 - p) * (Real.sqrt (∑' k, F k)) ^ 2
  rw [Real.sq_sqrt (tsum_nonneg hF), div_eq_mul_inv, mul_assoc]

end AnomalousScaling
