module

public import AnomalousScaling.Prelim.Defs.Error
import Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverDepth
import Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Translation
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import AnomalousScaling.Prelim.Perturb.SmoothTransport

/-!
# The two-generation cube split for AZ 05:274

Subadditivity bounds the coarse generations by the finest responses on the
chosen generation. The fine-scale series splits over the descendants.
-/

public section

open Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.ErrorComparison
open Algsuperdiff.Section3.Provider.Homogenization

open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

/-- The squared error on a triadic cube is at most twice the sum of the
squared errors on the cubes two generations down. -/
theorem pre_count_triadic_error_sq_le_two_generations (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (a₀ : Mat d) {s : ℝ} (hs : 0 < s) :
    HomogenizationErrorOnCube Q s .infinity (.finite 2) F a₀ ^ 2 ≤
      2 * ∑ P ∈ descendantsAtScale Q (Q.scale - 2),
        HomogenizationErrorOnCube P s .infinity (.finite 2) F a₀ ^ 2 := by
  classical
  let k := Q.scale - 2
  let D := descendantsAtScale Q k
  let w := Ch02.geometricWeight s 2
  let f (P : TriadicCube d) (n : ℕ) :=
    Ch02.maxDescendantNormalizedBlockResponseAtScale P (P.scale - n) F a₀
  let E (P : TriadicCube d) := HomogenizationErrorOnCube P s .infinity (.finite 2) F a₀
  let B := ∑ P ∈ D, E P ^ 2
  have hw (n : ℕ) : 0 ≤ w n := by
    rw [show w n = Homogenization.geometricWeight s 2 n from Ch02.geometricWeight_eq_old ..]
    exact Homogenization.geometricWeight_nonneg n (by positivity)
  have hf (P : TriadicCube d) (n : ℕ) : 0 ≤ f P n :=
    Ch02.maxDescendantNormalizedBlockResponseAtScale_nonneg P (by omega) F a₀
  have hSm (P : TriadicCube d) : Summable (fun n ↦ w n * f P n) :=
    summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale P F a₀ hs
  have hB (n : ℕ) : f Q (2 + n) ≤ ∑ P ∈ D, f P n := by
    let j := Q.scale - (2 + n : ℕ)
    have hj : j ≤ k := by dsimp [j, k]; omega
    change Ch02.maxDescendantNormalizedBlockResponseAtScale Q j F a₀ ≤ _
    unfold Ch02.maxDescendantNormalizedBlockResponseAtScale Ch02.finsetSupReal
    refine Real.sSup_le ?_ (Finset.sum_nonneg fun P _ ↦ hf P n)
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨P, hP, hSP⟩ := ObservationScaleFiniteCoverInternal.exists_mem_descendantsAtScale_split
      (show k ≤ Q.scale by dsimp [k]; omega) hj hS
    have hPk := descendant_scale_eq_of_mem_descendantsAtScale hP
    have hjP : j = P.scale - n := by rw [hPk]; dsimp [j, k]; omega
    have h := Ch02.normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale F a₀ hSP
    rw [hjP] at h
    exact h.trans (Finset.single_le_sum (fun P _ ↦ hf P n) hP)
  have hTop (P : TriadicCube d) : f P 0 ≤ E P ^ 2 := by
    have h := rpow_half_normalizedBlockResponseMax_le_homogenizationErrorOnCube_infinity_finite
      P F a₀ hs (show (1 : ℝ) ≤ 2 by norm_num)
    change Ch02.normalizedBlockResponseMax P F a₀ ^ (1 / 2 : ℝ) ≤ E P at h
    rw [← Real.sqrt_eq_rpow] at h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Ch02.normalizedBlockResponseMax_nonneg P F a₀)] at hh
    simpa only [f, Nat.cast_zero, sub_zero, Ch02.maxDescendantNormalizedBlockResponseAtScale_self] using hh
  have hcoarse (n : ℕ) (hn : n ∈ Finset.range 2) : f Q n ≤ B := by
    have hn' := Finset.mem_range.1 hn
    have h := Ch02.maxDescendantNormalizedBlockResponseAtScale_le_of_le Q
      (k := k) (l := Q.scale - n) (by dsimp [k]; omega) (by omega) F a₀
    exact h.trans ((hB 0).trans (Finset.sum_le_sum fun P _ ↦ hTop P))
  have hW : ∑ n ∈ Finset.range 2, w n ≤ 1 := by
    let r := (3 : ℝ) ^ (-s * 2)
    have h₀ : w 0 = 1 - r := by
      simp only [w, r, Ch02.geometricWeight, Ch02.geometricDiscount, Real.rpow_eq_pow,
        Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have h₁ : w 1 = (1 - r) * r := by
      simp only [w, r, Ch02.geometricWeight, Ch02.geometricDiscount, Real.rpow_eq_pow,
        Nat.cast_one, mul_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀, h₁]
    nlinarith only [sq_nonneg r]
  have hcoarse' : ∑ n ∈ Finset.range 2, w n * f Q n ≤ B := calc
    _ ≤ ∑ n ∈ Finset.range 2, w n * B :=
      Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hcoarse n hn) (hw n)
    _ = (∑ n ∈ Finset.range 2, w n) * B := (Finset.sum_mul ..).symm
    _ ≤ B := mul_le_of_le_one_left (Finset.sum_nonneg fun P _ ↦ sq_nonneg (E P)) hW
  have hws (n : ℕ) : w (n + 2) ≤ w n := by
    simp only [w, Ch02.geometricWeight, Ch02.geometricDiscount, Real.rpow_eq_pow]
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        push_cast
        linarith only [hs])) ?_
    exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have ht : ∑' n : ℕ, w (n + 2) * f Q (n + 2) ≤ B := by
    have h := (summable_nat_add_iff (f := fun n ↦ w n * f Q n) 2).2 (hSm Q)
    calc
      _ ≤ ∑' n : ℕ, ∑ P ∈ D, w n * f P n := h.tsum_le_tsum (fun n ↦ by
        rw [← Finset.mul_sum]
        exact mul_le_mul (hws n) (by rw [Nat.add_comm n 2]; exact hB n) (hf Q _) (hw n))
        (summable_sum fun P _ ↦ hSm P)
      _ = B := by
        rw [Summable.tsum_finsetSum (fun P _ ↦ hSm P)]
        exact Finset.sum_congr rfl fun P _ ↦
          (homogenizationErrorOnCube_infinity_two_sq_eq_tsum P hs F a₀).symm
  change E Q ^ 2 ≤ 2 * B
  rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hs F a₀,
    ← (hSm Q).sum_add_tsum_nat_add 2, two_mul]
  exact add_le_add hcoarse' ht

theorem count_blockResponse_eq {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l k : ℤ} {a : CoeffField d} {F : TriadicCoeffFamily d}
    (hF : IsFamilyOn F l (rigidPull R x a)) (hk : k ≤ l) {P : TriadicCube d}
    (hP : P ∈ descendantsAtScale (originCube d l) k) {σ : ℝ} (hσ : 0 < σ) :
    Ch02.normalizedBlockResponseMax P F (σ • (1 : Mat d)) =
      coarseJ (rotCube R (x + triadicCubeShift P) P.scale) a σ := by
  have hC : openCubeSet P = triadicCubeShift P +ᵥ openCubeSet (originCube d P.scale) := by
    rw [openCubeSet_eq_translateSet_originCube_of_triadicCube]
    ext y
    rw [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]
  have hset : rotCube R (x + triadicCubeShift P) P.scale =
      matVecMul R '' (x +ᵥ openCubeSet P) := by
    rw [hC, vadd_vadd]
    rfl
  rw [hset, coarseJ_image_rigid hR, normalizedBlockResponseMax_eq_coarseJ F _ hσ,
    coarseJ_congr_ae (hF.coeffOn_aeeq hk hP)]

theorem count_child_error_eq {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l k : ℤ} {a : CoeffField d} {F : TriadicCoeffFamily d}
    (ha : IsUniformlyElliptic (rotCube R x l) a)
    (hF : IsFamilyOn F l (rigidPull R x a)) (hk : k ≤ l) {P : TriadicCube d}
    (hP : P ∈ descendantsAtScale (originCube d l) k) (s : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HomogenizationErrorOnCube P s .infinity (.finite 2) F (σ • (1 : Mat d)) =
      homogErrorS s R (x + triadicCubeShift P) k a σ := by
  have hPk := descendant_scale_eq_of_mem_descendantsAtScale hP
  let c := x + triadicCubeShift P
  have hz : P.index ∈ cellIndex d k l := by
    have := (Algsuperdiff.Section4.Provider.Annular.mem_descendantsAtScale_originCube_iff hk P).1 hP
    exact this.2
  have hshift : triadicCubeShift P = (3 : ℝ) ^ k • fun i ↦ (P.index i : ℝ) := by
    ext i
    simp [triadicCubeShift, cubeScaleFactor, hPk, mul_comm]
  have hq : rotCube R c k ⊆ rotCube R x l := by
    dsimp only [c]
    rw [hshift]
    exact perturb_subcube_subset R x hk hz
  obtain ⟨G, hG⟩ := exists_isFamilyOn_rigidPull hR (perturb_elliptic_restrict ha hq)
  change _ = homogError s .infinity (.finite 2) R c k a σ
  rw [homogError_eq hG]
  have hP' : P = translateCube P.index (originCube d k) := by
    cases P
    simp_all [translateCube, originCube]
  conv_lhs => rw [hP']
  apply HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
  intro n S hS
  have hkS : k - (n : ℤ) ≤ k := by omega
  have hscale : S.scale = k - (n : ℤ) := descendant_scale_eq_of_mem_descendantsAtScale hS
  let S' := translateCube (descendantTranslationShift n P.index) S
  have hS' : S' ∈ descendantsAtScale P (k - (n : ℤ)) := by
    rw [hP', descendantsAtScale_translateCube _ _ (show k - (n : ℤ) ≤ (originCube d k).scale from hkS)]
    refine Finset.mem_image.2 ⟨S, hS, ?_⟩
    congr 2
    change (k - (k - (n : ℤ))).toNat = n
    omega
  have hSS' := mem_descendantsAtScale_trans hP hS'
  have h₁ := count_blockResponse_eq hR hF (hkS.trans hk) hSS' hσ
  have h₂ := count_blockResponse_eq hR hG hkS hS hσ
  rw [h₁, h₂]
  have hSscale : S'.scale = S.scale := rfl
  rw [hSscale]
  congr 2
  have hpow : (3 : ℝ) ^ S.scale * (3 : ℝ) ^ n = (3 : ℝ) ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ three_pos.ne', hscale]
    congr 1
    omega
  have hce : triadicCubeShift S' = triadicCubeShift P + triadicCubeShift S := by
    rw [hshift]
    ext i
    simp only [S', triadicCubeShift, translateCube, descendantTranslationShift, cubeScaleFactor,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    calc
      _ = (3 : ℝ) ^ S.scale * (3 : ℝ) ^ n * (P.index i : ℝ) +
          (S.index i : ℝ) * (3 : ℝ) ^ S.scale := by ring
      _ = _ := by rw [hpow]
  rw [hce, ← add_assoc]

/-- The subcube decomposition used before applying the homogenization moments
at scale two below the observation scale. -/
theorem pre_count_cube_error_sq_le_two_generations {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ}
    {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) :
    homogErrorS s R x l a σ ^ 2 ≤ 2 *
      ∑ P ∈ descendantsAtScale (originCube d l) (l - 2),
        homogErrorS s R (x + triadicCubeShift P) (l - 2) a σ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  change homogError s .infinity (.finite 2) R x l a σ ^ 2 ≤ _
  rw [homogError_eq hF]
  refine (pre_count_triadic_error_sq_le_two_generations (originCube d l) F _ hs).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [count_child_error_eq hR ha hF (by omega) hP s hσ]

end AnomalousScaling
