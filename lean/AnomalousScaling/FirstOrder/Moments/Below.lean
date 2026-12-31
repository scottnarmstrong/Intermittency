module

public import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The errors of a cube above the cutoff

The case `L'' < l` of the proof of Lemma `l.fo.moments` (`sections/13-first-order.tex:246-256`):
`ℰ_{s'}(Q; a_L, σ̄_L)²` is the sum of the maxima of `𝔍` over `𝒬_k(Q)`. The scales `k ≤ L` and,
by subadditivity, the scales `L < k ≤ L + C_hom` are bounded by the errors of index `s'/2` of
the cubes of scale `L`; the scales above by Lemma `l.pre.homog`(c).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem foCells_card {l : ℤ} (n : ℕ) :
    ((finite_cellIndex d (l - n) l).toFinset.card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * n) := by
  have hk : l - (n : ℤ) ≤ l := by lia
  rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d (l - n) l), ncard_cellIndex_eq hk,
    descendantsAtScale_eq_descendantsAtDepth _ (show l - (n : ℤ) ≤ (originCube d l).scale from hk),
    show ((originCube d l).scale - (l - (n : ℤ))).toNat = n by
      change (l - (l - (n : ℤ))).toNat = n
      lia,
    descendantsAtDepth_card]
  push_cast
  rw [← pow_mul, ← Real.rpow_natCast]
  push_cast
  rfl

/-- `J` of a cube is at most the maximum of `J` over its triadic subcubes (subadditivity,
ABK26 (2.15)). -/
private theorem foCoarseJ_le_sSup [NeZero d] {c : Vec d} {k j : ℤ} (hjk : j ≤ k)
    {a : CoeffField d} (ha : IsUniformlyElliptic (cube c k) a) {σ : ℝ} (hσ : 0 < σ) :
    coarseJ (cube c k) a σ ≤ sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes 1 c k j) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have ha' : IsUniformlyElliptic (rotCube 1 c k) a := by rwa [compare_rotCube_one]
  have hF := isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull h1 ha')
  rw [sSup_coarseJ_triadicSubcubes h1 hF hjk hσ]
  have hJ : coarseJ (cube c k) a σ = normalizedBlockResponseMax (originCube d k)
      (cubeFamily k (rigidPull 1 c a)) (σ • (1 : Mat d)) := by
    rw [← compare_rotCube_one, show rotCube (1 : Mat d) c k =
        matVecMul 1 '' (c +ᵥ openCubeSet (originCube d k)) from rfl,
      coarseJ_image_rigid h1, normalizedBlockResponseMax_eq_coarseJ _ _ hσ]
    exact (coarseJ_congr_ae hF σ).symm
  rw [hJ]
  exact normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale_of_le
    (originCube d k) hjk _ _

/-- The maxima of `J` over `𝒬_{l-n}(x + □_l)` for `l - n ≤ L + K`, in terms of the errors of
index `s/2` of the cubes of scale `L = l - N`. -/
private theorem foLow_le [NeZero d] {x : Vec d} {l L : ℤ} {N n : ℕ} (hN : (N : ℤ) = l - L)
    {a : CoeffField d} (ha : IsUniformlyElliptic (cube x l) a) {s σ : ℝ} (hs : 0 < s)
    (hσ : 0 < σ) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ z ∈ cellIndex d L l,
      homogErrorS (s / 2) 1 (x + (3 : ℝ) ^ L • fun i ↦ (z i : ℝ)) L a σ ^ 2 ≤ X) :
    sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes 1 x l (l - n)) ≤
      (1 - (3 : ℝ) ^ (-s))⁻¹ * (3 : ℝ) ^ (s * (n - N : ℕ)) * X := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hr : (3 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  have hr0 : 0 < (3 : ℝ) ^ (-s) := Real.rpow_pos_of_pos three_pos _
  have hA1 : 1 ≤ (1 - (3 : ℝ) ^ (-s))⁻¹ :=
    (one_le_inv₀ (by linarith only [hr])).2 (by linarith only [hr0])
  have hpow : 1 ≤ (3 : ℝ) ^ (s * (n - N : ℕ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hs.le (Nat.cast_nonneg _))
  have hLl : L ≤ l := by lia
  have hell : ∀ (c : Vec d) (k : ℤ), cube c k ⊆ cube x l → IsUniformlyElliptic (cube c k) a :=
    fun c k h ↦ compare_isUniformlyElliptic_mono ha h
  have hsubL : ∀ z ∈ cellIndex d L l,
      cube (x + (3 : ℝ) ^ L • fun i ↦ (z i : ℝ)) L ⊆ cube x l := fun z hz ↦ by
    have h := perturb_subcube_subset 1 x hLl hz
    rwa [compare_rotCube_one, compare_rotCube_one] at h
  refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (zero_le_one.trans hA1)
    (zero_le_one.trans hpow)) hX0)
  rintro _ ⟨Q, ⟨z, hz, rfl⟩, rfl⟩
  have hk : l - (n : ℤ) ≤ l := by lia
  have hQsub : cube (x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ)) (l - n) ⊆ cube x l := by
    have h := perturb_subcube_subset 1 x hk hz
    rwa [compare_rotCube_one, compare_rotCube_one] at h
  change coarseJ (rotCube 1 (x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ)) (l - n)) a σ ≤ _
  rw [compare_rotCube_one]
  rcases le_or_gt N n with hNn | hnN
  · -- below the cutoff
    have hkL : l - (n : ℤ) ≤ L := by lia
    obtain ⟨⟨⟨v, hv⟩, ⟨w, hw⟩⟩, hvw⟩ :=
      (AnomalousScaling.Proof.blockCellEquiv (d := d) hkL hLl).surjective ⟨z, hz⟩
    have hz' : v + w = z := by
      have h := congrArg Subtype.val hvw
      rwa [AnomalousScaling.Proof.blockCellEquiv_apply_val] at h
    have hm : (L - (l - (n : ℤ))).toNat = n - N := by lia
    choose u hu using hv.1
    rw [hm] at hu
    have h3 : (3 : ℝ) ^ L = (3 : ℝ) ^ (l - (n : ℤ)) * (3 : ℝ) ^ (n - N) := by
      rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
      congr 1
      lia
    have hcentre : (x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ)) =
        (x + (3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) +
          (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (w i : ℝ) := by
      funext i
      simp only [← hz', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu i, h3]
      push_cast
      ring
    have huL : u ∈ cellIndex d L l := by
      have h : ((3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) =
          (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (v i : ℝ) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, hu i, h3]
        push_cast
        ring
      change ((3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) ∈ openCubeSet (originCube d l)
      rw [h]
      exact hv.2
    set c := x + (3 : ℝ) ^ L • fun i ↦ (u i : ℝ) with hc
    have hac : IsUniformlyElliptic (rotCube 1 c L) a := by
      rw [compare_rotCube_one]
      exact hell _ _ (hsubL u huL)
    have hsum := hasSum_homogErrorS_sq h1 hac (half_pos hs) hσ
    rw [show -(2 * (s / 2)) = -s by ring] at hsum
    have hLm : L - ((n - N : ℕ) : ℤ) = l - n := by lia
    have hfin : (triadicSubcubes (1 : Mat d) c L (l - n)).Finite := by
      refine ((finite_cellIndex d (l - n) L).image fun y ↦
        rotCube (1 : Mat d) (c + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (y i : ℝ)) (l - n)).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    have hmem : coarseJ (cube (c + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (w i : ℝ)) (l - n)) a σ ≤
        sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes 1 c L (L - ((n - N : ℕ) : ℤ))) := by
      rw [hLm, ← compare_rotCube_one]
      exact le_csSup (hfin.image _).bddAbove ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hterm := le_hasSum hsum (n - N) fun j _ ↦ mul_nonneg
      (mul_nonneg (sub_nonneg.2 hr.le) (Real.rpow_nonneg zero_le_three _))
      (Real.sSup_nonneg fun _ ⟨Q, _, h⟩ ↦ h ▸ coarseJ_nonneg Q a σ)
    have hB := ((mul_le_mul_of_nonneg_left hmem (mul_nonneg (sub_nonneg.2 hr.le)
      (Real.rpow_nonneg zero_le_three _))).trans hterm).trans (hX u huL)
    rw [hcentre]
    set J := coarseJ (cube (c + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (w i : ℝ)) (l - n)) a σ
    have hneg : (3 : ℝ) ^ (-s * (n - N : ℕ)) = ((3 : ℝ) ^ (s * (n - N : ℕ)))⁻¹ := by
      rw [neg_mul, Real.rpow_neg zero_le_three]
    rw [hneg, mul_assoc, inv_mul_eq_div] at hB
    rw [mul_assoc, le_inv_mul_iff₀ (by linarith only [hr])]
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hpow)] at hB
    exact hB.trans_eq (mul_comm _ _)
  · -- between the cutoff and the cube
    have hLk : L ≤ l - (n : ℤ) := by lia
    set c := x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ) with hc
    refine (foCoarseJ_le_sSup hLk (hell _ _ hQsub) hσ).trans ?_
    have h0 : n - N = 0 := by lia
    rw [h0, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    refine Real.sSup_le ?_ (mul_nonneg (zero_le_one.trans hA1) hX0)
    rintro _ ⟨Q, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨m, hm⟩ := Int.le.dest hLk
    set u : Fin d → ℤ := fun i ↦ 3 ^ m * z i + w i with hu
    have hcentre : (c + (3 : ℝ) ^ L • fun i ↦ (w i : ℝ)) =
        x + (3 : ℝ) ^ L • fun i ↦ (u i : ℝ) := by
      have h3 : (3 : ℝ) ^ (l - (n : ℤ)) = (3 : ℝ) ^ L * (3 : ℝ) ^ m := by
        rw [← hm, zpow_add₀ three_ne_zero, zpow_natCast]
      funext i
      simp only [hc, hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3]
      push_cast
      ring
    have hsub : cube (x + (3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) L ⊆ cube x l := by
      have h := perturb_subcube_subset 1 c hLk hw
      rw [compare_rotCube_one, compare_rotCube_one, hcentre] at h
      exact h.trans hQsub
    have huL : u ∈ cellIndex d L l := by
      have h : x + ((3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) ∈ cube x l := hsub (by
        have h := (compare_cube_domain (x + (3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) L).2.1
        obtain ⟨-, y, hy, -⟩ := h
        refine ⟨0, ?_, add_zero _⟩
        rw [mem_openCubeSet_originCube_iff]
        intro i
        have h3 : (0 : ℝ) < (3 : ℝ) ^ L := zpow_pos three_pos _
        constructor <;> simp only [Pi.zero_apply] <;> linarith only [h3])
      change ((3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) ∈ openCubeSet (originCube d l)
      rwa [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] at h
    change coarseJ (rotCube 1 (c + (3 : ℝ) ^ L • fun i ↦ (w i : ℝ)) L) a σ ≤ _
    rw [compare_rotCube_one, hcentre]
    have hac : IsUniformlyElliptic (rotCube 1 (x + (3 : ℝ) ^ L • fun i ↦ (u i : ℝ)) L) a := by
      rw [compare_rotCube_one]
      exact hell _ _ hsub
    have hJ := coarseJ_le_homogErrorS_sq h1 hac (half_pos hs) hσ
    rw [compare_rotCube_one] at hJ
    exact (hJ.trans (hX u huL)).trans (le_mul_of_one_le_left hX0 hA1)

/-- The pointwise splitting of `ℰ_s²` at the scale `L + K`. -/
private theorem foSplit_le [NeZero d] {x : Vec d} {l L : ℤ} {N K : ℕ} (hN : (N : ℤ) = l - L)
    {a : CoeffField d} (ha : IsUniformlyElliptic (cube x l) a) {s σ : ℝ} (hs : 0 < s)
    (hσ : 0 < σ) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ z ∈ cellIndex d L l,
      homogErrorS (s / 2) 1 (x + (3 : ℝ) ^ L • fun i ↦ (z i : ℝ)) L a σ ^ 2 ≤ X) :
    homogErrorS s 1 x l a σ ^ 2 ≤
      (∑ n ∈ Finset.range (N - K), (3 : ℝ) ^ (-(2 * s) * n) *
        sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes 1 x l (l - n))) +
      (1 - (3 : ℝ) ^ (-s))⁻¹ ^ 2 * (3 : ℝ) ^ (2 * s * K) * (3 : ℝ) ^ (-(2 * s) * N) * X := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have ha' : IsUniformlyElliptic (rotCube 1 x l) a := by rwa [compare_rotCube_one]
  have hr : (3 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  have hr0 : 0 ≤ (3 : ℝ) ^ (-s) := Real.rpow_nonneg zero_le_three _
  set A := (1 - (3 : ℝ) ^ (-s))⁻¹ with hA
  have hA0 : 0 ≤ A := inv_nonneg.2 (sub_nonneg.2 hr.le)
  set F : ℕ → ℝ := fun n ↦ sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes 1 x l (l - n))
  have hF0 : ∀ n, 0 ≤ F n := fun n ↦
    Real.sSup_nonneg fun _ ⟨Q, _, h⟩ ↦ h ▸ coarseJ_nonneg Q a σ
  set c := 1 - (3 : ℝ) ^ (-(2 * s)) with hc
  have hc0 : 0 ≤ c := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith only [hs]))
  have hc1 : c ≤ 1 := sub_le_self _ (Real.rpow_nonneg zero_le_three _)
  have hsum := hasSum_homogErrorS_sq h1 ha' hs hσ
  have hwF : ∀ n : ℕ, c * (3 : ℝ) ^ (-(2 * s) * n) * F n ≤ (3 : ℝ) ^ (-(2 * s) * n) * F n :=
    fun n ↦ mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg zero_le_three _) hc1) (hF0 n)
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add (N - K)]
  refine add_le_add (Finset.sum_le_sum fun n _ ↦ hwF n) ?_
  set B := A * (3 : ℝ) ^ (2 * s * K) * (3 : ℝ) ^ (-(2 * s) * N) * X with hB
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr).mul_left B
  have htail : ∀ m : ℕ, c * (3 : ℝ) ^ (-(2 * s) * (m + (N - K) : ℕ)) * F (m + (N - K)) ≤
      B * ((3 : ℝ) ^ (-s)) ^ m := by
    intro m
    set n := m + (N - K) with hn
    have hlow := foLow_le (n := n) hN ha hs hσ hX0 hX
    refine (hwF n).trans ((mul_le_mul_of_nonneg_left hlow
      (Real.rpow_nonneg zero_le_three _)).trans ?_)
    have hexp : -(2 * s) * (n : ℝ) + s * ((n - N : ℕ) : ℝ) ≤
        2 * s * K + -(2 * s) * N + -s * m := by
      have h1 : (N : ℝ) + m ≤ n + K := by exact_mod_cast (show N + m ≤ n + K by lia)
      have h2 : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by lia)
      have h3 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      rcases le_total N n with h | h
      · rw [Nat.cast_sub h]
        have h5 : (N : ℝ) + m ≤ n + 2 * K := by linarith only [h1, h3]
        linear_combination mul_le_mul_of_nonneg_left h5 hs.le
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, add_zero]
        have h5 : 2 * (N : ℝ) + m ≤ 2 * n + 2 * K := by linarith only [h1, h2]
        linear_combination mul_le_mul_of_nonneg_left h5 hs.le
    have hmain := Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num) hexp
    rw [Real.rpow_add three_pos, Real.rpow_add three_pos, Real.rpow_add three_pos,
      Real.rpow_mul_natCast zero_le_three (-s) m] at hmain
    have h := mul_le_mul_of_nonneg_left hmain (mul_nonneg hA0 hX0)
    rw [hB, ← hA]
    linear_combination h
  have hle := Summable.tsum_le_tsum htail
    (hsum.summable.comp_injective (add_left_injective (N - K))) hgeo.summable
  refine hle.trans_eq ?_
  rw [hgeo.tsum_eq, ← hA, hB]
  ring

/-- **`13:246-252`**: the moments of `ℰ_s(x + □_l; a_L, σ̄_L)²` for `L ≤ l`; here `N = l - L`. -/
theorem foBelow_eLpNorm_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∃ C Ch γ₀ : ℝ, 0 < C ∧ 1 ≤ Ch ∧ 0 < γ₀ ∧
        ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
          ∀ (L l : ℤ) (x : Vec d) (N : ℕ), (N : ℤ) = l - L → ∀ q : ℝ, 2 ≤ q →
            q + 2 * d * N ≤ (Ch * γ)⁻¹ →
            eLpNorm (fun ω ↦ ENNReal.ofReal
                (homogErrorS s 1 x l (coeffField M.nu L ω).toFun (sigmaBar M L) ^ 2))
              (ENNReal.ofReal (q / 2)) M.P.toMeasure ≤
            ENNReal.ofReal (C * γ * ((q + N) * (3 : ℝ) ^ (-(2 * s) * N) +
              ∑ n ∈ Finset.range N, (3 : ℝ) ^ (-(2 * s) * n) * (q + n) *
                (Real.exp (-(((N : ℝ) - n) / Chom)) + γ))) := by
  obtain ⟨Chom₀, hChom₀, hresp⟩ := foResponse_eLpNorm_le d cstar hcstar
  obtain ⟨Ce, γe, hCe, hγe, hmatch⟩ := foMatching_eLpNorm_le d cstar hcstar
  refine ⟨Chom₀, hChom₀, fun Chom hChom s hs hs1 ↦ ?_⟩
  obtain ⟨CJ, γJ, hCJ, hγJ, hJmom⟩ := hresp Chom hChom
  have hChom0 : 0 < Chom := by linarith only [hChom₀, hChom]
  set K : ℕ := ⌈Chom⌉₊ with hK
  have hr : (3 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  set A := (1 - (3 : ℝ) ^ (-s))⁻¹ with hA
  have hA0 : 0 < A := inv_pos.2 (sub_pos.2 hr)
  set B := A ^ 2 * (3 : ℝ) ^ (2 * s * K) with hB
  have hB0 : 0 < B := mul_pos (pow_pos hA0 2) (Real.rpow_pos_of_pos three_pos _)
  set C₁ := 3 * (Ce * (s / 2)⁻¹) ^ 2 * (2 * d + 1) with hC₁
  have hC₁0 : 0 < C₁ := by
    have := zero_lt_one.trans_le hCe
    positivity
  set C₂ := 3 * CJ * (d + 1) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨B * C₁ + C₂, Ce, min (min γe γJ) (s / 16), by positivity, hCe,
    lt_min (lt_min hγe hγJ) (by positivity), fun γ M hM hrot hγ L l x N hN q hq hqN ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hγe', hγJ'⟩, hγs⟩ := hγ
  set μ := M.P.toMeasure
  set σ := sigmaBar M L with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hell : ∀ (ω : ℤ → ShellField d) (y : Vec d) (k : ℤ),
      IsUniformlyElliptic (cube y k) (coeffField M.nu L ω).toFun := fun ω y k ↦
    coeffField_isUniformlyElliptic M.nu_pos L ω
      (compare_cube_domain y k).1.isBoundedDomain.isBounded
  set Z : ℕ → Finset (Fin d → ℤ) := fun n ↦ (finite_cellIndex d (l - n) l).toFinset with hZ
  set c : ℕ → (Fin d → ℤ) → Vec d :=
    fun n z ↦ x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ) with hc
  have hNL : l - (N : ℤ) = L := by lia
  set E : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun z ω ↦
    homogErrorS (s / 2) 1 (c N z) L (coeffField M.nu L ω).toFun σ with hE
  have hEm : ∀ z, Measurable (E z) := fun z ↦
    foMeasurable_homogErrorS M L _ L (half_pos hs) hσ
  have hE0 : ∀ z ω, 0 ≤ E z ω := fun z ω ↦ homogErrorS_nonneg (half_pos hs) ..
  set X : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ (Z N).sup fun z ↦ ENNReal.ofReal (E z ω ^ 2)
    with hX
  set J : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun n z ω ↦
    ENNReal.ofReal (coarseJ (cube (c n z) (l - n)) (coeffField M.nu L ω).toFun σ) with hJ
  have hJm : ∀ n z, Measurable (J n z) := fun n z ↦
    (foMeasurable_coarseJ M L _ _ _).ennreal_ofReal
  set G : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun n ω ↦ (Z n).sup fun z ↦ J n z ω with hG
  have hsupm : ∀ (t : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞),
      (∀ z, Measurable (f z)) → Measurable fun ω ↦ t.sup fun z ↦ f z ω := fun t f hf ↦ by
    simp only [Finset.sup_eq_iSup]
    exact Measurable.biSup _ t.countable_toSet fun z _ ↦ hf z
  have hXm : Measurable X := hsupm _ _ fun z ↦ ((hEm z).pow_const 2).ennreal_ofReal
  have hGm : ∀ n, Measurable (G n) := fun n ↦ hsupm _ _ fun z ↦ hJm n z
  have hq2 : 1 ≤ q / 2 := by linarith only [hq]
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := ENNReal.one_le_ofReal.2 hq2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hdN : 0 ≤ (d : ℝ) * N := mul_nonneg hd0 hN0
  -- the errors of the cubes of scale `L`
  have hXnorm : eLpNorm X (ENNReal.ofReal (q / 2)) μ ≤ ENNReal.ofReal (C₁ * γ * (q + N)) := by
    set P := (q + 2 * d * N) / 2 with hP
    have h2P : 2 * P = q + 2 * d * N := by rw [hP]; ring
    have hP1 : 1 ≤ 2 * P := by linarith only [h2P, hq, hdN]
    set τ := Ce * (s / 2)⁻¹ * Real.sqrt (2 * P * γ) with hτ
    have hτ0 : 0 ≤ τ := by
      have := zero_lt_one.trans_le hCe
      positivity
    have hone : ∀ z ∈ Z N, eLpNorm (fun ω ↦ ENNReal.ofReal (E z ω ^ 2)) (ENNReal.ofReal P) μ ≤
        ENNReal.ofReal (τ ^ 2) := by
      intro z _
      have h := hmatch γ M hM hrot hγe' L (c N z) (s / 2) (by linarith only [hγs])
        (by linarith only [hs1]) (2 * P) hP1 (h2P ▸ hqN)
      have heq : (fun ω ↦ ENNReal.ofReal (E z ω ^ 2)) = fun ω ↦ ‖E z ω‖ₑ ^ (2 : ℝ) := by
        funext ω
        rw [Real.enorm_of_nonneg (hE0 z ω), ENNReal.rpow_two, ENNReal.ofReal_pow (hE0 z ω)]
      rw [heq, eLpNorm_enorm_rpow _ (hEm z).aestronglyMeasurable two_pos,
        ← ENNReal.ofReal_mul (by linarith only [hP1]), mul_comm P, ENNReal.ofReal_pow hτ0,
        ← ENNReal.rpow_two]
      exact ENNReal.rpow_le_rpow h zero_le_two
    have h := foSup_eLpNorm_le (Z N) (μ := μ)
      (fun z _ ↦ ((hEm z).pow_const 2).ennreal_ofReal) (r := q / 2) (P := P)
      (by linarith only [hq]) (by linarith only [hP, hdN])
      (by
        rw [foCells_card]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith only [hP, hq]) hone
    refine h.trans ?_
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul zero_le_three]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hτ, mul_pow, Real.sq_sqrt (mul_nonneg (zero_le_one.trans hP1) hγ0.le), h2P, hC₁]
    have h : q + 2 * d * N ≤ (2 * d + 1) * (q + N) := by
      have := mul_nonneg hd0 (zero_le_two.trans hq)
      linarith only [this, hN0]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hγ0.le)
      (show 0 ≤ 3 * (Ce * (s / 2)⁻¹) ^ 2 by positivity)
    linear_combination this
  -- the scales above `L + K`
  have hGnorm : ∀ n ∈ Finset.range (N - K), eLpNorm (G n) (ENNReal.ofReal (q / 2)) μ ≤
      ENNReal.ofReal (C₂ * γ * ((q + n) * (Real.exp (-(((N : ℝ) - n) / Chom)) + γ))) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hnN : n ≤ N := by lia
    set r := q + d * n with hrdef
    have hdn : 0 ≤ (d : ℝ) * n := mul_nonneg hd0 (Nat.cast_nonneg _)
    have hr1 : 1 ≤ r := by linarith only [hrdef, hq, hdn]
    have hrγ : r ≤ γ⁻¹ := by
      have h : (d : ℝ) * n ≤ 2 * d * N := by
        have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hnN) hd0
        linarith only [this, hdN]
      refine le_trans (by linarith only [h, hrdef] : r ≤ q + 2 * d * N) (hqN.trans ?_)
      exact inv_anti₀ hγ0 (le_mul_of_one_le_left hγ0.le hCe)
    have hkL : ((l - (n : ℤ) : ℤ) : ℝ) - L = (N : ℝ) - n := by
      have h : (l - (n : ℤ)) - L = (N : ℤ) - n := by lia
      exact_mod_cast h
    have hChomk : Chom < ((l - (n : ℤ) : ℤ) : ℝ) - L := by
      rw [hkL, lt_sub_iff_add_lt]
      have h : ((K : ℝ)) + n < N := by exact_mod_cast (show K + n < N by lia)
      linarith only [h, hK ▸ Nat.le_ceil Chom]
    have hone : ∀ z ∈ Z n, eLpNorm (J n z) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal
        (CJ * γ * r * (Real.exp (-(((N : ℝ) - n) / Chom)) + γ)) := by
      intro z _
      have h := hJmom γ M hM hrot hγJ' (l - n) L (c n z) hChomk r hr1 hrγ
      rwa [hkL] at h
    have h := foSup_eLpNorm_le (Z n) (μ := μ) (fun z _ ↦ hJm n z) (r := q / 2) (P := r)
      (by linarith only [hq]) (by linarith only [hrdef, hq, hdn])
      (by
        rw [foCells_card]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith only [hrdef, hq])) hone
    refine h.trans ?_
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul zero_le_three]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : 0 ≤ Real.exp (-(((N : ℝ) - n) / Chom)) + γ :=
      add_nonneg (Real.exp_pos _).le hγ0.le
    have hrq : r ≤ (d + 1) * (q + n) := by
      have := mul_nonneg hd0 (zero_le_two.trans hq)
      linarith only [this, hrdef, show (0 : ℝ) ≤ n from Nat.cast_nonneg _]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrq he)
      (show 0 ≤ 3 * CJ * γ by positivity)
    rw [hC₂]
    linear_combination this
  -- the pointwise splitting
  set w : ℝ := B * (3 : ℝ) ^ (-(2 * s) * N) with hw
  have hw0 : 0 ≤ w := mul_nonneg hB0.le (Real.rpow_nonneg zero_le_three _)
  set v : ℕ → ℝ := fun n ↦ (3 : ℝ) ^ (-(2 * s) * n) with hv
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ Real.rpow_nonneg zero_le_three _
  have hpoint : ∀ ω, ENNReal.ofReal
      (homogErrorS s 1 x l (coeffField M.nu L ω).toFun σ ^ 2) ≤
      ENNReal.ofReal w * X ω + ∑ n ∈ Finset.range (N - K), ENNReal.ofReal (v n) * G n ω := by
    intro ω
    have hXtop : X ω ≠ ∞ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ ↦
      ENNReal.ofReal_lt_top).ne
    have hGtop : ∀ n, G n ω ≠ ∞ := fun n ↦ ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ ↦
      ENNReal.ofReal_lt_top).ne
    have hXle : ∀ z ∈ cellIndex d L l, homogErrorS (s / 2) 1
        (x + (3 : ℝ) ^ L • fun i ↦ (z i : ℝ)) L (coeffField M.nu L ω).toFun σ ^ 2 ≤
          (X ω).toReal := by
      intro z hz
      have hzZ : z ∈ Z N := by
        simp only [hZ, Set.Finite.mem_toFinset, hNL]
        exact hz
      have h : ENNReal.ofReal (E z ω ^ 2) ≤ X ω :=
        Finset.le_sup (f := fun z ↦ ENNReal.ofReal (E z ω ^ 2)) hzZ
      have h' := (ENNReal.ofReal_le_iff_le_toReal hXtop).1 h
      simpa only [hE, hc, hNL] using h'
    have h := foSplit_le (K := K) hN (hell ω x l) hs hσ ENNReal.toReal_nonneg hXle
    have hF : ∀ n : ℕ, sSup ((fun Q ↦ coarseJ Q (coeffField M.nu L ω).toFun σ) ''
        triadicSubcubes 1 x l (l - n)) ≤ (G n ω).toReal := by
      intro n
      refine Real.sSup_le ?_ ENNReal.toReal_nonneg
      rintro _ ⟨Q, ⟨z, hz, rfl⟩, rfl⟩
      refine (ENNReal.ofReal_le_iff_le_toReal (hGtop n)).1 ?_
      have hzZ : z ∈ Z n := by
        simp only [hZ, Set.Finite.mem_toFinset]
        exact hz
      refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun z ↦ J n z ω) hzZ)
      simp only [hJ, hc, compare_rotCube_one]
    have hsumv : 0 ≤ ∑ n ∈ Finset.range (N - K), v n * (G n ω).toReal :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hv0 n) ENNReal.toReal_nonneg
    have h' : homogErrorS s 1 x l (coeffField M.nu L ω).toFun σ ^ 2 ≤
        w * (X ω).toReal + ∑ n ∈ Finset.range (N - K), v n * (G n ω).toReal := by
      refine h.trans (le_of_le_of_eq (add_le_add (Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (hF n) (hv0 n)) le_rfl) ?_)
      rw [add_comm, hw, hB]
    refine (ENNReal.ofReal_le_ofReal h').trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hw0 ENNReal.toReal_nonneg) hsumv,
      ENNReal.ofReal_mul hw0, ENNReal.ofReal_toReal hXtop,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hv0 n) ENNReal.toReal_nonneg]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by
      rw [ENNReal.ofReal_mul (hv0 n), ENNReal.ofReal_toReal (hGtop n)])
  have hmul : ∀ (t : ℝ) (f : (ℤ → ShellField d) → ℝ≥0∞), Measurable f →
      eLpNorm (fun ω ↦ ENNReal.ofReal t * f ω) (ENNReal.ofReal (q / 2)) μ ≤
        ENNReal.ofReal t * eLpNorm f (ENNReal.ofReal (q / 2)) μ := fun t f hf ↦ by
    have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (f := fun ω ↦ ENNReal.ofReal t * f ω) (g := f) (c := t.toNNReal) (μ := μ)
      (hf.const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ le_of_eq rfl) (ENNReal.ofReal (q / 2))
    exact h
  have hsm : Measurable fun ω ↦
      ENNReal.ofReal (homogErrorS s 1 x l (coeffField M.nu L ω).toFun σ ^ 2) :=
    ((foMeasurable_homogErrorS M L x l hs hσ).pow_const 2).ennreal_ofReal
  have htotal : eLpNorm (fun ω ↦
        ENNReal.ofReal (homogErrorS s 1 x l (coeffField M.nu L ω).toFun σ ^ 2))
      (ENNReal.ofReal (q / 2)) μ ≤
      ENNReal.ofReal w * ENNReal.ofReal (C₁ * γ * (q + N)) +
        ∑ n ∈ Finset.range (N - K), ENNReal.ofReal (v n) *
          ENNReal.ofReal (C₂ * γ * ((q + n) * (Real.exp (-(((N : ℝ) - n) / Chom)) + γ))) := by
    have h1 : eLpNorm (fun ω ↦
        ENNReal.ofReal (homogErrorS s 1 x l (coeffField M.nu L ω).toFun σ ^ 2))
        (ENNReal.ofReal (q / 2)) μ ≤
        eLpNorm ((fun ω ↦ ENNReal.ofReal w * X ω) +
          ∑ n ∈ Finset.range (N - K), fun ω ↦ ENNReal.ofReal (v n) * G n ω)
          (ENNReal.ofReal (q / 2)) μ := by
      refine eLpNorm_mono_enorm hsm.aestronglyMeasurable fun ω ↦ ?_
      simp only [enorm_eq_self, Pi.add_apply, Finset.sum_apply]
      exact hpoint ω
    refine h1.trans ((eLpNorm_add_le hq1).trans (add_le_add ?_ ?_))
    · exact (hmul w X hXm).trans (mul_le_mul' le_rfl hXnorm)
    · refine (eLpNorm_sum_le hq1).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      exact (hmul (v n) (G n) (hGm n)).trans (mul_le_mul' le_rfl (hGnorm n hn))
  refine htotal.trans ?_
  set T : ℕ → ℝ := fun n ↦
    v n * (q + n) * (Real.exp (-(((N : ℝ) - n) / Chom)) + γ) with hT
  have hT0 : ∀ n, 0 ≤ T n := fun n ↦ mul_nonneg (mul_nonneg (hv0 n)
    (add_nonneg (zero_le_two.trans hq) (Nat.cast_nonneg _))) (add_nonneg (Real.exp_pos _).le hγ0.le)
  have hterm : ∀ n : ℕ, ENNReal.ofReal (v n) *
      ENNReal.ofReal (C₂ * γ * ((q + n) * (Real.exp (-(((N : ℝ) - n) / Chom)) + γ))) =
      ENNReal.ofReal (C₂ * γ * T n) := fun n ↦ by
    rw [← ENNReal.ofReal_mul (hv0 n), hT]
    congr 1
    ring
  have hqN0 : 0 ≤ q + N := add_nonneg (zero_le_two.trans hq) hN0
  have hfirst : 0 ≤ w * (C₁ * γ * (q + N)) :=
    mul_nonneg hw0 (mul_nonneg (mul_nonneg hC₁0.le hγ0.le) hqN0)
  have hrest : ∀ n, 0 ≤ C₂ * γ * T n := fun n ↦
    mul_nonneg (mul_nonneg hC₂0.le hγ0.le) (hT0 n)
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← ENNReal.ofReal_mul hw0,
    ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hrest n,
    ← ENNReal.ofReal_add hfirst (Finset.sum_nonneg fun n _ ↦ hrest n)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : ∑ n ∈ Finset.range (N - K), T n ≤ ∑ n ∈ Finset.range N, T n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.sub_le _ _))
      fun n _ _ ↦ hT0 n
  rw [← Finset.mul_sum]
  set S₁ := (q + N) * (3 : ℝ) ^ (-(2 * s) * N) with hS₁
  have hS₁0 : 0 ≤ S₁ := mul_nonneg hqN0 (Real.rpow_nonneg zero_le_three _)
  have hS₂0 : 0 ≤ ∑ n ∈ Finset.range N, T n := Finset.sum_nonneg fun n _ ↦ hT0 n
  have e1 : w * (C₁ * γ * (q + N)) = B * C₁ * γ * S₁ := by
    rw [hw, hS₁]
    ring
  rw [e1]
  have h1 := mul_nonneg (mul_nonneg hC₂0.le hγ0.le) hS₁0
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hB0.le hC₁0.le) hγ0.le) hS₂0
  have h3 := mul_le_mul_of_nonneg_left hsub (mul_nonneg hC₂0.le hγ0.le)
  change _ ≤ (B * C₁ + C₂) * γ * (S₁ + ∑ n ∈ Finset.range N, T n)
  linear_combination h1 + h2 + h3

end AnomalousScaling.FirstOrder
