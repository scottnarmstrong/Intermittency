module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Subdivision
import AnomalousScaling.Prelim.Perturb.FamilySummable
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Shared.CubeFamily
import AnomalousScaling.Root.ExpA.Dilution
import AnomalousScaling.Weighted.TransferB.BadPrelim
import AnomalousScaling.Exports.ABKCellP3
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.Geometry

/-! # The error of a cube through the error of a small centred cube

[AZ, Lemma 5.3(c)] on `□_r` with the neighbourhood `□_c`, as used in Steps D5.3 and D5.4 of
`sections/13-bshells.tex`: the error `ℰ_s(□_r)` is bounded by its part from the cubes which do not
meet `□_c` and by `3^{-s(r - c)} ℰ_s(□_c)`. -/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency.ShellGoodErrors

variable {d : ℕ}

/-- The triadic subcubes of `□_r` which do not meet `□_c`. -/
@[expose] def awayFamily (d : ℕ) (r c : ℤ) : ℤ → Set (Set (Vec d)) :=
  fun k ↦ {Q | Q ∈ subcubeFamily (1 : Mat d) 0 r k ∧ Disjoint Q (cube 0 c)}

private theorem weight_coe {s : ℝ} (hs : 0 < s) (r : ℤ) (n : ℕ) :
    (((1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ n : ℝ≥0) : ℝ) =
      scaleWeight s r (r - n) := by
  have h := congrArg ENNReal.toReal (Root.expA_coe_weight hs n)
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal (Root.expA_weight_nonneg hs n)] at h
  rw [h, scaleWeight, ite_eq_left (by omega), sub_sub_cancel, Int.cast_natCast, neg_mul]

/-- A root of a sum in `[0, ∞]` is bounded by the root of a larger real sum. -/
private theorem rpow_tsum_le {f : ℕ → ℝ≥0} {g : ℕ → ℝ} {G : ℝ} (hG : 0 ≤ G) (hg : Summable g)
    (hfg : ∀ n, (f n : ℝ) ≤ g n) (h : ∑' n, g n ≤ G ^ 2) :
    (∑' n, (f n : ℝ≥0∞)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal G := by
  have h1 : ∑' n, (f n : ℝ≥0∞) ≤ ENNReal.ofReal (G ^ 2) := by
    refine le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_) ((ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ (f n).2.trans (hfg n)) hg).symm.le.trans (ENNReal.ofReal_le_ofReal h))
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hfg n)
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hG]

/-- The maximum of `𝔍` over a finite family, as a maximum in `[0, ∞)`. -/
private theorem coe_sSup_le {a : CoeffField d} {σ B : ℝ} (hB : 0 ≤ B) {A : Set (Set (Vec d))}
    (h : ∀ Q ∈ A, coarseJ Q a σ ≤ B) :
    ((sSup ((fun Q ↦ (coarseJ Q a σ).toNNReal) '' A) : ℝ≥0) : ℝ) ≤ B := by
  rw [← Real.le_toNNReal_iff_coe_le hB]
  refine csSup_le' ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact Real.toNNReal_le_toNNReal (h Q hQ)

private theorem finite_subcubes (r k : ℤ) : (subcubeFamily (1 : Mat d) 0 r k).Finite :=
  (FirstOrder.foFamily_isWeighted (d := d) one_pos 0 r).2.1 k

private theorem coarseJ_le_sSup {a : CoeffField d} {σ : ℝ} {A : Set (Set (Vec d))} (hA : A.Finite)
    {Q : Set (Vec d)} (hQ : Q ∈ A) : coarseJ Q a σ ≤ sSup ((fun Q ↦ coarseJ Q a σ) '' A) :=
  le_csSup (hA.image _).bddAbove ⟨Q, hQ, rfl⟩

private theorem sSup_coarseJ_nonneg (a : CoeffField d) (σ : ℝ) (A : Set (Set (Vec d))) :
    0 ≤ sSup ((fun Q ↦ coarseJ Q a σ) '' A) :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ coarseJ_nonneg ..

private theorem summable_away {r c : ℤ} {a : CoeffField d} (ha : IsUniformlyElliptic (cube 0 r) a)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Summable fun k ↦ scaleWeight s r k * sSup ((fun Q ↦ coarseJ Q a σ) '' awayFamily d r c k) := by
  obtain ⟨⟨top, h1⟩, h2, h3, h4, h5⟩ := FirstOrder.foFamily_isWeighted (d := d) hs 0 r
  refine perturb_familyError_summable ha (A := awayFamily d r c) ⟨⟨top, fun k hk ↦
    ⟨Set.eq_empty_of_forall_notMem fun Q hQ ↦ ?_, (h1 k hk).2⟩⟩, fun k ↦ (h2 k).subset
      fun Q hQ ↦ hQ.1, fun k Q hQ ↦ h3 k Q hQ.1, h4, h5⟩ (fun k Q hQ ↦ ?_) hσ
  · exact absurd ((h1 k hk).1 ▸ hQ.1) (Set.notMem_empty _)
  · have h := hQ.1
    unfold subcubeFamily at h
    split_ifs at h with hk
    · obtain ⟨z, hz, rfl⟩ := h
      exact (perturb_subcube_subset _ _ hk hz).trans (compare_rotCube_one _ _).subset
    · exact h.elim

/-- Every point of `□_c` is close to `□_{c - 1}`. -/
private theorem exists_near (c : ℤ) {u : Vec d} (hu : u ∈ cube 0 c) :
    ∃ v ∈ rotCube (1 : Mat d) 0 (c - 1), vecNorm (u - v) ≤ 1 * Real.sqrt d * (3 : ℝ) ^ (c - 1) := by
  have h3 : (3 : ℝ) ^ c = 3 * 3 ^ (c - 1) := by
    rw [mul_comm, ← zpow_add_one₀ three_ne_zero, sub_add_cancel]
  have hu' := mem_cube_iff_norm_sub_lt.1 hu
  rw [sub_zero, h3] at hu'
  refine ⟨(3 : ℝ)⁻¹ • u, ?_, ?_⟩
  · rw [compare_rotCube_one]
    refine mem_cube_iff_norm_sub_lt.2 ?_
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · have h : u - (3 : ℝ)⁻¹ • u = (2 / 3 : ℝ) • u := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans ?_
    rw [one_mul, h, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

private theorem coe_le_coe_sSup {a : CoeffField d} {σ : ℝ} {A : Set (Set (Vec d))} (hA : A.Finite)
    {Q : Set (Vec d)} (hQ : Q ∈ A) : (coarseJ Q a σ).toNNReal ≤
      sSup ((fun Q ↦ (coarseJ Q a σ).toNNReal) '' A) :=
  le_csSup (hA.image _).bddAbove ⟨Q, hQ, rfl⟩

private theorem subcubeFamily_eq {r k : ℤ} (hk : k ≤ r) :
    subcubeFamily (1 : Mat d) 0 r k = triadicSubcubes 1 0 r k := ite_eq_left hk

private theorem scaleWeight_nonneg {s : ℝ} (hs : 0 < s) (r k : ℤ) : 0 ≤ scaleWeight s r k :=
  (FirstOrder.foFamily_isWeighted (d := 1) hs 0 r).2.2.2.1 k

/-- The part of the cubes away from `□_c`. -/
private theorem far_le {r c : ℤ} {a : CoeffField d} (ha : IsUniformlyElliptic (cube 0 r) a) {s σ : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) :
    (∑' n : ℕ, ((((1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ n) *
      sSup ((fun Q ↦ (coarseJ Q a σ).toNNReal) ''
        {Q | Q ∈ triadicSubcubes (1 : Mat d) 0 r (r - n) ∧ ¬(Q ∩ cube 0 c).Nonempty}) : ℝ≥0) :
          ℝ≥0∞)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (familyError (awayFamily d r c) (scaleWeight s r) a σ) := by
  have hs' := summable_away (c := c) ha hs hσ
  have h0 (k : ℤ) : 0 ≤ scaleWeight s r k * sSup ((fun Q ↦ coarseJ Q a σ) '' awayFamily d r c k) :=
    mul_nonneg (scaleWeight_nonneg hs _ _) (sSup_coarseJ_nonneg ..)
  have hinj : Function.Injective fun n : ℕ ↦ r - (n : ℤ) := fun m n h ↦ by
    simp only at h
    omega
  refine rpow_tsum_le (Real.sqrt_nonneg _) (hs'.comp_injective hinj) (fun n ↦ ?_) ?_
  · rw [NNReal.coe_mul, weight_coe hs r]
    refine mul_le_mul_of_nonneg_left (coe_sSup_le (sSup_coarseJ_nonneg ..) fun Q hQ ↦
      coarseJ_le_sSup ((finite_subcubes r _).subset fun _ h ↦ h.1) ⟨?_, ?_⟩)
      (scaleWeight_nonneg hs _ _)
    · rw [subcubeFamily_eq (show r - (n : ℤ) ≤ r by omega)]
      exact hQ.1
    · exact Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hQ.2)
  · rw [familyError, Real.sq_sqrt (tsum_nonneg h0)]
    exact tsum_comp_le_tsum_of_inj hs' h0 hinj

/-- The part of the cubes of scale at most `c - 3` which meet `□_c`. -/
private theorem near_le [NeZero d] {r c : ℤ} (hcr : c ≤ r) {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube 1 0 c) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    (∑' n : ℕ, ((((1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ (n + 2)) *
      sSup ((fun Q ↦ (coarseJ Q a σ).toNNReal) ''
        {Q | Q ∈ triadicSubcubes (1 : Mat d) 0 r (r - (n + ((r - (c - 1)).toNat + 2) : ℕ)) ∧
          (Q ∩ cube 0 c).Nonempty}) : ℝ≥0) : ℝ≥0∞)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((3 : ℝ) ^ s * homogErrorS s 1 0 c a σ) := by
  have hE := homogErrorS_nonneg hs (1 : Mat d) 0 c a σ
  have hsum := hasSum_homogErrorS_sq (one_mem _) ha hs hσ
  have hinj : Function.Injective fun n : ℕ ↦ n + 3 := fun m n h ↦ by simpa using h
  have hw0 (n : ℕ) : 0 ≤ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) :=
    mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
      (by positivity)
  have h32 : ((3 : ℝ) ^ s) ^ 2 = 3 ^ (2 * s) := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Nat.cast_ofNat]
  refine rpow_tsum_le (by positivity) ((hsum.summable.comp_injective hinj).mul_left (3 ^ (2 * s)))
    (fun n ↦ ?_) ?_
  · have hk : r - ((n + ((r - (c - 1)).toNat + 2) : ℕ) : ℤ) = c - ((n + 3 : ℕ) : ℤ) := by omega
    have hw : scaleWeight s r (r - ((n + 2 : ℕ) : ℤ)) = 3 ^ (2 * s) *
        ((1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((n + 3 : ℕ) : ℝ))) := by
      rw [scaleWeight, ite_eq_left (by omega), sub_sub_cancel, mul_left_comm,
        ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast
      ring
    rw [NNReal.coe_mul, weight_coe hs r, hw, hk, Function.comp_apply, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coe_sSup_le
      (sSup_coarseJ_nonneg ..) fun Q hQ ↦ coarseJ_le_sSup
        (Weighted.finite_triadicSubcubes _ _ (by omega)) ?_) (hw0 (n + 3))) (by positivity)
    obtain ⟨⟨z, hz, rfl⟩, hne⟩ := hQ
    refine ⟨z, mem_cellIndex_of_not_disjoint (by omega) fun h ↦ ?_, rfl⟩
    rw [compare_rotCube_one, zero_add] at hne
    exact Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 h) hne
  · rw [tsum_mul_left, mul_pow, h32]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hsum.tsum_eq]
    exact tsum_comp_le_tsum_of_inj hsum.summable (fun n ↦ mul_nonneg (hw0 n)
      (sSup_coarseJ_nonneg ..)) hinj

/-- **[AZ, Lemma 5.3(c)] on `□_r` with the neighbourhood `□_c`, `c ≤ r`.** -/
theorem exists_error_le_away (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r c : ℤ), c ≤ r → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ a : CoeffField d,
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ y k, IsUniformlyElliptic (rotCube R y k) a) →
      ∀ σ : ℝ, 0 < σ → homogErrorS s 1 0 r a σ ≤
        C * (familyError (awayFamily d r c) (scaleWeight s r) a σ +
          (3 : ℝ) ^ (-(s * ((r : ℝ) - c))) * homogErrorS s 1 0 c a σ) := by
  obtain ⟨C, hC, hdil⟩ := rotCube_dilution d hd 1 le_rfl
  refine ⟨C, by exact_mod_cast hC, fun r c hcr s hs hs' a ha σ hσ ↦ ?_⟩
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have h := (hdil (fun Q ↦ (coarseJ Q a σ).toNNReal) (Root.expA_dilution_subadd ha hσ)
    1 hI 0 r s hs hs' (c - 1) (by omega) 1 hI 0 (cube 0 c) fun u hu ↦ exists_near c hu).2
  have hEc := homogErrorS_nonneg hs (1 : Mat d) 0 c a σ
  have hF : 0 ≤ familyError (awayFamily d r c) (scaleWeight s r) a σ := Real.sqrt_nonneg _
  have hell : IsUniformlyElliptic (cube 0 r) a := compare_rotCube_one (0 : Vec d) r ▸ ha 1 hI 0 r
  have h3 : (3 : ℝ≥0∞) ^ (-s * ((r : ℝ) - ((c - 1 : ℤ) : ℝ))) =
      ENNReal.ofReal ((3 : ℝ) ^ (-s * ((r : ℝ) - ((c - 1 : ℤ) : ℝ)))) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hle : ENNReal.ofReal (homogErrorS s 1 0 r a σ) ≤ (C : ℝ≥0∞) *
      (ENNReal.ofReal (familyError (awayFamily d r c) (scaleWeight s r) a σ) +
        ENNReal.ofReal ((3 : ℝ) ^ (-s * ((r : ℝ) - ((c - 1 : ℤ) : ℝ)))) *
          ENNReal.ofReal ((3 : ℝ) ^ s * homogErrorS s 1 0 c a σ)) := by
    refine le_trans ?_ (h.trans (mul_le_mul_right (add_le_add (far_le hell hs hσ) (h3 ▸
      mul_le_mul_right (near_le hcr (ha 1 hI 0 c) hs hσ) _)) _))
    rw [Weighted.ofReal_homogErrorS_eq_tsum hI (ha 1 hI 0 r) hs hσ]
    refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦ ?_) (by norm_num)
    rw [ENNReal.coe_mul, Root.expA_coe_weight hs n, Weighted.transferWeight]
    simp only [neg_mul]
    refine mul_le_mul_right (iSup₂_le fun Q hQ ↦ ENNReal.coe_le_coe.2 ?_) _
    have hf : (triadicSubcubes (1 : Mat d) 0 r (r - n)).Finite :=
      Weighted.finite_triadicSubcubes _ _ (by omega)
    by_cases hq : (Q ∩ cube 0 c).Nonempty
    · exact le_max_of_le_left (coe_le_coe_sSup (hf.subset fun _ h ↦ h.1) ⟨hQ, hq⟩)
    · exact le_max_of_le_right (coe_le_coe_sSup (hf.subset fun _ h ↦ h.1) ⟨hQ, hq⟩)
  have hexp : (3 : ℝ) ^ (-s * ((r : ℝ) - ((c - 1 : ℤ) : ℝ))) * ((3 : ℝ) ^ s * homogErrorS s 1 0 c a σ) =
      (3 : ℝ) ^ (-(s * ((r : ℝ) - c))) * homogErrorS s 1 0 c a σ := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    ring
  rw [← ENNReal.ofReal_mul (by positivity), hexp, ← ENNReal.ofReal_add hF (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

end QuenchedIntermittency.ShellGoodErrors
